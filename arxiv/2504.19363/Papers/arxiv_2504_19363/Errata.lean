module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Long Phuoc Pham, Yeow Meng Chee, Kui
   Cai, Van Khu Vu, "Sequence Reconstruction for Sticky Insertion/Deletion Channels",
   arXiv:2504.19363 (v2), https://arxiv.org/abs/2504.19363. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19363.MaxBallSize
public import Papers.arxiv_2504_19363.Algorithms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module formalizes concrete counterexamples on genuine word and run-length carriers for
statement and pseudocode discrepancies in Pham, Chee, Cai, and Vu, *"Sequence Reconstruction for
Sticky Insertion/Deletion Channels"* (`arXiv:2504.19363v2`), together with an intended-domain
joint non-vacuity witness for the repaired reconstruction pipeline, proved in Lean with standard
axioms:

1. **Lower binomial index discrepancy in the Section 4 expanded display
   (`paperV2ExpandedNFormula`, `erratum1_v2_expandedN_counterexample`)**:
   formalizing the unnumbered expanded formula for $N_{t,s}(r)$ in Section 4 of `v2` (which
   already uses `-` and $(-1)^i$, but retains lower binomial index $r$ instead of $r - 1$ in the
   second sum), and exhibiting an explicit positive-integer counterexample at $(t, s, r) = (1,
   1, 2)$
   (`7` versus `5`). Historical `v1` comparison witnesses (`paperEq7Formula`,
   `erratum1_eq7_counterexample`, `paperExpandedNFormula`, `erratum1_expandedN_counterexample`) are
   also retained.
2. **Omission of the distinct-center constraint in $N_{t,s}(r)$ (`unrestrictedMaxWordInter`,
   `erratum2_unrestricted_max_counterexample`)**:
   formalizing the unrestricted supremum of $|B_{t,s}(x_1, x_2)|$ over all $r$-run word pairs
   $(x_1, x_2)$ without $x_1 \neq x_2$, proving that at $(t, s, r) = (1, 1, 2)$ over `Bool` the
   unrestricted supremum equals $A_{1,1}(2) = 7$ (attained at $x_1 = x_2 = [0, 0, 1, 1]$), whereas
   every distinct pair $x_1 \neq x_2$ has $|B_{1,1}(x_1, x_2)| \le 4$ (so $N_{1,1}(2) = 5 \neq 8$).
3. **Section 5 Algorithms 1 and 4 pseudocode discrepancies (`paperMatchFormationAux`,
   `paperMatchFormation`, `paperAlgo1CheckValid`, `erratum3_algo1_counterexample`,
   `paperAlgo5Step`, `paperAlgo5Loop`, `paperAlgo5OptimizedFind`, `algo5CounterexampleTriples`,
   `algo5CounterexampleWord`, `algo5CounterexampleSet`, `erratum3_algo5_counterexample`,
   `erratum3_algo5_zero_s_counterexample`)**:
   formalizing the literal Section 5 Algorithm 1 (`CheckValid`) prefix-only run-formation loop and
   Section 5 Algorithm 4 (`Optimized FindSatisfiedValue`) two-pointer loop, proving that Algorithm 1
   falsely accepts `[[0, 1, 0], [0, 0, 1]]`, that Algorithm 4 returns `some 3` instead of `some 2`
   on a genuine $37$-word channel output set around $0^2 1^{10} 0^{10}$ for $(t, s, r) = (2, 2, 3)$,
   and that Algorithm 4 loops without termination at $s = 0$ (`(t, s, r, a, b) = (1, 0, 2, 1, 2)`).
4. **Intended-domain joint non-vacuity witness (`intended_domain_nonvacuity_witness_bool`)**:
   exhibiting $7 = N_{1,1}(3)$ distinct received binary words in $B_{1,1}([0, 0, 1, 1, 0, 0])$
   that pass `checkValid` and uniquely reconstruct $[0, 0, 1, 1, 0, 0]$ under both
   `reconstructNaive` and `reconstructOptimized`.

## Main declarations

- `paperV2ExpandedNFormula`, `paperV2ExpandedNFormula_def`, `erratum1_v2_expandedN_counterexample`:
  literal `v2` Section 4 expanded closed-form formula for $N_{t,s}(r)$ and counterexample at
  $(1, 1, 2)$.
- `paperEq7Formula`, `paperEq7Formula_def`, `erratum1_eq7_counterexample`,
  `paperExpandedNFormula`, `paperExpandedNFormula_def`, `erratum1_expandedN_counterexample`:
  historical `v1` closed-form comparison witnesses.
- `unrestrictedMaxWordInter`, `unrestrictedMaxWordInter_def`,
  `erratum2_unrestricted_max_counterexample`:
  unrestricted two-ball intersection supremum and counterexample at $(1, 1, 2)$ over `Bool`.
- `paperMatchFormationAux`, `paperMatchFormation`, `paperAlgo1CheckValid`,
  `erratum3_algo1_counterexample`:
  literal Section 5 Algorithm 1 checker and counterexample on words with distinct run counts.
- `paperAlgo5Step`, `paperAlgo5Loop`, `paperAlgo5OptimizedFind`, `algo5CounterexampleTriples`,
  `algo5CounterexampleWord`, `algo5CounterexampleSet`, `erratum3_algo5_counterexample`,
  `erratum3_algo5_zero_s_counterexample`:
  literal Section 5 Algorithm 4 two-pointer search, $37$-word finite-fuel premature-exit
  counterexample at $(2, 2, 3)$, and $s = 0$ non-termination counterexample at $(1, 0, 2)$.
- `intended_domain_nonvacuity_witness_bool`:
  end-to-end $7$-word reconstruction witness for $x_0 = [0, 0, 1, 1, 0, 0]$ at $(t, s) = (1, 1)$.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2504.19363v2`):
  - Section 2 and Section 4: `unrestrictedMaxWordInter`, `erratum2_unrestricted_max_counterexample`.
  - Section 4 (unnumbered expanded display following Theorem 2): `paperV2ExpandedNFormula`,
    `erratum1_v2_expandedN_counterexample`.
  - Section 5 Algorithm 1 (`CheckValid`): `paperMatchFormationAux`,
    `paperMatchFormation`, `paperAlgo1CheckValid`, `erratum3_algo1_counterexample`.
  - Section 5 Algorithm 4 (`Optimized FindSatisfiedValue`): `paperAlgo5Step`,
    `paperAlgo5Loop`, `paperAlgo5OptimizedFind`, `erratum3_algo5_counterexample`,
    `erratum3_algo5_zero_s_counterexample`.
  - Section 4.2 and Section 5 Algorithm 2 (`Reconstruction`):
    `intended_domain_nonvacuity_witness_bool`.

See `Papers/arxiv_2504_19363/README.md` (`## Formalization Notes`) for detailed discrepancy notes.
-/

@[expose] public section

open scoped Finset Nat

namespace Papers.arxiv_2504_19363

section ClosedFormDiscrepancies

/-- Literal alternating binomial sum for the maximum ball size using the sign factor
`(-1)^{r - i}` instead of `(-1)^i`. -/
def paperEq7Formula (t s r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (min (min t s) r + 1),
    (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
      (Nat.choose r i : ℤ) * (-1 : ℤ) ^ (r - i)

/-- Definitional unfolding of `paperEq7Formula`. -/
theorem paperEq7Formula_def (t s r : ℕ) :
    paperEq7Formula t s r =
      ∑ i ∈ Finset.range (min (min t s) r + 1),
        (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
          (Nat.choose r i : ℤ) * (-1 : ℤ) ^ (r - i) :=
  rfl

/-- Concrete counterexample showing that `paperEq7Formula` disagrees with `ballMaxRec` and
`ballMaxClosedForm` at `(t, s, r) = (1, 1, 1)` (`-3` versus `3`). -/
theorem erratum1_eq7_counterexample :
    paperEq7Formula 1 1 1 = -3 ∧ (ballMaxRec 1 1 1 : ℤ) = 3 ∧
      ballMaxClosedForm 1 1 1 = 3 ∧ paperEq7Formula 1 1 1 ≠ (ballMaxRec 1 1 1 : ℤ) := by
  have h1 : paperEq7Formula 1 1 1 = -3 := by
    simp [paperEq7Formula, Finset.sum_range_succ]
  have h2 : (ballMaxRec 1 1 1 : ℤ) = 3 := by
    rw [ballMaxRec_one]
    omega
  have h3 : ballMaxClosedForm 1 1 1 = 3 := by
    rw [← ballMaxRec_eq_closedForm 1 1 1, h2]
  exact ⟨h1, h2, h3, by omega⟩

/-- Literal expanded closed-form expression for the minimum distinct output count combining two
alternating sums with `+` instead of `-`, lower binomial index `r` instead of `r - 1` in the
second sum, and sign factor `(-1)^{r - i}` instead of `(-1)^i`. -/
def paperExpandedNFormula (t s r : ℕ) : ℤ :=
  (∑ i ∈ Finset.range (min (min t s) r + 1),
    (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
      (Nat.choose r i : ℤ) * (-1 : ℤ) ^ (r - i)) +
  (∑ i ∈ Finset.range (min (min t s) (r - 1) + 1),
    (Nat.choose (r - 1 + t - i) r : ℤ) * (Nat.choose (r - 1 + s - i) r : ℤ) *
      (Nat.choose (r - 1) i : ℤ) * (-1 : ℤ) ^ (r - i)) + 1

/-- Definitional unfolding of `paperExpandedNFormula`. -/
theorem paperExpandedNFormula_def (t s r : ℕ) :
    paperExpandedNFormula t s r =
      (∑ i ∈ Finset.range (min (min t s) r + 1),
        (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
          (Nat.choose r i : ℤ) * (-1 : ℤ) ^ (r - i)) +
      (∑ i ∈ Finset.range (min (min t s) (r - 1) + 1),
        (Nat.choose (r - 1 + t - i) r : ℤ) * (Nat.choose (r - 1 + s - i) r : ℤ) *
          (Nat.choose (r - 1) i : ℤ) * (-1 : ℤ) ^ (r - i)) + 1 :=
  rfl

/-- Concrete counterexample showing that `paperExpandedNFormula` disagrees with the true
minimum distinct output count `ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 = 5` at
`(t, s, r) = (1, 1, 2)` (`9` versus `5`). -/
theorem erratum1_expandedN_counterexample :
    paperExpandedNFormula 1 1 2 = 9 ∧
      (ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 : ℤ) = 5 ∧
      (ballMaxClosedForm 1 1 2 - ballMaxClosedForm 1 1 1 + 1) = 5 ∧
      paperExpandedNFormula 1 1 2 ≠ (ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 : ℤ) := by
  have h1 : paperExpandedNFormula 1 1 2 = 9 := by
    simp [paperExpandedNFormula, Finset.sum_range_succ]
  have h2 : (ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 : ℤ) = 5 := by
    rw [ballMaxRec_one, ballMaxRec_one]
    omega
  have h3 : (ballMaxClosedForm 1 1 2 - ballMaxClosedForm 1 1 1 + 1) = 5 := by
    rw [← ballMaxRec_eq_closedForm 1 1 2, ← ballMaxRec_eq_closedForm 1 1 1,
      ballMaxRec_succ 1 1 1]
    simp [ballMaxRec_one]
  exact ⟨h1, h2, h3, by omega⟩

/-- Literal expanded closed-form expression for `N_{t,s}(r)` in `arXiv:2504.19363v2` (Section 4,
unnumbered display following Theorem 2), which uses `-` before the second sum and `(-1)^i` in both
sums, but retains lower binomial index `r` instead of `r - 1` in the second sum. -/
def paperV2ExpandedNFormula (t s r : ℕ) : ℤ :=
  1 + (∑ i ∈ Finset.range (min (min t s) r + 1),
    (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
      (Nat.choose r i : ℤ) * (-1 : ℤ) ^ i) -
  (∑ i ∈ Finset.range (min (min t s) (r - 1) + 1),
    (Nat.choose (r - 1 + t - i) r : ℤ) * (Nat.choose (r - 1 + s - i) r : ℤ) *
      (Nat.choose (r - 1) i : ℤ) * (-1 : ℤ) ^ i)

/-- Definitional unfolding of `paperV2ExpandedNFormula`. -/
theorem paperV2ExpandedNFormula_def (t s r : ℕ) :
    paperV2ExpandedNFormula t s r =
      1 + (∑ i ∈ Finset.range (min (min t s) r + 1),
        (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
          (Nat.choose r i : ℤ) * (-1 : ℤ) ^ i) -
      (∑ i ∈ Finset.range (min (min t s) (r - 1) + 1),
        (Nat.choose (r - 1 + t - i) r : ℤ) * (Nat.choose (r - 1 + s - i) r : ℤ) *
          (Nat.choose (r - 1) i : ℤ) * (-1 : ℤ) ^ i) :=
  rfl

/-- Concrete counterexample showing that `paperV2ExpandedNFormula` (`arXiv:2504.19363v2`,
Section 4) disagrees with the true minimum distinct output count
`ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 = 5` at `(t, s, r) = (1, 1, 2)` (`7` versus `5`). -/
theorem erratum1_v2_expandedN_counterexample :
    paperV2ExpandedNFormula 1 1 2 = 7 ∧
      (ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 : ℤ) = 5 ∧
      (ballMaxClosedForm 1 1 2 - ballMaxClosedForm 1 1 1 + 1) = 5 ∧
      paperV2ExpandedNFormula 1 1 2 ≠ (ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 : ℤ) := by
  have h1 : paperV2ExpandedNFormula 1 1 2 = 7 := by
    simp [paperV2ExpandedNFormula, Finset.sum_range_succ]
  have h2 : (ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 : ℤ) = 5 := by
    rw [ballMaxRec_one, ballMaxRec_one]
    omega
  have h3 : (ballMaxClosedForm 1 1 2 - ballMaxClosedForm 1 1 1 + 1) = 5 := by
    rw [← ballMaxRec_eq_closedForm 1 1 2, ← ballMaxRec_eq_closedForm 1 1 1,
      ballMaxRec_succ 1 1 1]
    simp [ballMaxRec_one]
  exact ⟨h1, h2, h3, by omega⟩

end ClosedFormDiscrepancies

section DistinctCenterDiscrepancy

/-- Unrestricted supremum of two-ball intersection cardinalities `#(stickyBallInter t s x₁ x₂)`
over all pairs of `r`-run words `(x₁, x₂)` without requiring `x₁ ≠ x₂`. -/
noncomputable def unrestrictedMaxWordInter (α : Type*) [DecidableEq α] (t s r : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ x₁ x₂ : List.WordsWithRuns α r, #(stickyBallInter t s x₁.1 x₂.1) = k }

/-- Definitional unfolding of `unrestrictedMaxWordInter`. -/
theorem unrestrictedMaxWordInter_def (α : Type*) [DecidableEq α] (t s r : ℕ) :
    unrestrictedMaxWordInter α t s r =
      sSup { k : ℕ | ∃ x₁ x₂ : List.WordsWithRuns α r, #(stickyBallInter t s x₁.1 x₂.1) = k } :=
  rfl

private def offsetSet11 : Finset (ℤ × ℤ) :=
  {(-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}

private def box2Int : Finset ℤ :=
  {-2, -1, 0, 1, 2}

private theorem diff_mem_offsetSet11 {u v : Combinatorics.PosRunTuple 2}
    (hv : v ∈ Combinatorics.asymBall 1 1 u) :
    ((v.1 0 : ℤ) - (u.1 0 : ℤ), (v.1 1 : ℤ) - (u.1 1 : ℤ)) ∈ offsetSet11 := by
  rw [Combinatorics.mem_asymBall_iff, Fin.sum_univ_two, Fin.sum_univ_two] at hv
  simp only [offsetSet11, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private theorem card_offsetSet11_inter_box :
    ∀ p ∈ box2Int, ∀ q ∈ box2Int, (p ≠ 0 ∨ q ≠ 0) →
      #(offsetSet11.filter (fun d ↦ (d.1 - p, d.2 - q) ∈ offsetSet11)) ≤ 4 := by
  decide

private theorem card_offsetSet11_inter_le (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    #(offsetSet11.filter (fun d ↦ (d.1 - p, d.2 - q) ∈ offsetSet11)) ≤ 4 := by
  by_cases hbox : p ∈ box2Int ∧ q ∈ box2Int
  · exact card_offsetSet11_inter_box p hbox.1 q hbox.2 hpq
  · have hemp : offsetSet11.filter (fun d ↦ (d.1 - p, d.2 - q) ∈ offsetSet11) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨d1, d2⟩ hd
      rw [Finset.mem_filter] at hd
      rcases hd with ⟨hd1, hd2⟩
      simp only [box2Int, Finset.mem_insert, Finset.mem_singleton, not_and_or, not_or] at hbox
      simp only [offsetSet11, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd1 hd2
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le 4

private theorem card_asymBallInter_le_four_of_length_two {r : ℕ} (hr : r = 2)
    {u₁ u₂ : Combinatorics.PosRunTuple r} (hne : u₁ ≠ u₂) :
    #(asymBallInter 1 1 u₁ u₂) ≤ 4 := by
  subst hr
  let p : ℤ := (u₂.1 0 : ℤ) - (u₁.1 0 : ℤ)
  let q : ℤ := (u₂.1 1 : ℤ) - (u₁.1 1 : ℤ)
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hne
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> dsimp only [p, q] at hnot <;> omega
  let f : Combinatorics.PosRunTuple 2 → ℤ × ℤ :=
    fun v ↦ ((v.1 0 : ℤ) - (u₁.1 0 : ℤ), (v.1 1 : ℤ) - (u₁.1 1 : ℤ))
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hv
    simp only [f, Prod.mk.injEq] at hv
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  have hf_sub :
      (asymBallInter 1 1 u₁ u₂).image f ⊆
        offsetSet11.filter (fun d ↦ (d.1 - p, d.2 - q) ∈ offsetSet11) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨v, hv, rfl⟩
    rw [mem_asymBallInter_iff] at hv
    rw [Finset.mem_filter]
    refine ⟨diff_mem_offsetSet11 hv.1, ?_⟩
    have h2 := diff_mem_offsetSet11 hv.2
    have hpair : ((f v).1 - p, (f v).2 - q) =
        ((v.1 0 : ℤ) - (u₂.1 0 : ℤ), (v.1 1 : ℤ) - (u₂.1 1 : ℤ)) := by
      ext <;> dsimp only [f, p, q] <;> omega
    rw [hpair]
    exact h2
  calc
    #(asymBallInter 1 1 u₁ u₂) = #((asymBallInter 1 1 u₁ u₂).image f) :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ #(offsetSet11.filter (fun d ↦ (d.1 - p, d.2 - q) ∈ offsetSet11)) :=
      Finset.card_le_card hf_sub
    _ ≤ 4 := card_offsetSet11_inter_le p q hpq

private theorem expandRuns_cast_eq {α : Type*} {c₁ c₂ : List α} (hc : c₁ = c₂)
    (w : Combinatorics.PosRunTuple c₂.length) :
    List.expandRuns c₁ (w.cast (congrArg List.length hc.symm)).1 = List.expandRuns c₂ w.1 := by
  subst hc
  rfl

private theorem card_stickyBallInter_le_seven_two {x₁ x₂ : List.WordsWithRuns Bool 2} :
    #(stickyBallInter 1 1 x₁.1 x₂.1) ≤ 7 := by
  have hball7 : ballMaxRec 1 1 2 = 7 := by
    rw [ballMaxRec_succ 1 1 1]
    simp [ballMaxRec_one]
  have hsub : stickyBallInter 1 1 x₁.1 x₂.1 ⊆ stickyBall 1 1 x₁.1 := by
    intro y hy
    exact ((mem_stickyBallInter_iff 1 1 x₁.1 x₂.1 y).mp hy).1
  have hle1 : #(stickyBallInter 1 1 x₁.1 x₂.1) ≤ #(stickyBall 1 1 x₁.1) :=
    Finset.card_le_card hsub
  have hle2 : #(stickyBall 1 1 x₁.1) ≤ ballMaxRec 1 1 x₁.1.numRuns :=
    card_stickyBall_le 1 1 x₁.1
  have hruns : x₁.1.numRuns = 2 := x₁.2
  rw [hruns, hball7] at hle2
  exact hle1.trans hle2

/-- Concrete counterexample showing that omitting `x₁ ≠ x₂` in the definition of `N_{t,s}(r)`
yields `unrestrictedMaxWordInter Bool 1 1 2 = 7` (attained at `[false, false, true, true]`),
whereas every pair of distinct `2`-run binary words has intersection cardinality at most `4`. -/
theorem erratum2_unrestricted_max_counterexample :
    unrestrictedMaxWordInter Bool 1 1 2 = 7 ∧
      (∀ x₁ x₂ : List.WordsWithRuns Bool 2,
        x₁ ≠ x₂ → #(stickyBallInter 1 1 x₁.1 x₂.1) ≤ 4) ∧
      unrestrictedMaxWordInter Bool 1 1 2 + 1 ≠ 5 := by
  have hdistinct :
      ∀ x₁ x₂ : List.WordsWithRuns Bool 2,
        x₁ ≠ x₂ → #(stickyBallInter 1 1 x₁.1 x₂.1) ≤ 4 := by
    intro x₁ x₂ hne
    rw [card_stickyBallInter_eq 1 1 x₁.1 x₂.1]
    split_ifs with hcol
    · refine card_asymBallInter_le_four_of_length_two x₁.2 ?_
      intro hu
      apply hne
      apply Subtype.ext
      calc
        x₁.1 = List.expandRuns x₁.1.collapse (List.runTupleOfWord x₁.1).1 :=
          (List.expandRuns_runTupleOfWord x₁.1).symm
        _ = List.expandRuns x₁.1.collapse
              ((List.runTupleOfWord x₂.1).cast (congrArg List.length hcol.symm)).1 := by
          rw [hu]
        _ = List.expandRuns x₂.1.collapse (List.runTupleOfWord x₂.1).1 :=
          expandRuns_cast_eq hcol (List.runTupleOfWord x₂.1)
        _ = x₂.1 := List.expandRuns_runTupleOfWord x₂.1
    · exact Nat.zero_le 4
  have hmax : unrestrictedMaxWordInter Bool 1 1 2 = 7 := by
    rw [unrestrictedMaxWordInter_def]
    let S : Set ℕ :=
      { k : ℕ | ∃ x₁ x₂ : List.WordsWithRuns Bool 2, #(stickyBallInter 1 1 x₁.1 x₂.1) = k }
    have hbdd : BddAbove S := by
      refine ⟨7, ?_⟩
      rintro k ⟨x₁, x₂, rfl⟩
      exact card_stickyBallInter_le_seven_two
    let x₀ : List.WordsWithRuns Bool 2 := ⟨[false, false, true, true], rfl⟩
    have hself : stickyBallInter 1 1 x₀.1 x₀.1 = stickyBall 1 1 x₀.1 := by
      ext y
      simp only [mem_stickyBallInter_iff, and_self]
    have hcard7 : #(stickyBall 1 1 [false, false, true, true]) = 7 := by
      decide
    have hmem : 7 ∈ S := by
      refine ⟨x₀, x₀, ?_⟩
      rw [hself]
      exact hcard7
    refine le_antisymm ?_ (le_csSup hbdd hmem)
    refine csSup_le ⟨7, hmem⟩ ?_
    rintro k ⟨x₁, x₂, rfl⟩
    exact card_stickyBallInter_le_seven_two
  exact ⟨hmax, hdistinct, by omega⟩

end DistinctCenterDiscrepancy

section AppendixAlgorithmDiscrepancies

/-- Literal prefix-only run-formation inner scan: verifies that run transitions of `xs` match a
prefix of `rem`, omitting the terminal run-count equality check `rem = []`. -/
def paperMatchFormationAux {α : Type*} [DecidableEq α] (prev : α) (rem : List α) :
    List α → Bool
  | [] => true
  | x :: xs =>
    if x = prev then
      paperMatchFormationAux prev rem xs
    else
      match rem with
      | [] => false
      | f :: fs => decide (x = f) && paperMatchFormationAux x fs xs

/-- Literal prefix-only single-word run-formation check against `formation`. -/
def paperMatchFormation {α : Type*} [DecidableEq α] : List α → List α → Bool
  | [], _ => false
  | _ :: _, [] => false
  | f₀ :: fs, c :: cs => decide (c = f₀) && paperMatchFormationAux c fs cs

/-- Literal validity checker matching the pseudocode without the terminal run-count equality check:
accepts any nonempty list of nonempty words whose run sequences match prefixes of the first word's
run formation. -/
def paperAlgo1CheckValid {α : Type*} [DecidableEq α] : List (List α) → Bool
  | [] => false
  | y₁ :: ys' =>
    !y₁.isEmpty && ys'.all (paperMatchFormation (runFormation y₁))

/-- Concrete counterexample showing that `paperAlgo1CheckValid` accepts words with different
run counts and distinct Smirnov collapses (`[false, true, false]` versus `[false, false, true]`),
whereas `checkValid` rejects them. -/
theorem erratum3_algo1_counterexample :
    paperAlgo1CheckValid [[false, true, false], [false, false, true]] = true ∧
      [false, true, false].collapse ≠ [false, false, true].collapse ∧
      checkValid [[false, true, false], [false, false, true]] = false := by
  decide

/-- Single iteration of the literal two-pointer loop on `state = (u, k)`: returns `Sum.inl res`
when the loop terminates with `res : Option ℤ`, or `Sum.inr (u', k')` to continue. -/
def paperAlgo5Step (t s r a : ℕ) (freq : ℕ → ℕ) (state : ℤ × ℤ) :
    Sum (Option ℤ) (ℤ × ℤ) :=
  let u := state.1
  let k := state.2
  if k = (a : ℤ) then
    Sum.inl (some u)
  else if k = u then
    Sum.inr (u, k - 1)
  else
    let fk := if 0 ≤ k then freq k.toNat else 0
    if ballMaxInt (t : ℤ) ((s : ℤ) - u + k) (r - 1) < fk then
      Sum.inr (u - 1, k)
    else
      Sum.inr (u, k - 1)

/-- Definitional unfolding of `paperAlgo5Step`. -/
theorem paperAlgo5Step_def (t s r a : ℕ) (freq : ℕ → ℕ) (state : ℤ × ℤ) :
    paperAlgo5Step t s r a freq state =
      let u := state.1
      let k := state.2
      if k = (a : ℤ) then
        Sum.inl (some u)
      else if k = u then
        Sum.inr (u, k - 1)
      else
        let fk := if 0 ≤ k then freq k.toNat else 0
        if ballMaxInt (t : ℤ) ((s : ℤ) - u + k) (r - 1) < fk then
          Sum.inr (u - 1, k)
        else
          Sum.inr (u, k - 1) :=
  rfl

/-- Fuel-bounded execution of `paperAlgo5Step` starting from `state : ℤ × ℤ`. -/
def paperAlgo5Loop (t s r a : ℕ) (freq : ℕ → ℕ) : ℕ → ℤ × ℤ → Option ℤ
  | 0, _ => none
  | fuel + 1, state =>
    match paperAlgo5Step t s r a freq state with
    | Sum.inl res => res
    | Sum.inr next => paperAlgo5Loop t s r a freq fuel next

/-- Fuel-bounded literal two-pointer candidate search starting at `(a + s, a + s - 1)` and
returning `u` immediately upon reaching `k = a`. -/
def paperAlgo5OptimizedFind (fuel t s r a : ℕ) (_b : ℕ) (freq : ℕ → ℕ) : Option ℤ :=
  paperAlgo5Loop t s r a freq fuel ((a : ℤ) + (s : ℤ), (a : ℤ) + (s : ℤ) - 1)

/-- Definitional unfolding of `paperAlgo5OptimizedFind`. -/
theorem paperAlgo5OptimizedFind_def (fuel t s r a b : ℕ) (freq : ℕ → ℕ) :
    paperAlgo5OptimizedFind fuel t s r a b freq =
      paperAlgo5Loop t s r a freq fuel ((a : ℤ) + (s : ℤ), (a : ℤ) + (s : ℤ) - 1) :=
  rfl

/-- Convert a run-length triple `(v₁, v₂, v₃)` to the alternating binary word
`0^{v₁} 1^{v₂} 0^{v₃}`. -/
def algo5CounterexampleWord (p : ℕ × ℕ × ℕ) : List Bool :=
  List.replicate p.1 false ++ List.replicate p.2.1 true ++ List.replicate p.2.2 false

private def vec3 (a b c : ℕ) (i : Fin 3) : ℕ :=
  if i.1 = 0 then a else if i.1 = 1 then b else c

private theorem algo5CounterexampleWord_eq_expandRuns (p : ℕ × ℕ × ℕ) :
    algo5CounterexampleWord p = List.expandRuns [false, true, false] (vec3 p.1 p.2.1 p.2.2) := by
  simp [algo5CounterexampleWord, vec3, List.append_assoc]

private theorem algo5CounterexampleWord_collapse {p : ℕ × ℕ × ℕ}
    (hp : 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2) :
    (algo5CounterexampleWord p).collapse = [false, true, false] := by
  rw [algo5CounterexampleWord_eq_expandRuns]
  have hc : [false, true, false].IsChain (· ≠ ·) := by decide
  have hpos : ∀ i : Fin [false, true, false].length, 1 ≤ vec3 p.1 p.2.1 p.2.2 i := by
    intro i
    fin_cases i <;> simp [vec3, hp]
  exact List.collapse_expandRuns hc hpos

private theorem algo5CounterexampleWord_ne_nil {p : ℕ × ℕ × ℕ}
    (hp : 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2) :
    algo5CounterexampleWord p ≠ [] := by
  intro hnil
  have hcol := algo5CounterexampleWord_collapse hp
  rw [hnil, List.collapse_nil] at hcol
  cases hcol

private theorem algo5CounterexampleWord_runLengths {p : ℕ × ℕ × ℕ}
    (hp : 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2) :
    (algo5CounterexampleWord p).runLengths = [p.1, p.2.1, p.2.2] := by
  rw [algo5CounterexampleWord_eq_expandRuns]
  have hc : [false, true, false].IsChain (· ≠ ·) := by decide
  have hpos : ∀ i : Fin [false, true, false].length, 1 ≤ vec3 p.1 p.2.1 p.2.2 i := by
    intro i
    fin_cases i <;> simp [vec3, hp]
  rw [List.runLengths_expandRuns hc hpos]
  simp [List.ofFn_succ, vec3]

private theorem algo5CounterexampleWord_inj {p q : ℕ × ℕ × ℕ}
    (hp : 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2)
    (hq : 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2)
    (heq : algo5CounterexampleWord p = algo5CounterexampleWord q) : p = q := by
  have hrl : (algo5CounterexampleWord p).runLengths = (algo5CounterexampleWord q).runLengths :=
    congrArg List.runLengths heq
  rw [algo5CounterexampleWord_runLengths hp, algo5CounterexampleWord_runLengths hq] at hrl
  simp only [List.cons.injEq, and_true] at hrl
  rcases p with ⟨p1, p2, p3⟩
  rcases q with ⟨q1, q2, q3⟩
  simp only [Prod.mk.injEq] at hrl ⊢
  omega

private theorem algo5CounterexampleWord_mem_stickyBall {t s : ℕ} {u p : ℕ × ℕ × ℕ}
    (hu : 1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2)
    (hp : 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2)
    (hdel : (u.1 - p.1) + (u.2.1 - p.2.1) + (u.2.2 - p.2.2) ≤ s)
    (hins : (p.1 - u.1) + (p.2.1 - u.2.1) + (p.2.2 - u.2.2) ≤ t) :
    algo5CounterexampleWord p ∈ stickyBall t s (algo5CounterexampleWord u) := by
  rw [stickyBall_def, List.mem_stickyInsdelBall_iff]
  have hcol_u : (algo5CounterexampleWord u).collapse = [false, true, false] :=
    algo5CounterexampleWord_collapse hu
  have hlen_u : (algo5CounterexampleWord u).collapse.length = 3 := by rw [hcol_u]; rfl
  let v3 : Combinatorics.PosRunTuple 3 :=
    ⟨vec3 p.1 p.2.1 p.2.2, fun i ↦ by fin_cases i <;> simp [vec3, hp]⟩
  let v : Combinatorics.PosRunTuple (algo5CounterexampleWord u).collapse.length :=
    v3.cast hlen_u.symm
  refine ⟨v, ?_, ?_⟩
  · rw [Combinatorics.mem_asymBall_iff]
    have hrl_u : (algo5CounterexampleWord u).runLengths = [u.1, u.2.1, u.2.2] :=
      algo5CounterexampleWord_runLengths hu
    have hsum_del :
        (∑ i : Fin (algo5CounterexampleWord u).collapse.length,
          ((List.runTupleOfWord (algo5CounterexampleWord u)).1 i - v.1 i)) =
          (u.1 - p.1) + (u.2.1 - p.2.1) + (u.2.2 - p.2.2) := by
      have hre :
          (∑ i : Fin (algo5CounterexampleWord u).collapse.length,
            ((List.runTupleOfWord (algo5CounterexampleWord u)).1 i - v.1 i)) =
          ∑ j : Fin 3,
            ((List.runTupleOfWord (algo5CounterexampleWord u)).1 ((finCongr hlen_u).symm j) -
              v3.1 j) :=
        Fintype.sum_equiv (finCongr hlen_u) _ _ fun i ↦ rfl
      rw [hre, Fin.sum_univ_three]
      simp only [List.runTupleOfWord_apply, hrl_u]
      rfl
    have hsum_ins :
        (∑ i : Fin (algo5CounterexampleWord u).collapse.length,
          (v.1 i - (List.runTupleOfWord (algo5CounterexampleWord u)).1 i)) =
          (p.1 - u.1) + (p.2.1 - u.2.1) + (p.2.2 - u.2.2) := by
      have hre :
          (∑ i : Fin (algo5CounterexampleWord u).collapse.length,
            (v.1 i - (List.runTupleOfWord (algo5CounterexampleWord u)).1 i)) =
          ∑ j : Fin 3,
            (v3.1 j -
              (List.runTupleOfWord (algo5CounterexampleWord u)).1 ((finCongr hlen_u).symm j)) :=
        Fintype.sum_equiv (finCongr hlen_u) _ _ fun i ↦ rfl
      rw [hre, Fin.sum_univ_three]
      simp only [List.runTupleOfWord_apply, hrl_u]
      rfl
    rw [hsum_del, hsum_ins]
    exact ⟨hdel, hins⟩
  · have hexp :
        ∀ {c : List Bool} (hc : c = [false, true, false]) (hlen : c.length = 3),
          List.expandRuns c (v3.cast hlen.symm).1 = algo5CounterexampleWord p := by
      intro c hc hlen
      subst hc
      rw [algo5CounterexampleWord_eq_expandRuns]
      rfl
    exact hexp hcol_u hlen_u

/-- Explicit list of `37` run-length triples inside the `(2, 2)` asymmetric ball around
`(2, 10, 10)` whose first-coordinate frequencies `(11, 12, 12, 2)` trigger an early exit in
`paperAlgo5OptimizedFind`. -/
def algo5CounterexampleTriples : List (ℕ × ℕ × ℕ) :=
  [(1, 9, 10), (1, 10, 9), (1, 10, 10), (1, 10, 11), (1, 10, 12),
   (1, 11, 10), (1, 11, 11), (1, 12, 10), (1, 9, 11), (1, 9, 12), (1, 11, 9),
   (2, 8, 10), (2, 9, 9), (2, 9, 10), (2, 9, 11), (2, 10, 8), (2, 10, 9),
   (2, 10, 10), (2, 10, 11), (2, 10, 12), (2, 11, 9), (2, 11, 10), (2, 12, 10),
   (3, 8, 10), (3, 8, 11), (3, 9, 9), (3, 9, 10), (3, 9, 11), (3, 10, 8),
   (3, 10, 9), (3, 10, 10), (3, 10, 11), (3, 11, 8), (3, 11, 9), (3, 11, 10),
   (4, 10, 10), (4, 9, 10)]

/-- Explicit `37`-word finite set inside `stickyBall 2 2 (0^2 1^{10} 0^{10})` witnessing the
premature-exit discrepancy in `paperAlgo5OptimizedFind`. -/
def algo5CounterexampleSet : Finset (List Bool) :=
  (algo5CounterexampleTriples.map algo5CounterexampleWord).toFinset

private theorem perm_listMin {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : listMin l₁ = listMin l₂ := by
  by_cases hl₁ : l₁ = []
  · subst hl₁
    rw [← h.nil_eq]
  · have hl₂ : l₂ ≠ [] := by
      intro hnil
      subst hnil
      exact hl₁ h.symm.nil_eq.symm
    refine le_antisymm ?_ ?_
    · exact (mem_bounds_listMin_listMax hl₁ (h.mem_iff.mpr (listMin_mem hl₂))).1
    · exact (mem_bounds_listMin_listMax hl₂ (h.mem_iff.mp (listMin_mem hl₁))).1

private theorem perm_listMax {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : listMax l₁ = listMax l₂ := by
  by_cases hl₁ : l₁ = []
  · subst hl₁
    rw [← h.nil_eq]
  · have hl₂ : l₂ ≠ [] := by
      intro hnil
      subst hnil
      exact hl₁ h.symm.nil_eq.symm
    refine le_antisymm ?_ ?_
    · exact (mem_bounds_listMin_listMax hl₂ (h.mem_iff.mp (listMax_mem hl₁))).2
    · exact (mem_bounds_listMin_listMax hl₁ (h.mem_iff.mpr (listMax_mem hl₂))).2

private theorem perm_freqLookup (a b : ℕ) {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    freqLookup a b l₁ = freqLookup a b l₂ := by
  funext k
  by_cases hk : a ≤ k ∧ k ≤ b
  · rw [freqLookup_eq_count hk.1 hk.2 l₁, freqLookup_eq_count hk.1 hk.2 l₂, h.count_eq]
  · change (if a ≤ k ∧ k ≤ b then _ else 0) = if a ≤ k ∧ k ≤ b then _ else 0
    rw [ite_eq_right hk, ite_eq_right hk]

private theorem algo5CounterexampleTriples_nodup : algo5CounterexampleTriples.Nodup := by
  decide

private theorem algo5CounterexampleTriples_valid :
    ∀ p ∈ algo5CounterexampleTriples,
      (1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2) ∧
        (2 - p.1) + (10 - p.2.1) + (10 - p.2.2) ≤ 2 ∧
        (p.1 - 2) + (p.2.1 - 10) + (p.2.2 - 10) ≤ 2 := by
  decide

private theorem algo5CounterexampleWords_nodup :
    (algo5CounterexampleTriples.map algo5CounterexampleWord).Nodup := by
  refine List.Nodup.map_on ?_ algo5CounterexampleTriples_nodup
  intro p hp q hq heq
  exact algo5CounterexampleWord_inj (algo5CounterexampleTriples_valid p hp).1
    (algo5CounterexampleTriples_valid q hq).1 heq

private theorem coordRunLengths_words37_zero :
    coordRunLengths (algo5CounterexampleTriples.map algo5CounterexampleWord) 0 =
      algo5CounterexampleTriples.map (fun p ↦ p.1) := by
  change (algo5CounterexampleTriples.map algo5CounterexampleWord).map
      (fun y ↦ y.runLengths.getD 0 0) = algo5CounterexampleTriples.map (fun p ↦ p.1)
  rw [List.map_map]
  refine List.map_congr_left fun p hp ↦ ?_
  dsimp only [Function.comp_apply]
  rw [algo5CounterexampleWord_runLengths (algo5CounterexampleTriples_valid p hp).1]
  rfl

private theorem coordRunLengths_words37_one :
    coordRunLengths (algo5CounterexampleTriples.map algo5CounterexampleWord) 1 =
      algo5CounterexampleTriples.map (fun p ↦ p.2.1) := by
  change (algo5CounterexampleTriples.map algo5CounterexampleWord).map
      (fun y ↦ y.runLengths.getD 1 0) = algo5CounterexampleTriples.map (fun p ↦ p.2.1)
  rw [List.map_map]
  refine List.map_congr_left fun p hp ↦ ?_
  dsimp only [Function.comp_apply]
  rw [algo5CounterexampleWord_runLengths (algo5CounterexampleTriples_valid p hp).1]
  rfl

private theorem coordRunLengths_words37_two :
    coordRunLengths (algo5CounterexampleTriples.map algo5CounterexampleWord) 2 =
      algo5CounterexampleTriples.map (fun p ↦ p.2.2) := by
  change (algo5CounterexampleTriples.map algo5CounterexampleWord).map
      (fun y ↦ y.runLengths.getD 2 0) = algo5CounterexampleTriples.map (fun p ↦ p.2.2)
  rw [List.map_map]
  refine List.map_congr_left fun p hp ↦ ?_
  dsimp only [Function.comp_apply]
  rw [algo5CounterexampleWord_runLengths (algo5CounterexampleTriples_valid p hp).1]
  rfl

private theorem card_algo5CounterexampleSet : algo5CounterexampleSet.card = 37 := by
  rw [algo5CounterexampleSet, List.toFinset_card_of_nodup algo5CounterexampleWords_nodup,
    List.length_map]
  rfl

private theorem mem_algo5CounterexampleSet_ball {y : List Bool}
    (hy : y ∈ algo5CounterexampleSet) :
    y ∈ stickyBall 2 2
      (List.replicate 2 false ++ List.replicate 10 true ++ List.replicate 10 false) := by
  rw [algo5CounterexampleSet, List.mem_toFinset, List.mem_map] at hy
  rcases hy with ⟨p, hp, heq⟩
  rw [← heq]
  have hv := algo5CounterexampleTriples_valid p hp
  have hx₀ :
      List.replicate 2 false ++ List.replicate 10 true ++ List.replicate 10 false =
        algo5CounterexampleWord (2, 10, 10) :=
    rfl
  rw [hx₀]
  exact algo5CounterexampleWord_mem_stickyBall (by decide) hv.1 hv.2.1 hv.2.2

private theorem algo5CounterexampleSet_toList_perm :
    algo5CounterexampleSet.toList.Perm
      (algo5CounterexampleTriples.map algo5CounterexampleWord) := by
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    algo5CounterexampleWords_nodup).mpr fun w ↦ ?_
  rw [Finset.mem_toList, algo5CounterexampleSet, List.mem_toFinset]

private theorem coordRunLengths_perm {α : Type*} [DecidableEq α] {l₁ l₂ : List (List α)}
    (h : l₁.Perm l₂) (j : ℕ) : (coordRunLengths l₁ j).Perm (coordRunLengths l₂ j) :=
  h.map _

private theorem freq_algo5CounterexampleSet :
    freqLookup 1 4 (coordRunLengths algo5CounterexampleSet.toList 0) =
      (fun k ↦ if k = 1 then 11 else if k = 2 then 12 else if k = 3 then 12
        else if k = 4 then 2 else 0) := by
  rw [perm_freqLookup 1 4 (coordRunLengths_perm algo5CounterexampleSet_toList_perm 0),
    coordRunLengths_words37_zero]
  funext k
  by_cases hk : 1 ≤ k ∧ k ≤ 4
  · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> decide
  · change (if 1 ≤ k ∧ k ≤ 4 then _ else 0) =
      if k = 1 then 11 else if k = 2 then 12 else if k = 3 then 12 else if k = 4 then 2 else 0
    rw [ite_eq_right hk]
    split_ifs <;> omega

private theorem satisfiesReconConditions_perm {t s r : ℕ} {l₁ l₂ : List ℕ}
    (hperm : l₁.Perm l₂) (z : ℤ)
    (h : SatisfiesReconConditions t s r (listMin l₂) (listMax l₂)
      (freqLookup (listMin l₂) (listMax l₂) l₂) z) :
    SatisfiesReconConditions t s r (listMin l₁) (listMax l₁)
      (freqLookup (listMin l₁) (listMax l₁) l₁) z := by
  rwa [perm_listMin hperm, perm_listMax hperm, perm_freqLookup (listMin l₂) (listMax l₂) hperm]

private theorem unique_satisfiesReconConditions_perm {t s r : ℕ} {l₁ l₂ : List ℕ}
    (hperm : l₁.Perm l₂)
    (h : ∃! z : ℤ, SatisfiesReconConditions t s r (listMin l₂) (listMax l₂)
      (freqLookup (listMin l₂) (listMax l₂) l₂) z) :
    ∃! z : ℤ, SatisfiesReconConditions t s r (listMin l₁) (listMax l₁)
      (freqLookup (listMin l₁) (listMax l₁) l₁) z := by
  rcases h with ⟨z₀, hz₀, huniq⟩
  refine ⟨z₀, satisfiesReconConditions_perm hperm z₀ hz₀, fun z hz ↦ huniq z ?_⟩
  exact satisfiesReconConditions_perm hperm.symm z hz

private theorem words37_coord0_unique :
    let vals := coordRunLengths (algo5CounterexampleTriples.map algo5CounterexampleWord) 0
    SatisfiesReconConditions 2 2 3 (listMin vals) (listMax vals)
      (freqLookup (listMin vals) (listMax vals) vals) 2 ∧
    ∃! z : ℤ, SatisfiesReconConditions 2 2 3 (listMin vals) (listMax vals)
      (freqLookup (listMin vals) (listMax vals) vals) z := by
  dsimp only
  rw [coordRunLengths_words37_zero]
  set vals := algo5CounterexampleTriples.map (fun p ↦ p.1)
  have hmin : listMin vals = 1 := by decide
  have hmax : listMax vals = 4 := by decide
  rw [hmin, hmax]
  have hsat : SatisfiesReconConditions 2 2 3 1 4 (freqLookup 1 4 vals) 2 :=
    (decideReconConditions_eq_true_iff 2 2 3 1 4 (freqLookup 1 4 vals) 2).mp (by decide)
  refine ⟨hsat, 2, hsat, fun z hz ↦ ?_⟩
  have hbounds : (4 : ℤ) - 2 ≤ z ∧ z ≤ (1 : ℤ) + 2 := ⟨hz.1, hz.2.1⟩
  rcases (by omega : z = 2 ∨ z = 3) with rfl | rfl
  · rfl
  · have hdec := (decideReconConditions_eq_true_iff 2 2 3 1 4 (freqLookup 1 4 vals) 3).mpr hz
    exact absurd hdec (by decide)

private theorem words37_coord1_unique :
    let vals := coordRunLengths (algo5CounterexampleTriples.map algo5CounterexampleWord) 1
    SatisfiesReconConditions 2 2 3 (listMin vals) (listMax vals)
      (freqLookup (listMin vals) (listMax vals) vals) 10 ∧
    ∃! z : ℤ, SatisfiesReconConditions 2 2 3 (listMin vals) (listMax vals)
      (freqLookup (listMin vals) (listMax vals) vals) z := by
  dsimp only
  rw [coordRunLengths_words37_one]
  set vals := algo5CounterexampleTriples.map (fun p ↦ p.2.1)
  have hmin : listMin vals = 8 := by decide
  have hmax : listMax vals = 12 := by decide
  rw [hmin, hmax]
  have hsat : SatisfiesReconConditions 2 2 3 8 12 (freqLookup 8 12 vals) 10 :=
    (decideReconConditions_eq_true_iff 2 2 3 8 12 (freqLookup 8 12 vals) 10).mp (by decide)
  refine ⟨hsat, 10, hsat, fun z hz ↦ ?_⟩
  have hbounds : (12 : ℤ) - 2 ≤ z ∧ z ≤ (8 : ℤ) + 2 := ⟨hz.1, hz.2.1⟩
  omega

private theorem words37_coord2_unique :
    let vals := coordRunLengths (algo5CounterexampleTriples.map algo5CounterexampleWord) 2
    SatisfiesReconConditions 2 2 3 (listMin vals) (listMax vals)
      (freqLookup (listMin vals) (listMax vals) vals) 10 ∧
    ∃! z : ℤ, SatisfiesReconConditions 2 2 3 (listMin vals) (listMax vals)
      (freqLookup (listMin vals) (listMax vals) vals) z := by
  dsimp only
  rw [coordRunLengths_words37_two]
  set vals := algo5CounterexampleTriples.map (fun p ↦ p.2.2)
  have hmin : listMin vals = 8 := by decide
  have hmax : listMax vals = 12 := by decide
  rw [hmin, hmax]
  have hsat : SatisfiesReconConditions 2 2 3 8 12 (freqLookup 8 12 vals) 10 :=
    (decideReconConditions_eq_true_iff 2 2 3 8 12 (freqLookup 8 12 vals) 10).mp (by decide)
  refine ⟨hsat, 10, hsat, fun z hz ↦ ?_⟩
  have hbounds : (12 : ℤ) - 2 ≤ z ∧ z ≤ (8 : ℤ) + 2 := ⟨hz.1, hz.2.1⟩
  omega

private theorem reconstruct_algo5CounterexampleSet :
    reconstructOptimized 2 2 algo5CounterexampleSet.toList =
      some (List.replicate 2 false ++ List.replicate 10 true ++ List.replicate 10 false) := by
  have hne : algo5CounterexampleSet.toList ≠ [] := by
    intro hnil
    have hlen : algo5CounterexampleSet.toList.length = 37 := by
      rw [Finset.length_toList, card_algo5CounterexampleSet]
    rw [hnil] at hlen
    simp at hlen
  rcases List.exists_cons_of_ne_nil hne with ⟨y₁, ys', hcons⟩
  have hy₁_mem : y₁ ∈ algo5CounterexampleTriples.map algo5CounterexampleWord := by
    rw [← algo5CounterexampleSet_toList_perm.mem_iff, hcons]
    exact List.mem_cons_self ..
  rcases List.mem_map.mp hy₁_mem with ⟨p₁, hp₁, heq₁⟩
  rw [← heq₁] at hcons
  have hy₁_col : (algo5CounterexampleWord p₁).collapse = [false, true, false] :=
    algo5CounterexampleWord_collapse (algo5CounterexampleTriples_valid p₁ hp₁).1
  have hvalid : checkValid (algo5CounterexampleWord p₁ :: ys') = true := by
    rw [checkValid_eq_true_iff]
    refine ⟨algo5CounterexampleWord p₁, ys', rfl,
      algo5CounterexampleWord_ne_nil (algo5CounterexampleTriples_valid p₁ hp₁).1, ?_⟩
    intro y hy
    have hy_w : y ∈ algo5CounterexampleTriples.map algo5CounterexampleWord := by
      rw [← algo5CounterexampleSet_toList_perm.mem_iff, hcons]
      exact hy
    rcases List.mem_map.mp hy_w with ⟨p, hp, heq⟩
    rw [← heq]
    have hp_pos := (algo5CounterexampleTriples_valid p hp).1
    exact ⟨algo5CounterexampleWord_ne_nil hp_pos,
      (algo5CounterexampleWord_collapse hp_pos).trans hy₁_col.symm⟩
  have hlen_col : (algo5CounterexampleWord p₁).collapse.length = 3 := by
    rw [hy₁_col]
    rfl
  let u3 : Combinatorics.PosRunTuple 3 :=
    ⟨vec3 2 10 10, fun i ↦ by fin_cases i <;> simp [vec3]⟩
  let u : Combinatorics.PosRunTuple (algo5CounterexampleWord p₁).collapse.length :=
    u3.cast hlen_col.symm
  have hperm_cons :
      (algo5CounterexampleWord p₁ :: ys').Perm
        (algo5CounterexampleTriples.map algo5CounterexampleWord) := by
    rw [← hcons]
    exact algo5CounterexampleSet_toList_perm
  have hcond :
      ∀ j : Fin (algo5CounterexampleWord p₁).collapse.length,
        let vals := coordRunLengths (algo5CounterexampleWord p₁ :: ys') j.1
        SatisfiesReconConditions 2 2 (algo5CounterexampleWord p₁).collapse.length
          (listMin vals) (listMax vals) (freqLookup (listMin vals) (listMax vals) vals)
          (u.1 j : ℤ) := by
    intro j
    dsimp only
    rcases j with ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · have hu0 : (u.1 ⟨0, hk⟩ : ℤ) = 2 := rfl
      rw [hu0]
      dsimp only
      clear hu0 hk
      rw [hlen_col]
      exact satisfiesReconConditions_perm (coordRunLengths_perm hperm_cons 0) 2
        words37_coord0_unique.1
    · have hu1 : (u.1 ⟨1, hk⟩ : ℤ) = 10 := rfl
      rw [hu1]
      dsimp only
      clear hu1 hk
      rw [hlen_col]
      exact satisfiesReconConditions_perm (coordRunLengths_perm hperm_cons 1) 10
        words37_coord1_unique.1
    · have hu2 : (u.1 ⟨2, hk⟩ : ℤ) = 10 := rfl
      rw [hu2]
      dsimp only
      clear hu2 hk
      rw [hlen_col]
      exact satisfiesReconConditions_perm (coordRunLengths_perm hperm_cons 2) 10
        words37_coord2_unique.1
  have huniq :
      ∀ j : Fin (algo5CounterexampleWord p₁).collapse.length,
        let vals := coordRunLengths (algo5CounterexampleWord p₁ :: ys') j.1
        ∃! z : ℤ, SatisfiesReconConditions 2 2 (algo5CounterexampleWord p₁).collapse.length
          (listMin vals) (listMax vals) (freqLookup (listMin vals) (listMax vals) vals) z := by
    intro j
    rcases j with ⟨k, hk⟩
    dsimp only
    have hk3 : k < 3 := by omega
    clear hk
    rw [hlen_col]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact unique_satisfiesReconConditions_perm (coordRunLengths_perm hperm_cons 0)
        words37_coord0_unique.2
    · exact unique_satisfiesReconConditions_perm (coordRunLengths_perm hperm_cons 1)
        words37_coord1_unique.2
    · exact unique_satisfiesReconConditions_perm (coordRunLengths_perm hperm_cons 2)
        words37_coord2_unique.2
  rw [hcons, reconstructOptimized_eq_some hvalid u hcond huniq]
  have hexp_u :
      ∀ {c : List Bool} (hc : c = [false, true, false]) (hlen : c.length = 3),
        List.expandRuns c (u3.cast hlen.symm).1 =
          List.replicate 2 false ++ List.replicate 10 true ++ List.replicate 10 false := by
    intro c hc hlen
    subst hc
    exact (algo5CounterexampleWord_eq_expandRuns (2, 10, 10)).symm
  exact congrArg some (hexp_u hy₁_col hlen_col)

/-- Concrete counterexample on a `37`-word channel output set inside
`stickyBall 2 2 (List.replicate 2 false ++ List.replicate 10 true ++ List.replicate 10 false)`
for `(t, s, r) = (2, 2, 3)`: `paperAlgo5OptimizedFind` terminates early at `k = a = 1` and returns
`some 3` (which violates the first reconstruction condition `11 ≤ 6`), whereas
`optimizedFindSatisfiedValue` returns `some 2` and `reconstructOptimized` recovers the exact
transmitted sequence. -/
theorem erratum3_algo5_counterexample :
    let x₀ : List Bool :=
      List.replicate 2 false ++ List.replicate 10 true ++ List.replicate 10 false
    let Y : Finset (List Bool) := algo5CounterexampleSet
    let freq37 : ℕ → ℕ :=
      fun k ↦ if k = 1 then 11 else if k = 2 then 12 else if k = 3 then 12
        else if k = 4 then 2 else 0
    Y.card = 37 ∧
      (∀ y ∈ Y, y ∈ stickyBall 2 2 x₀) ∧
      freqLookup 1 4 (coordRunLengths Y.toList 0) = freq37 ∧
      paperAlgo5OptimizedFind 20 2 2 3 1 4 freq37 = some 3 ∧
      optimizedFindSatisfiedValue 2 2 3 1 4 freq37 = some 2 ∧
      reconstructOptimized 2 2 Y.toList = some x₀ :=
  ⟨card_algo5CounterexampleSet, fun _ hy ↦ mem_algo5CounterexampleSet_ball hy,
    freq_algo5CounterexampleSet, by decide, by decide, reconstruct_algo5CounterexampleSet⟩

private theorem paperAlgo5Loop_zero_s (fuel n : ℕ) :
    paperAlgo5Loop 1 0 2 1 (fun k ↦ if k = 1 then 1 else if k = 2 then 1 else 0)
      fuel (1, -(n : ℤ)) = none := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    have hstep :
        paperAlgo5Step 1 0 2 1 (fun k ↦ if k = 1 then 1 else if k = 2 then 1 else 0)
          (1, -(n : ℤ)) = Sum.inr (1, -((n + 1 : ℕ) : ℤ)) := by
      rw [paperAlgo5Step_def]
      dsimp only
      have hneg_budget :
          ballMaxInt ((1 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1 + -(n : ℤ)) (2 - 1) = 0 :=
        ballMaxInt_of_neg_right _ (by omega) _
      have hfk :
          (if 0 ≤ -(n : ℤ) then
            (if (-(n : ℤ)).toNat = 1 then (1 : ℕ) else if (-(n : ℤ)).toNat = 2 then 1 else 0)
          else 0) = 0 := by
        split_ifs <;> omega
      rw [hneg_budget, hfk]
      simp only [lt_irrefl, ↓reduceIte]
      split_ifs with h1 h2
      · omega
      · omega
      · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
        omega
    dsimp only [paperAlgo5Loop]
    rw [hstep]
    exact ih (n + 1)

/-- Concrete counterexample showing that at `s = 0` (`t = 1, r = 2, a = 1, b = 2`),
`paperAlgo5OptimizedFind` decrements `k` indefinitely without reaching `k = a` (`k = 1`) and
returns `none` for every fuel budget `fuel`, whereas `optimizedFindSatisfiedValue` returns
`some 1`. -/
theorem erratum3_algo5_zero_s_counterexample :
    let freq : ℕ → ℕ := fun k ↦ if k = 1 then 1 else if k = 2 then 1 else 0
    (∀ fuel : ℕ, paperAlgo5OptimizedFind fuel 1 0 2 1 2 freq = none) ∧
      optimizedFindSatisfiedValue 1 0 2 1 2 freq = some 1 := by
  dsimp only
  refine ⟨fun fuel ↦ ?_, by decide⟩
  rw [paperAlgo5OptimizedFind_def]
  have hinit :
      (((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1) =
        (1, -(0 : ℤ)) := by
    ext <;> simp
  rw [hinit]
  exact paperAlgo5Loop_zero_s fuel 0

end AppendixAlgorithmDiscrepancies

section IntendedDomainNonVacuity

/-- Intended-domain joint non-vacuity witness on binary `3`-run words (`x₀ = [false, false, true,
true, false, false]`, `u = (2, 2, 2)`, `t = 1`, `s = 1`): `7 = N_{1,1}(3)` distinct received words
lie in `stickyBall 1 1 x₀`, pass `checkValid`, and uniquely reconstruct `x₀` under both
`reconstructNaive` and `reconstructOptimized`. -/
theorem intended_domain_nonvacuity_witness_bool :
    let x₀ : List Bool := [false, false, true, true, false, false]
    let ys₀ : List (List Bool) :=
      [[false, true, true, false, false],
       [false, true, true, true, false, false],
       [false, false, true, false, false],
       [false, false, true, true, false],
       [false, false, true, true, true, false],
       [false, false, false, true, true, false],
       [false, false, false, true, true, false, false]]
    ys₀.Nodup ∧ ys₀.length = 7 ∧ (∀ y ∈ ys₀, y ∈ stickyBall 1 1 x₀) ∧
      checkValid ys₀ = true ∧ reconstructNaive 1 1 ys₀ = some x₀ ∧
      reconstructOptimized 1 1 ys₀ = some x₀ := by
  dsimp only
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro y hy
  have hx₀ : [false, false, true, true, false, false] = algo5CounterexampleWord (2, 2, 2) := rfl
  rw [hx₀]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact algo5CounterexampleWord_mem_stickyBall (p := (1, 2, 2))
      (by decide) (by decide) (by decide) (by decide)
  · exact algo5CounterexampleWord_mem_stickyBall (p := (1, 3, 2))
      (by decide) (by decide) (by decide) (by decide)
  · exact algo5CounterexampleWord_mem_stickyBall (p := (2, 1, 2))
      (by decide) (by decide) (by decide) (by decide)
  · exact algo5CounterexampleWord_mem_stickyBall (p := (2, 2, 1))
      (by decide) (by decide) (by decide) (by decide)
  · exact algo5CounterexampleWord_mem_stickyBall (p := (2, 3, 1))
      (by decide) (by decide) (by decide) (by decide)
  · exact algo5CounterexampleWord_mem_stickyBall (p := (3, 2, 1))
      (by decide) (by decide) (by decide) (by decide)
  · exact algo5CounterexampleWord_mem_stickyBall (p := (3, 2, 2))
      (by decide) (by decide) (by decide) (by decide)

end IntendedDomainNonVacuity

end Papers.arxiv_2504_19363
