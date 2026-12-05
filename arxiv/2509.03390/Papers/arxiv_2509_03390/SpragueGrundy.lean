module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Gottlieb, Dawood Khatana, Matjaž
   Krnc, Peter Muršič, Ismael Qureshi, "Row Impartial Terminus", arXiv:2509.03390,
   https://arxiv.org/abs/2509.03390v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_03390/README.md.
-/

public import Papers.arxiv_2509_03390.CoreRemnant

/-!
# Row Impartial Terminus: Sprague–Grundy Theorem and Winning Strategy

This module formalizes the main normal-play theorems of Section 3 (`thm:grit=grem` and
`cor:howtoplay`) of `main.tex` (`arXiv:2509.03390v1`), together
with Section 2 illustrative `mex`/nim-sum examples and Section 5 partition-family consequences.

## Main declarations

- `Papers.arxiv_2509_03390.ritDigraph_grundy`, `ritDigraph_grundy_eq_xor`,
  `ritDigraph_isPPosition_iff`, `ritDigraph_isPPosition_iff_nim`,
  `ritDigraph_isNPosition_iff`, `ritDigraph_isNPosition_iff_nim`:
  the normal-play Sprague–Grundy theorem `g_RIT(λ) = g_Nim(rem(λ))` (`thm:grit=grem`) and P/N
  position characterizations.
- `Papers.arxiv_2509_03390.exists_ritOddMove_isPPosition_of_isNPosition`,
  `rit_winning_response_odd_of_isPPosition`, `rit_winning_response_even_mirror`:
  winning odd-row response theorem and explicit mirror response to even-row moves (`cor:howtoplay`).
- `Papers.arxiv_2509_03390.mex_example_0124`, `mex_example_123`, `xor_example_5_3`:
  Section 2 `mex` and nim-sum examples.
- `Papers.arxiv_2509_03390.ritDigraph_isPPosition_core`, `ritDigraph_isPPosition_yd5421`,
  `ritDigraph_isPPosition_part1111`, `ritDigraph_isPPosition_part211`,
  `ritDigraph_isPPosition_part22`, `ritDigraph_grundy_part31`, `ritDigraph_grundy_part4`,
  `staircase`, `ritDigraph_grundy_staircase`, `ritDigraph_isPPosition_staircase_iff`:
  non-degenerate applications to core/quadrated partitions, explicit diagrams, and staircase
  partitions.

## Source correspondence

- `main.tex` (`arXiv:2509.03390v1`):
  - Section 2 (`sec:2`, `mex` and nim-sum examples, lines 139 and 151): `mex_example_0124`,
    `mex_example_123`, `xor_example_5_3`.
  - Section 3 (`thm:grit=grem`): `ritDigraph_grundy`, `ritDigraph_grundy_eq_xor`,
    `ritDigraph_isPPosition_iff`, `ritDigraph_isPPosition_iff_nim`,
    `ritDigraph_isNPosition_iff`, `ritDigraph_isNPosition_iff_nim`.
  - Section 3 (`cor:howtoplay`): `exists_ritOddMove_isPPosition_of_isNPosition`,
    `rit_winning_response_odd_of_isPPosition`, `rit_winning_response_even_mirror`.
  - Section 5 (`sec:conclusion`, line 409, staircases and quadrated/core partitions):
    `ritDigraph_isPPosition_core`, `staircase`, `ritDigraph_grundy_staircase`,
    `ritDigraph_isPPosition_staircase_iff`, plus explicit evaluations on `yd5421` and the five
    partitions of `4`.

## Formalization Notes

None for the statements of `thm:grit=grem` and `cor:howtoplay` (with the trailing-zero
`remAtLen` bridge from `Papers.arxiv_2509_03390.CoreRemnant` handling moves that shorten a
remnant list).
-/

public section

namespace Papers.arxiv_2509_03390

/-! ### 1. Sprague–Grundy theorem for Row Impartial Terminus (`thm:grit=grem`) -/

section SpragueGrundyRIT

private lemma ritDigraph_grundy_aux :
    ∀ (n : ℕ) (lam : YoungDiagram), lam.card ≤ n →
      ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam =
        nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem lam)
  | 0, lam, hcard => by
    have hsink : ritDigraph.IsSink lam := fun μ hadj ↦ by
      have hlt := ritCard_lt_of_adj hadj
      omega
    have hbot : lam = ⊥ := ritDigraph_isSink_iff.mp hsink
    subst hbot
    rw [ritDigraph_grundy_bot, rem_bot, nimDigraph_grundy_nil]
  | n + 1, lam, hcard => by
    refine Digraph.grundy_eq_iff.mpr ⟨fun μ hadj ↦ ?_, fun b hb ↦ ?_⟩
    · have hμ_card : μ.card ≤ n := Nat.le_of_lt_succ ((ritCard_lt_of_adj hadj).trans_le hcard)
      rw [ritDigraph_grundy_aux n μ hμ_card]
      rcases ritDigraph_adj_iff_odd_or_even.mp hadj with hodd | heven
      · have hcol_le : (μ.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
          have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj).le 0
          omega
        rw [← nimDigraph_grundy_remAtLen hcol_le]
        exact Digraph.grundy_ne_of_adj (remAtLen_adj_of_ritOddMove hodd)
      · obtain ⟨ν, hν_odd, hν_grundy⟩ := exists_ritOddMove_grundy_rem_eq_of_ritEvenMove heven
        have hμν : ritDigraph.Adj μ ν := ritDigraph_adj_iff_odd_or_even.mpr (.inl hν_odd)
        have hν_card : ν.card ≤ n := (ritCard_lt_of_adj hμν).le.trans hμ_card
        have hne := Digraph.grundy_ne_of_adj (hwf := ritDigraph_wellFounded_flip)
          (hfin := ritDigraph_isOutLocallyFinite) hμν
        rw [ritDigraph_grundy_aux n ν hν_card, ritDigraph_grundy_aux n μ hμ_card,
          hν_grundy] at hne
        exact hne.symm
    · obtain ⟨p, hp_adj, hp_b⟩ := Digraph.exists_adj_grundy_eq hb
      obtain ⟨μ, ⟨hodd, _, hremAt⟩, _⟩ := exists_unique_ritOddMove_of_nim_adj hp_adj
      have hadj : ritDigraph.Adj lam μ := ritDigraph_adj_iff_odd_or_even.mpr (.inl hodd)
      have hμ_card : μ.card ≤ n := Nat.le_of_lt_succ ((ritCard_lt_of_adj hadj).trans_le hcard)
      have hcol_le : (μ.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
        have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj).le 0
        omega
      refine ⟨μ, hadj, ?_⟩
      rw [ritDigraph_grundy_aux n μ hμ_card, ← nimDigraph_grundy_remAtLen hcol_le, hremAt, hp_b]

/-- Main normal-play Sprague–Grundy theorem for `RIT`: for every Young diagram `lam`, the Grundy
value of `lam` in `ritDigraph` equals the Grundy value of `rem lam` in `nimDigraph`. -/
theorem ritDigraph_grundy (lam : YoungDiagram) :
    ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam =
      nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem lam) :=
  ritDigraph_grundy_aux lam.card lam le_rfl

/-- Explicit XOR-fold formula for the normal Grundy value of `lam` in `ritDigraph`. -/
theorem ritDigraph_grundy_eq_xor (lam : YoungDiagram) :
    ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam =
      (rem lam).foldr (· ^^^ ·) 0 := by
  rw [ritDigraph_grundy, nimDigraph_grundy]

/-- A Young diagram `lam` is a P-position in `ritDigraph` if and only if `(rem lam).foldr (· ^^^ ·)
0 = 0`. -/
theorem ritDigraph_isPPosition_iff (lam : YoungDiagram) :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip lam ↔
      (rem lam).foldr (· ^^^ ·) 0 = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := ritDigraph_isOutLocallyFinite),
    ritDigraph_grundy_eq_xor]

/-- A Young diagram `lam` is a P-position in `ritDigraph` if and only if `rem lam` is a
P-position in `nimDigraph`. -/
theorem ritDigraph_isPPosition_iff_nim (lam : YoungDiagram) :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip lam ↔
      nimDigraph.IsPPosition nimDigraph_wellFounded_flip (rem lam) := by
  rw [ritDigraph_isPPosition_iff, nimDigraph_isPPosition_iff]

/-- A Young diagram `lam` is an N-position in `ritDigraph` if and only if `(rem lam).foldr (· ^^^ ·)
0 ≠ 0`. -/
theorem ritDigraph_isNPosition_iff (lam : YoungDiagram) :
    ritDigraph.IsNPosition ritDigraph_wellFounded_flip lam ↔
      (rem lam).foldr (· ^^^ ·) 0 ≠ 0 := by
  rw [← Digraph.grundy_ne_zero_iff_isNPosition (hfin := ritDigraph_isOutLocallyFinite),
    ritDigraph_grundy_eq_xor]

/-- A Young diagram `lam` is an N-position in `ritDigraph` if and only if `rem lam` is an
N-position in `nimDigraph`. -/
theorem ritDigraph_isNPosition_iff_nim (lam : YoungDiagram) :
    ritDigraph.IsNPosition ritDigraph_wellFounded_flip lam ↔
      nimDigraph.IsNPosition nimDigraph_wellFounded_flip (rem lam) := by
  rw [ritDigraph_isNPosition_iff, nimDigraph_isNPosition_iff]

end SpragueGrundyRIT

/-! ### 2. Winning strategy and mirror response (`cor:howtoplay`) -/

section HowToPlay

/-- From any N-position `lam` in `ritDigraph`, there exists a winning move to a P-position that
reduces an odd-indexed (1-based) row. -/
theorem exists_ritOddMove_isPPosition_of_isNPosition {lam : YoungDiagram}
    (hN : ritDigraph.IsNPosition ritDigraph_wellFounded_flip lam) :
    ∃ μ : YoungDiagram,
      ritOddMove lam μ ∧ ritDigraph.IsPPosition ritDigraph_wellFounded_flip μ := by
  have hpos : 0 < nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
      (rem lam) := by
    rw [← ritDigraph_grundy]
    exact Digraph.grundy_pos_iff_isNPosition.mpr hN
  obtain ⟨p, hp_adj, hp0⟩ := Digraph.exists_adj_grundy_eq hpos
  obtain ⟨μ, ⟨hodd, _, hremAt⟩, _⟩ := exists_unique_ritOddMove_of_nim_adj hp_adj
  have hadj : ritDigraph.Adj lam μ := ritDigraph_adj_iff_odd_or_even.mpr (.inl hodd)
  have hcol_le : (μ.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
    have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj).le 0
    omega
  refine ⟨μ, hodd, (Digraph.grundy_eq_zero_iff_isPPosition
    (hfin := ritDigraph_isOutLocallyFinite)).mp ?_⟩
  rw [ritDigraph_grundy, ← nimDigraph_grundy_remAtLen hcol_le, hremAt, hp0]

/-- Winning odd-row response theorem: if `lam` is a P-position (losing for the player to move) in
`ritDigraph` and the opponent makes any legal `RIT` move `lam → μ`, there exists a winning response
`μ → ν` to a P-position `ν` that reduces an odd-indexed (1-based) row. -/
theorem rit_winning_response_odd_of_isPPosition {lam μ : YoungDiagram}
    (hP : ritDigraph.IsPPosition ritDigraph_wellFounded_flip lam) (hadj : ritDigraph.Adj lam μ) :
    ∃ ν : YoungDiagram, ritOddMove μ ν ∧ ritDigraph.IsPPosition ritDigraph_wellFounded_flip ν := by
  have hN : ritDigraph.IsNPosition ritDigraph_wellFounded_flip μ :=
    Digraph.isNPosition_iff_not_isPPosition.mpr ((Digraph.isPPosition_iff.mp hP) μ hadj)
  exact exists_ritOddMove_isPPosition_of_isNPosition hN

/-- Explicit mirror response to an even-row move from a P-position: if `lam` is a P-position in
`ritDigraph` and the opponent reduces 0-indexed row `2 * m + 1` (1-indexed even row `2 * m + 2`) to
`μ`, then `ritMirrorOdd m hmove` reduces the immediately preceding 0-indexed row `2 * m` by the
exact same number of boxes `lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1)` and yields a P-position
in `ritDigraph`. -/
theorem rit_winning_response_even_mirror {lam μ : YoungDiagram} {m : ℕ}
    (hP : ritDigraph.IsPPosition ritDigraph_wellFounded_flip lam)
    (hmove : ritRowMove (2 * m + 1) lam μ) :
    ritRowMove (2 * m) μ (ritMirrorOdd m hmove) ∧
      ritOddMove μ (ritMirrorOdd m hmove) ∧
      μ.rowLen (2 * m) - (ritMirrorOdd m hmove).rowLen (2 * m) =
        lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1) ∧
      ritDigraph.IsPPosition ritDigraph_wellFounded_flip (ritMirrorOdd m hmove) := by
  let ν := ritMirrorOdd m hmove
  have hrow_ν : ritRowMove (2 * m) μ ν := ritRowMove_ritMirrorOdd m hmove
  have hodd_ν : ritOddMove μ ν := ritOddMove_ritMirrorOdd m hmove
  have hlam_adj : ritDigraph.Adj lam μ :=
    ritDigraph_adj_iff_odd_or_even.mpr (.inr (ritEvenMove_iff.mpr ⟨m, hmove⟩))
  have hμν : ritDigraph.Adj μ ν := ritDigraph_adj_iff_odd_or_even.mpr (.inl hodd_ν)
  have hcol_le : (ν.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
    have := YoungDiagram.colLen_le_of_le ((rit_lt_of_adj hμν).trans (rit_lt_of_adj hlam_adj)).le 0
    omega
  have hdiff : μ.rowLen (2 * m) - ν.rowLen (2 * m) =
      lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1) := by
    have hanti := lam.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _)
    have hlt := hmove.rowLen_lt
    rw [hmove.rowLen_eq_of_ne (j := 2 * m) (by omega)]
    rw [show ν.rowLen (2 * m) =
      lam.rowLen (2 * m) - (lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1)) from by
      simp [ν]]
    omega
  have hPν : ritDigraph.IsPPosition ritDigraph_wellFounded_flip ν := by
    refine (Digraph.grundy_eq_zero_iff_isPPosition
      (hfin := ritDigraph_isOutLocallyFinite)).mp ?_
    rw [ritDigraph_grundy, ← nimDigraph_grundy_remAtLen hcol_le, remAtLen_ritMirrorOdd m hmove,
      ← ritDigraph_grundy]
    exact Digraph.grundy_eq_zero_iff_isPPosition.mpr hP
  exact ⟨hrow_ν, hodd_ν, hdiff, hPν⟩

end HowToPlay

/-! ### 3. Section 2 examples and Section 5 partition-family applications -/

section ExamplesAndFamilies

/-- Section 2 `mex` example: `mex {0, 1, 2, 4} = 3`. -/
theorem mex_example_0124 : ({0, 1, 2, 4} : Finset ℕ).mex = 3 := by
  refine Finset.mex_eq_iff.mpr ⟨by decide, fun b hb ↦ ?_⟩
  interval_cases b <;> decide

/-- Section 2 `mex` example: `mex {1, 2, 3} = 0`. -/
theorem mex_example_123 : ({1, 2, 3} : Finset ℕ).mex = 0 :=
  Finset.mex_eq_iff.mpr ⟨by decide, fun _ hb ↦ (Nat.not_lt_zero _ hb).elim⟩

/-- Section 2 nim-sum example: `5 ⊕ 3 = 6`. -/
theorem xor_example_5_3 : 5 ^^^ 3 = 6 := by decide

private lemma foldr_xor_replicate_zero (k : ℕ) :
    (List.replicate k 0).foldr (· ^^^ ·) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl

/-- Every core (paired-row) partition `core lam` has Grundy value `0` and is a P-position in
`ritDigraph`. -/
theorem ritDigraph_grundy_core (lam : YoungDiagram) :
    ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite (core lam) = 0 := by
  rw [ritDigraph_grundy_eq_xor, rem_core, foldr_xor_replicate_zero]

/-- Every core (paired-row) partition `core lam` is a P-position in `ritDigraph`. -/
theorem ritDigraph_isPPosition_core (lam : YoungDiagram) :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip (core lam) :=
  Digraph.grundy_eq_zero_iff_isPPosition.mp (ritDigraph_grundy_core lam)

/-- The Figure 2 diagram `(5, 4, 2, 1)` has Grundy value `0` and is a P-position in `RIT`. -/
theorem ritDigraph_grundy_yd5421 :
    ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite yd5421 = 0 := by
  rw [ritDigraph_grundy_eq_xor, rem_yd5421]
  decide

/-- The Figure 2 diagram `(5, 4, 2, 1)` is a P-position in `RIT`. -/
theorem ritDigraph_isPPosition_yd5421 :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip yd5421 :=
  Digraph.grundy_eq_zero_iff_isPPosition.mp ritDigraph_grundy_yd5421

/-- `(1, 1, 1, 1)` is a P-position in `RIT` (with remnant `[0, 0]`). -/
theorem ritDigraph_isPPosition_part1111 :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip part1111 := by
  have hcol : part1111.colLen 0 = 4 := by
    rw [part1111_def]
    exact colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  have hrem : rem part1111 = [0, 0] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i <;> simp [part1111_def]
  rw [ritDigraph_isPPosition_iff, hrem]
  decide

/-- `(2, 1, 1)` is a P-position in `RIT` (with remnant `[1, 1]`). -/
theorem ritDigraph_isPPosition_part211 :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip part211 := by
  have hcol : part211.colLen 0 = 3 := by
    rw [part211_def]
    exact colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  have hrem : rem part211 = [1, 1] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i <;> simp [part211_def]
  rw [ritDigraph_isPPosition_iff, hrem]
  decide

/-- `(2, 2)` is a P-position in `RIT` (with remnant `[0]`). -/
theorem ritDigraph_isPPosition_part22 :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip part22 := by
  have hcol : part22.colLen 0 = 2 := by
    rw [part22_def]
    exact colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  have hrem : rem part22 = [0] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i; simp [part22_def]
  rw [ritDigraph_isPPosition_iff, hrem]
  decide

/-- `(3, 1)` has Grundy value `2` in `RIT` (with remnant `[2]`). -/
theorem ritDigraph_grundy_part31 :
    ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite part31 = 2 := by
  have hcol : part31.colLen 0 = 2 := by
    rw [part31_def]
    exact colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  have hrem : rem part31 = [2] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i; simp [part31_def]
  rw [ritDigraph_grundy_eq_xor, hrem]
  decide

/-- `(4)` has Grundy value `4` in `RIT` (with remnant `[4]`). -/
theorem ritDigraph_grundy_part4 :
    ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite part4 = 4 := by
  have hcol : part4.colLen 0 = 1 := by
    rw [part4_def]
    exact colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i; decide)
  have hrem : rem part4 = [4] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i; simp [part4_def]
  rw [ritDigraph_grundy_eq_xor, hrem]
  decide

/-- The staircase partition `(k, k - 1, ..., 1)` of size `k * (k + 1) / 2`. -/
def staircase (k : ℕ) : YoungDiagram :=
  ofRows (fun i : Fin k ↦ k - i.1) (fun _ _ hij ↦ by dsimp; exact Nat.sub_le_sub_left hij k)

/-- Definitional unfolding of `staircase`. -/
lemma staircase_def (k : ℕ) :
    staircase k =
      ofRows (fun i : Fin k ↦ k - i.1)
        (fun _ _ hij ↦ by dsimp; exact Nat.sub_le_sub_left hij k) := by rfl

/-- Row lengths of `staircase k`. -/
@[simp]
theorem rowLen_staircase (k i : ℕ) : (staircase k).rowLen i = if i < k then k - i else 0 := by
  rw [staircase]
  exact rowLen_ofRows (fun j : Fin k ↦ k - j.1) _ i

/-- Number of positive rows of `staircase k`. -/
@[simp]
theorem colLen_zero_staircase (k : ℕ) : (staircase k).colLen 0 = k := by
  rw [staircase]
  exact colLen_zero_ofRows_eq_of_pos _ _ fun i ↦ Nat.sub_pos_of_lt i.isLt

/-- Remnant of the staircase partition `staircase k`: `(k + 1) / 2` ones. -/
@[simp]
theorem rem_staircase (k : ℕ) : rem (staircase k) = List.replicate ((k + 1) / 2) 1 := by
  refine List.ext_getElem (by rw [length_rem, colLen_zero_staircase, List.length_replicate])
    fun i hi₁ hi₂ ↦ ?_
  rw [length_rem, colLen_zero_staircase] at hi₁
  rw [getElem_rem, List.getElem_replicate, rowLen_staircase, rowLen_staircase]
  have h2i : 2 * i < k := by omega
  rw [ite_eq_left h2i]
  by_cases h2i1 : 2 * i + 1 < k
  · rw [ite_eq_left h2i1]; omega
  · rw [ite_eq_right h2i1]; omega

/-- Normal Grundy value of `staircase k` in `ritDigraph`: `((k + 1) / 2) % 2`. -/
theorem ritDigraph_grundy_staircase (k : ℕ) :
    ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite (staircase k) =
      ((k + 1) / 2) % 2 := by
  rw [ritDigraph_grundy_eq_xor, rem_staircase]
  have hle : nimAllLeOne (List.replicate ((k + 1) / 2) 1) := fun x hx ↦ by
    rw [List.eq_of_mem_replicate hx]
  rw [foldr_xor_eq_count_one_mod_two hle, List.count_replicate]
  simp

/-- P-position classification of staircase partitions in `ritDigraph`: `staircase k` is a
P-position if and only if `k % 4 = 0 ∨ k % 4 = 3`. -/
theorem ritDigraph_isPPosition_staircase_iff (k : ℕ) :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip (staircase k) ↔
      k % 4 = 0 ∨ k % 4 = 3 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := ritDigraph_isOutLocallyFinite),
    ritDigraph_grundy_staircase]
  omega

end ExamplesAndFamilies

end Papers.arxiv_2509_03390
