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

public import Papers.arxiv_2509_03390.SpragueGrundy

/-!
# Row Impartial Terminus: Misère Play, Conway Pairs, and CGH Classification

This module formalizes Section 4 (`sec:cgh`) and Figure 3 (`fig:conwaygurvich`) of
`main.tex` (`arXiv:2509.03390v1`): the misère Grundy
correspondence `thm:misere-grit=grem`, the Conway-pair equivalence `cor:cpair`, the
Conway–Gurvich–Ho (CGH) classification of `RIT` and `k-RIT`, and the formal counterexample
showing that `RIT` and `2-RIT` are not forced.

## Main declarations

- `Papers.arxiv_2509_03390.ritDigraph_misereGrundy`,
  `ritDigraph_isMiserePPosition_iff`, `ritDigraph_isMisereNPosition_iff`:
  misère Grundy correspondence `g⁻_RIT(λ) = g⁻_Nim(rem(λ))` (`thm:misere-grit=grem`) and misère
  P/N characterizations.
- `Papers.arxiv_2509_03390.ritDigraph_conwayPair`,
  `ritDigraph_isMiserable`, `ritDigraph_isTame`, `ritDigraph_not_isPet`,
  `ritOddMove_isForced`, `ritDigraph_not_isForced`, `ritDigraph_adj_22_2`,
  `ritDigraph_adj_21_2`:
  Conway-pair equivalence (`cor:cpair`), proof that `RIT` is miserable and tame but not pet,
  forcedness along odd-row moves, and counterexamples disproving full `IsForced` on `(2, 2) → (2)`
  and `(2, 1) → (2)`.
- `Papers.arxiv_2509_03390.kRitDigraph_misereGrundy`, `kRitDigraph_conwayPair`,
  `kRitOneIso`, `kRitDigraph_one_isForced`, `kRitDigraph_one_isPet`,
  `kRitDigraph_one_isMiserable`, `kRitDigraph_one_isTame`, `kRitDigraph_two_isPet`,
  `kRitDigraph_isMiserable`, `kRitDigraph_isTame`, `kRitDigraph_not_isForced_of_two_le`,
  `kRitDigraph_not_isPet_of_three_le`:
  complete CGH classification of `k-RIT` (`fig:conwaygurvich`).

## Source correspondence

- `main.tex` (`arXiv:2509.03390v1`):
  - Section 4 (`thm:misere-grit=grem`): `ritDigraph_misereGrundy`,
    `ritDigraph_isMiserePPosition_iff`, `ritDigraph_isMisereNPosition_iff`.
  - Section 4 (`cor:cpair`): `ritDigraph_conwayPair`, `ritDigraph_isMiserable`,
    `ritDigraph_isTame`, `ritDigraph_not_isPet`, `ritOddMove_isForced`,
    `ritDigraph_not_isForced`.
  - Section 4 (`fig:conwaygurvich`, `k-RIT`): `kRitDigraph_misereGrundy`,
    `kRitDigraph_conwayPair`, `kRitOneIso`, `kRitDigraph_one_isForced`,
    `kRitDigraph_one_isPet`, `kRitDigraph_one_isMiserable`, `kRitDigraph_one_isTame`,
    `kRitDigraph_two_isPet`, `kRitDigraph_isMiserable`, `kRitDigraph_isTame`,
    `kRitDigraph_not_isForced_of_two_le`, `kRitDigraph_not_isPet_of_three_le`.

## Formalization Notes

- Statement discrepancy in `cor:cpair` and `fig:conwaygurvich` (`arXiv:2509.03390v1`): `RIT` (and
  already `2-RIT`) is **not forced** under Definition `D.DTP(1)`. The even-row moves
  `(2, 2) → (2)` and `(2, 1) → (2)` leave the `(0, 1)/(1, 0)` locus to `(2, 2)`. Forcedness holds
  only for `0-RIT`, `1-RIT`, or along odd-row moves (`ritOddMove_isForced`).
- Proof omission in `thm:misere-grit=grem`: when `λ ≠ ⊥` has `rem λ` all zeros (`λ = core λ`),
  `rem λ` is a terminal sink in `nimDigraph` (`g⁻ = 1`), whereas `λ` is non-terminal in
  `ritDigraph`; attaining option value `0` requires an explicit even-row move reducing the last row
  by `1` (`exists_ritEvenMove_rem_singleton_one_of_isSink_rem`).
-/

public section

namespace Papers.arxiv_2509_03390

/-! ### 1. Misère Grundy theorem for Row Impartial Terminus (`thm:misere-grit=grem`) -/

section MisereGrundyRIT

private lemma ritDigraph_misereGrundy_bot :
    ritDigraph.misereGrundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite ⊥ = 1 :=
  Digraph.misereGrundy_eq_one_of_isSink (ritDigraph_isSink_iff.mpr rfl)

private lemma exists_ritEvenMove_rem_singleton_one_of_isSink_rem {lam : YoungDiagram}
    (hne : lam ≠ ⊥) (hsink : nimDigraph.IsSink (rem lam)) :
    ∃ μ : YoungDiagram, ritDigraph.Adj lam μ ∧
      nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem μ) =
        0 := by
  have hzero_mem := nimDigraph_isSink_iff.mp hsink
  have hpair : ∀ m : ℕ, lam.rowLen (2 * m) = lam.rowLen (2 * m + 1) := by
    intro m
    by_cases hm : m < (rem lam).length
    · have hget := hzero_mem _ (List.getElem_mem hm)
      rw [getElem_rem] at hget
      have hle := lam.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _)
      omega
    · rw [length_rem] at hm
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
  have hcol_pos : 0 < lam.colLen 0 := by
    by_contra h0
    have hbot : lam = ⊥ := eq_bot_iff_rowLen_zero.mpr
      (YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega))
    exact hne hbot
  have hcol_even : 2 * (lam.colLen 0 / 2) = lam.colLen 0 := by
    by_contra hodd
    have hmem : (2 * (lam.colLen 0 / 2), 0) ∈ lam :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hpos := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hzero : lam.rowLen (2 * (lam.colLen 0 / 2) + 1) = 0 :=
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    have := hpair (lam.colLen 0 / 2)
    omega
  have hcol_ge : 2 ≤ lam.colLen 0 := by omega
  let m₀ : ℕ := lam.colLen 0 / 2 - 1
  have hm₀_eq : 2 * m₀ + 2 = lam.colLen 0 := by omega
  have hpos_last : 0 < lam.rowLen (2 * m₀ + 1) := by
    have hmem : (2 * m₀ + 1, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hzero_next : lam.rowLen (2 * m₀ + 1 + 1) = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
  let c : ℕ := lam.rowLen (2 * m₀ + 1) - 1
  have hc_lo : lam.rowLen (2 * m₀ + 1 + 1) ≤ c := by rw [hzero_next]; exact Nat.zero_le c
  have hc_hi : c < lam.rowLen (2 * m₀ + 1) := by dsimp [c]; omega
  let μ := ritRowReduce lam (2 * m₀ + 1) c hc_lo hc_hi.le
  have hadj : ritDigraph.Adj lam μ :=
    ritDigraph_adj_iff_row.mpr ⟨2 * m₀ + 1, c, hc_lo, hc_hi, fun j ↦
      rowLen_ritRowReduce lam (2 * m₀ + 1) c hc_lo hc_hi.le j⟩
  have hμ_row_2m₀ : 0 < μ.rowLen (2 * m₀) := by
    change 0 < (ritRowReduce lam (2 * m₀ + 1) c hc_lo hc_hi.le).rowLen (2 * m₀)
    rw [rowLen_ritRowReduce, ite_eq_right (by omega), hpair m₀]
    exact hpos_last
  have hμ_col_gt : 2 * m₀ < μ.colLen 0 :=
    (μ.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hμ_row_2m₀))
  have hμ_col_le : μ.colLen 0 ≤ 2 * m₀ + 2 :=
    (YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj).le 0).trans hm₀_eq.symm.le
  have hμ_len : (rem μ).length = m₀ + 1 := by
    rw [length_rem]
    omega
  have hrem_eq : rem μ = List.replicate m₀ 0 ++ [1] := by
    refine List.ext_getElem (by simp [hμ_len]) fun j hj₁ hj₂ ↦ ?_
    rw [hμ_len] at hj₁
    rw [getElem_rem]
    change (ritRowReduce lam (2 * m₀ + 1) c hc_lo hc_hi.le).rowLen (2 * j) -
        (ritRowReduce lam (2 * m₀ + 1) c hc_lo hc_hi.le).rowLen (2 * j + 1) = _
    rw [rowLen_ritRowReduce, rowLen_ritRowReduce, ite_eq_right (by omega)]
    by_cases hjm : j = m₀
    · subst hjm
      rw [ite_eq_left rfl, List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton, hpair m₀, c]
      omega
    · have hlt : j < m₀ := by omega
      rw [ite_eq_right (by omega), List.getElem_append_left (by simp [hlt]),
        List.getElem_replicate, hpair j, Nat.sub_self]
  have hle_one : nimAllLeOne (rem μ) := by
    intro x hx
    rw [hrem_eq, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl <;> omega
  have hcnt : (rem μ).count 1 = 1 := by
    rw [hrem_eq, List.count_append, List.count_replicate]
    simp
  refine ⟨μ, hadj, ?_⟩
  rw [nimDigraph_misereGrundy_of_all_le_one hle_one, hcnt]
  decide

private lemma ritDigraph_misereGrundy_aux :
    ∀ (n : ℕ) (lam : YoungDiagram), lam.card ≤ n →
      ritDigraph.misereGrundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam =
        nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem lam)
  | 0, lam, hcard => by
    have hsink : ritDigraph.IsSink lam := fun μ hadj ↦ by
      have hlt := ritCard_lt_of_adj hadj
      omega
    have hbot : lam = ⊥ := ritDigraph_isSink_iff.mp hsink
    subst hbot
    rw [ritDigraph_misereGrundy_bot, rem_bot, nimDigraph_misereGrundy_nil]
  | n + 1, lam, hcard => by
    by_cases hbot : lam = ⊥
    · subst hbot
      rw [ritDigraph_misereGrundy_bot, rem_bot, nimDigraph_misereGrundy_nil]
    · have hnsink_lam : ¬ ritDigraph.IsSink lam := by
        rwa [ritDigraph_isSink_iff]
      by_cases hsink_rem : nimDigraph.IsSink (rem lam)
      · rw [Digraph.misereGrundy_eq_one_of_isSink hsink_rem]
        refine (Digraph.misereGrundy_eq_iff hnsink_lam).mpr ⟨fun μ hadj ↦ ?_, fun b hb ↦ ?_⟩
        · have hμ_card : μ.card ≤ n := Nat.le_of_lt_succ ((ritCard_lt_of_adj hadj).trans_le hcard)
          rcases ritDigraph_adj_iff_odd_or_even.mp hadj with hodd | heven
          · exact (hsink_rem _ (remAtLen_adj_of_ritOddMove hodd)).elim
          · obtain ⟨ν, hν_odd, hν_mg⟩ :=
              exists_ritOddMove_misereGrundy_rem_eq_of_ritEvenMove heven
            have hμν : ritDigraph.Adj μ ν := ritDigraph_adj_iff_odd_or_even.mpr (.inl hν_odd)
            have hν_card : ν.card ≤ n := (ritCard_lt_of_adj hμν).le.trans hμ_card
            have hne := Digraph.misereGrundy_ne_of_adj (hwf := ritDigraph_wellFounded_flip)
              (hfin := ritDigraph_isOutLocallyFinite) hμν
            rw [ritDigraph_misereGrundy_aux n ν hν_card, hν_mg,
              Digraph.misereGrundy_eq_one_of_isSink hsink_rem] at hne
            exact hne.symm
        · obtain rfl : b = 0 := by omega
          obtain ⟨μ, hadj, hμ0⟩ := exists_ritEvenMove_rem_singleton_one_of_isSink_rem hbot hsink_rem
          have hμ_card : μ.card ≤ n := Nat.le_of_lt_succ ((ritCard_lt_of_adj hadj).trans_le hcard)
          exact ⟨μ, hadj, (ritDigraph_misereGrundy_aux n μ hμ_card).trans hμ0⟩
      · refine (Digraph.misereGrundy_eq_iff hnsink_lam).mpr ⟨fun μ hadj ↦ ?_, fun b hb ↦ ?_⟩
        · have hμ_card : μ.card ≤ n := Nat.le_of_lt_succ ((ritCard_lt_of_adj hadj).trans_le hcard)
          rw [ritDigraph_misereGrundy_aux n μ hμ_card]
          rcases ritDigraph_adj_iff_odd_or_even.mp hadj with hodd | heven
          · have hcol_le : (μ.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
              have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj).le 0
              omega
            rw [← nimDigraph_misereGrundy_remAtLen hcol_le]
            exact Digraph.misereGrundy_ne_of_adj (remAtLen_adj_of_ritOddMove hodd)
          · obtain ⟨ν, hν_odd, hν_mg⟩ :=
              exists_ritOddMove_misereGrundy_rem_eq_of_ritEvenMove heven
            have hμν : ritDigraph.Adj μ ν := ritDigraph_adj_iff_odd_or_even.mpr (.inl hν_odd)
            have hν_card : ν.card ≤ n := (ritCard_lt_of_adj hμν).le.trans hμ_card
            have hne := Digraph.misereGrundy_ne_of_adj (hwf := ritDigraph_wellFounded_flip)
              (hfin := ritDigraph_isOutLocallyFinite) hμν
            rw [ritDigraph_misereGrundy_aux n ν hν_card, ritDigraph_misereGrundy_aux n μ hμ_card,
              hν_mg] at hne
            exact hne.symm
        · obtain ⟨p, hp_adj, hp_b⟩ := Digraph.exists_adj_misereGrundy_eq hsink_rem hb
          obtain ⟨μ, ⟨hodd, _, hremAt⟩, _⟩ := exists_unique_ritOddMove_of_nim_adj hp_adj
          have hadj : ritDigraph.Adj lam μ := ritDigraph_adj_iff_odd_or_even.mpr (.inl hodd)
          have hμ_card : μ.card ≤ n := Nat.le_of_lt_succ ((ritCard_lt_of_adj hadj).trans_le hcard)
          have hcol_le : (μ.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
            have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj).le 0
            omega
          refine ⟨μ, hadj, ?_⟩
          rw [ritDigraph_misereGrundy_aux n μ hμ_card, ← nimDigraph_misereGrundy_remAtLen hcol_le,
            hremAt, hp_b]

/-- Main misère Grundy theorem for `RIT`: for every Young diagram `lam`, the misère Grundy value
of `lam` in `ritDigraph` equals the misère Grundy value of `rem lam` in `nimDigraph`. -/
theorem ritDigraph_misereGrundy (lam : YoungDiagram) :
    ritDigraph.misereGrundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam =
      nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (rem lam) :=
  ritDigraph_misereGrundy_aux lam.card lam le_rfl

/-- Misère P-position characterization of `RIT` via `rem lam` in `nimDigraph`. -/
theorem ritDigraph_isMiserePPosition_iff (lam : YoungDiagram) :
    ritDigraph.IsMiserePPosition ritDigraph_wellFounded_flip lam ↔
      nimDigraph.IsMiserePPosition nimDigraph_wellFounded_flip (rem lam) := by
  rw [← Digraph.misereGrundy_eq_zero_iff_isMiserePPosition (hfin := ritDigraph_isOutLocallyFinite),
    ← Digraph.misereGrundy_eq_zero_iff_isMiserePPosition (hfin := nimDigraph_isOutLocallyFinite),
    ritDigraph_misereGrundy]

/-- Misère N-position characterization of `RIT` via `rem lam` in `nimDigraph`. -/
theorem ritDigraph_isMisereNPosition_iff (lam : YoungDiagram) :
    ritDigraph.IsMisereNPosition ritDigraph_wellFounded_flip lam ↔
      nimDigraph.IsMisereNPosition nimDigraph_wellFounded_flip (rem lam) := by
  rw [Digraph.isMisereNPosition_iff_not_isMiserePPosition,
    Digraph.isMisereNPosition_iff_not_isMiserePPosition, ritDigraph_isMiserePPosition_iff]

end MisereGrundyRIT

/-! ### 2. Conway pairs and CGH classification of `RIT` (`cor:cpair`) -/

section ConwayPairAndCGH

/-- Conway-pair equivalence for `RIT`: for every Young diagram `lam`, the Conway pair of `lam` in
`ritDigraph` equals the Conway pair of `rem lam` in `nimDigraph`. -/
theorem ritDigraph_conwayPair (lam : YoungDiagram) :
    ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam =
      nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (rem lam) := by
  rw [Digraph.conwayPair_def, Digraph.conwayPair_def, ritDigraph_grundy, ritDigraph_misereGrundy]

/-- The `RIT` game digraph `ritDigraph` is miserable in the CGH classification. -/
theorem ritDigraph_isMiserable :
    ritDigraph.IsMiserable ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite := by
  intro lam
  by_cases h01 :
      ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam =
        (0, 1) ∨
      ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam = (1, 0)
  · exact .inl h01
  · have hnot01 : nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (rem lam) ≠ (0, 1) := by
      rw [← ritDigraph_conwayPair]; exact fun h ↦ h01 (.inl h)
    have hnot10 : nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (rem lam) ≠ (1, 0) := by
      rw [← ritDigraph_conwayPair]; exact fun h ↦ h01 (.inr h)
    have htwo : ∃ x ∈ rem lam, 2 ≤ x := by
      by_contra hnone
      have hle : nimAllLeOne (rem lam) := fun x hx ↦ by
        by_contra hgt
        exact hnone ⟨x, hx, by omega⟩
      rw [nimDigraph_conwayPair_of_all_le_one hle] at hnot01 hnot10
      split_ifs at hnot01 hnot10 with h
      · exact hnot01 rfl
      · exact hnot10 rfl
    rcases nimDigraph_isMiserable (rem lam) with (h | h) | hnone | ⟨⟨p₀, hp₀, hc₀⟩, ⟨p₁, hp₁, hc₁⟩⟩
    · exact (hnot01 h).elim
    · exact (hnot10 h).elim
    · right; left
      intro μ hadj
      rcases ritDigraph_adj_iff_odd_or_even.mp hadj with hodd | heven
      · have hcol_le : (μ.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
          have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj).le 0
          omega
        have hcp := hnone _ (remAtLen_adj_of_ritOddMove hodd)
        rwa [nimDigraph_conwayPair_remAtLen hcol_le, ← ritDigraph_conwayPair] at hcp
      · obtain ⟨m, hm⟩ := ritEvenMove_iff.mp heven
        obtain ⟨x, hx, hx2⟩ := htwo
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hrem_j : 2 ≤ lam.rowLen (2 * j) - lam.rowLen (2 * j + 1) := by
          simpa [getElem_rem] using hx2
        have hμ_row_2j : μ.rowLen (2 * j) = lam.rowLen (2 * j) :=
          hm.rowLen_eq_of_ne (j := 2 * j) (by omega)
        have hμ_row_2j1 : μ.rowLen (2 * j + 1) ≤ lam.rowLen (2 * j + 1) := by
          by_cases hjm : j = m
          · subst hjm; exact hm.rowLen_lt.le
          · exact (hm.rowLen_eq_of_ne (j := 2 * j + 1) (by omega)).le
        have hμ_pos : 0 < μ.rowLen (2 * j) := by omega
        have hμ_col : 2 * j < μ.colLen 0 :=
          μ.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hμ_pos)
        have hj_μ : j < (rem μ).length := by rw [length_rem]; omega
        have htwo_μ : ∃ y ∈ rem μ, 2 ≤ y := by
          refine ⟨(rem μ)[j], List.getElem_mem hj_μ, ?_⟩
          rw [getElem_rem]
          omega
        rw [ritDigraph_conwayPair, nimDigraph_conwayPair_of_exists_two_le htwo_μ]
        exact ⟨fun h ↦ by have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h; omega,
          fun h ↦ by have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h; omega⟩
    · right; right
      obtain ⟨μ₀, ⟨hodd₀, _, hrem₀⟩, _⟩ := exists_unique_ritOddMove_of_nim_adj hp₀
      obtain ⟨μ₁, ⟨hodd₁, _, hrem₁⟩, _⟩ := exists_unique_ritOddMove_of_nim_adj hp₁
      have hadj₀ : ritDigraph.Adj lam μ₀ := ritDigraph_adj_iff_odd_or_even.mpr (.inl hodd₀)
      have hadj₁ : ritDigraph.Adj lam μ₁ := ritDigraph_adj_iff_odd_or_even.mpr (.inl hodd₁)
      have hcol₀ : (μ₀.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
        have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj₀).le 0
        omega
      have hcol₁ : (μ₁.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
        have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj₁).le 0
        omega
      refine ⟨⟨μ₀, hadj₀, ?_⟩, ⟨μ₁, hadj₁, ?_⟩⟩
      · rwa [ritDigraph_conwayPair, ← nimDigraph_conwayPair_remAtLen hcol₀, hrem₀]
      · rwa [ritDigraph_conwayPair, ← nimDigraph_conwayPair_remAtLen hcol₁, hrem₁]

/-- The `RIT` game digraph `ritDigraph` is tame in the CGH classification. -/
theorem ritDigraph_isTame :
    ritDigraph.IsTame ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite :=
  ritDigraph_isMiserable.isTame

/-- The `RIT` game digraph `ritDigraph` is not pet, witnessed by `(4, 2, 2)` (with remnant
`[2, 2]` and Conway pair `(0, 0)`). -/
theorem ritDigraph_not_isPet :
    ¬ ritDigraph.IsPet ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite := by
  intro hpet
  let lam := ofRows ![4, 2, 2]
  have hcol : lam.colLen 0 = 3 :=
    colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  have hrem : rem lam = [2, 2] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i <;> simp [lam]
  have hcp : ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam =
      (0, 0) := by
    rw [ritDigraph_conwayPair, hrem, nimDigraph_conwayPair_two_two]
  rcases hpet lam with h | h | ⟨k, hk, hkk⟩
  · rw [hcp] at h; exact absurd h (by decide)
  · rw [hcp] at h; exact absurd h (by decide)
  · rw [hcp] at hkk
    have h0 := congrArg Prod.fst hkk
    omega

/-- Forcedness holds along every odd-row `RIT` move: if `ritOddMove lam μ`, then `(0, 1)` moves
to `(1, 0)` and `(1, 0)` moves to `(0, 1)`. -/
theorem ritOddMove_isForced {lam μ : YoungDiagram} (hodd : ritOddMove lam μ) :
    (ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam = (0, 1) →
      ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite μ = (1, 0)) ∧
    (ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite lam = (1, 0) →
      ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite μ =
        (0, 1)) := by
  have hadj : ritDigraph.Adj lam μ := ritDigraph_adj_iff_odd_or_even.mpr (.inl hodd)
  have hcol_le : (μ.colLen 0 + 1) / 2 ≤ (lam.colLen 0 + 1) / 2 := by
    have := YoungDiagram.colLen_le_of_le (rit_lt_of_adj hadj).le 0
    omega
  have hf := nimDigraph_isForced (remAtLen_adj_of_ritOddMove hodd)
  rw [← ritDigraph_conwayPair, nimDigraph_conwayPair_remAtLen hcol_le,
    ← ritDigraph_conwayPair] at hf
  exact hf

/-- Legal `RIT` move `(2, 2) → (2)` on row 2. -/
theorem ritDigraph_adj_22_2 : ritDigraph.Adj (ofRows ![2, 2]) (ofRows ![2]) := by
  refine ritDigraph_adj_iff_row.mpr ⟨1, 0, by simp, by simp, fun j ↦ ?_⟩
  rcases lt_or_ge j 2 with hj | hj
  · interval_cases j <;> simp
  · simp [show j ≠ 1 by omega, show ¬ j < 2 by omega, show ¬ j < 1 by omega]

/-- Legal `RIT` move `(2, 1) → (2)` on row 2. -/
theorem ritDigraph_adj_21_2 : ritDigraph.Adj (ofRows ![2, 1]) (ofRows ![2]) := by
  refine ritDigraph_adj_iff_row.mpr ⟨1, 0, by simp, by simp, fun j ↦ ?_⟩
  rcases lt_or_ge j 2 with hj | hj
  · interval_cases j <;> simp
  · simp [show j ≠ 1 by omega, show ¬ j < 2 by omega, show ¬ j < 1 by omega]

/-- Conway pair of `(2, 2)` in `ritDigraph` is `(0, 1)`. -/
theorem ritDigraph_conwayPair_22 :
    ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite
      (ofRows ![2, 2]) = (0, 1) := by
  have hcol : (ofRows ![2, 2]).colLen 0 = 2 :=
    colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  have hrem : rem (ofRows ![2, 2]) = [0] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i; simp
  rw [ritDigraph_conwayPair, hrem, nimDigraph_conwayPair_of_all_le_one (fun x hx ↦ by
    simp only [List.mem_singleton] at hx; subst hx; omega)]
  decide

/-- Conway pair of `(2, 1)` in `ritDigraph` is `(1, 0)`. -/
theorem ritDigraph_conwayPair_21 :
    ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite
      (ofRows ![2, 1]) = (1, 0) := by
  have hcol : (ofRows ![2, 1]).colLen 0 = 2 :=
    colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  have hrem : rem (ofRows ![2, 1]) = [1] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i; simp
  rw [ritDigraph_conwayPair, hrem, nimDigraph_conwayPair_of_all_le_one (fun x hx ↦ by
    simp only [List.mem_singleton] at hx; subst hx; omega)]
  decide

/-- Conway pair of `(2)` in `ritDigraph` is `(2, 2)`. -/
theorem ritDigraph_conwayPair_2 :
    ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite
      (ofRows ![2]) = (2, 2) := by
  have hcol : (ofRows ![2]).colLen 0 = 1 :=
    colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i; decide)
  have hrem : rem (ofRows ![2]) = [2] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i; simp
  rw [ritDigraph_conwayPair, hrem,
    nimDigraph_conwayPair_of_exists_two_le ⟨2, List.mem_singleton_self _, le_rfl⟩]
  decide

/-- Erratum disproof: `ritDigraph` is **not** forced, witnessed by `(2, 2) → (2)` (taking `(0, 1)`
to `(2, 2)`) as well as `(2, 1) → (2)` (taking `(1, 0)` to `(2, 2)`). -/
theorem ritDigraph_not_isForced :
    ¬ ritDigraph.IsForced ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite := by
  intro hfor
  have hbad := (hfor ritDigraph_adj_22_2).1 ritDigraph_conwayPair_22
  rw [ritDigraph_conwayPair_2] at hbad
  exact absurd hbad (by decide)

end ConwayPairAndCGH

/-! ### 3. CGH classification of `k-RIT` (Figure 3) -/

section KRitCGH

/-- Because `kRitSet k` is forward-closed, the misère Grundy value of `x` in `kRitDigraph k`
agrees with that of `x.1` in `ritDigraph`. -/
theorem kRitDigraph_misereGrundy (k : ℕ) (x : kRitSet k) :
    (kRitDigraph k).misereGrundy (kRitDigraph_wellFounded_flip k)
        (kRitDigraph_isOutLocallyFinite k) x =
      ritDigraph.misereGrundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite x.1 :=
  Digraph.Induce.misereGrundy_eq ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite
    (fun _ _ ↦ kRitSet_forwardClosed) (kRitDigraph_wellFounded_flip k)
    (kRitDigraph_isOutLocallyFinite k) x

/-- Because `kRitSet k` is forward-closed, the Conway pair of `x` in `kRitDigraph k` agrees with
that of `x.1` in `ritDigraph` (and hence with `rem x.1` in `nimDigraph`). -/
theorem kRitDigraph_conwayPair (k : ℕ) (x : kRitSet k) :
    (kRitDigraph k).conwayPair (kRitDigraph_wellFounded_flip k)
        (kRitDigraph_isOutLocallyFinite k) x =
      ritDigraph.conwayPair ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite x.1 :=
  Digraph.Induce.conwayPair_eq ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite
    (fun _ _ ↦ kRitSet_forwardClosed) (kRitDigraph_wellFounded_flip k)
    (kRitDigraph_isOutLocallyFinite k) x

private lemma induce_isMiserable_of_forwardClosed {V : Type*} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (hfinS : (G.induce S).IsOutLocallyFinite)
    (hmis : G.IsMiserable hwf hfin) : (G.induce S).IsMiserable hwfS hfinS := by
  intro x
  rcases hmis x.1 with (hx | hx) | hnone | ⟨⟨t₀, hxt₀, ht₀⟩, ⟨t₁, hxt₁, ht₁⟩⟩
  · exact .inl (.inl (by rwa [Digraph.Induce.conwayPair_eq hwf hfin hS hwfS hfinS x]))
  · exact .inl (.inr (by rwa [Digraph.Induce.conwayPair_eq hwf hfin hS hwfS hfinS x]))
  · refine .inr (.inl fun y hxy ↦ ?_)
    have h1 := hnone y.1 (Digraph.induce_adj.mp hxy)
    rwa [← Digraph.Induce.conwayPair_eq hwf hfin hS hwfS hfinS y] at h1
  · have ht₀S : t₀ ∈ S := hS x.2 hxt₀
    have ht₁S : t₁ ∈ S := hS x.2 hxt₁
    refine .inr (.inr ⟨⟨⟨t₀, ht₀S⟩, Digraph.induce_adj.mpr hxt₀, ?_⟩,
      ⟨⟨t₁, ht₁S⟩, Digraph.induce_adj.mpr hxt₁, ?_⟩⟩)
    · rwa [Digraph.Induce.conwayPair_eq hwf hfin hS hwfS hfinS ⟨t₀, ht₀S⟩]
    · rwa [Digraph.Induce.conwayPair_eq hwf hfin hS hwfS hfinS ⟨t₁, ht₁S⟩]

/-- For every `k : ℕ`, `k-RIT` (`kRitDigraph k`) is miserable. -/
theorem kRitDigraph_isMiserable (k : ℕ) :
    (kRitDigraph k).IsMiserable (kRitDigraph_wellFounded_flip k)
      (kRitDigraph_isOutLocallyFinite k) :=
  induce_isMiserable_of_forwardClosed ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite
    (fun _ _ ↦ kRitSet_forwardClosed) (kRitDigraph_wellFounded_flip k)
    (kRitDigraph_isOutLocallyFinite k) ritDigraph_isMiserable

/-- For every `k : ℕ`, `k-RIT` (`kRitDigraph k`) is tame. -/
theorem kRitDigraph_isTame (k : ℕ) :
    (kRitDigraph k).IsTame (kRitDigraph_wellFounded_flip k) (kRitDigraph_isOutLocallyFinite k) :=
  (kRitDigraph_isMiserable k).isTame

/-- Explicit digraph isomorphism between `1-RIT` (`kRitDigraph 1`) and `Digraph.nimHeap`. -/
def kRitOneIso : (kRitDigraph 1).Iso Digraph.nimHeap where
  toFun x := x.1.rowLen 0
  invFun n := ⟨ofRows ![n] (Fin.antitone_iff_succ_le.mpr fun i ↦ Fin.elim0 i),
    colLen_zero_ofRows_le _ _⟩
  left_inv x := Subtype.ext <| YoungDiagram.rowLen_injective (funext fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hcol : x.1.colLen 0 ≤ 1 := x.2
      rw [rowLen_ofRows, dite_eq_right (by omega)]
      exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans hj)).symm)
  right_inv n := by simp
  map_rel_iff' {x y} := by
    change Digraph.nimHeap.Adj (x.1.rowLen 0) (y.1.rowLen 0) ↔ (kRitDigraph 1).Adj x y
    rw [Digraph.nimHeap_adj_iff, kRitDigraph_adj_iff, ritDigraph_adj_iff_row]
    have hx : x.1.colLen 0 ≤ 1 := x.2
    have hy : y.1.colLen 0 ≤ 1 := y.2
    constructor
    · intro hlt
      refine ⟨0, y.1.rowLen 0, ?_, hlt, fun j ↦ ?_⟩
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hx]
        exact Nat.zero_le _
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · rfl
        · rw [ite_eq_right (by omega), YoungDiagram.rowLen_eq_zero_of_colLen_le (hx.trans hj),
            YoungDiagram.rowLen_eq_zero_of_colLen_le (hy.trans hj)]
    · rintro ⟨i, c, _, hhi, hrow⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [hrow 0, ite_eq_left rfl]; exact hhi
      · have h0 : x.1.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (hx.trans hi)
        omega

/-- `1-RIT` (`kRitDigraph 1`) is forced. -/
theorem kRitDigraph_one_isForced :
    (kRitDigraph 1).IsForced (kRitDigraph_wellFounded_flip 1) (kRitDigraph_isOutLocallyFinite 1) :=
  (kRitOneIso.isForced_iff (kRitDigraph_wellFounded_flip 1) (kRitDigraph_isOutLocallyFinite 1)
    Digraph.nimHeap_wellFounded_flip Digraph.nimHeap_isOutLocallyFinite).mp
    Digraph.nimHeap_isForced

/-- `1-RIT` (`kRitDigraph 1`) is pet. -/
theorem kRitDigraph_one_isPet :
    (kRitDigraph 1).IsPet (kRitDigraph_wellFounded_flip 1) (kRitDigraph_isOutLocallyFinite 1) :=
  (kRitOneIso.isPet_iff (kRitDigraph_wellFounded_flip 1) (kRitDigraph_isOutLocallyFinite 1)
    Digraph.nimHeap_wellFounded_flip Digraph.nimHeap_isOutLocallyFinite).mp Digraph.nimHeap_isPet

/-- `1-RIT` (`kRitDigraph 1`) is miserable. -/
theorem kRitDigraph_one_isMiserable :
    (kRitDigraph 1).IsMiserable (kRitDigraph_wellFounded_flip 1)
      (kRitDigraph_isOutLocallyFinite 1) :=
  kRitDigraph_isMiserable 1

/-- `1-RIT` (`kRitDigraph 1`) is tame. -/
theorem kRitDigraph_one_isTame :
    (kRitDigraph 1).IsTame (kRitDigraph_wellFounded_flip 1) (kRitDigraph_isOutLocallyFinite 1) :=
  kRitDigraph_isTame 1

/-- `2-RIT` (`kRitDigraph 2`) is pet (every 2-row position has remnant length at most `1`, so its
Conway pair is `(0, 1)`, `(1, 0)`, or `(d, d)` with `d ≥ 2`). -/
theorem kRitDigraph_two_isPet :
    (kRitDigraph 2).IsPet (kRitDigraph_wellFounded_flip 2) (kRitDigraph_isOutLocallyFinite 2) := by
  intro x
  rw [kRitDigraph_conwayPair, ritDigraph_conwayPair]
  have hlen : (rem x.1).length ≤ 1 := by
    rw [length_rem]
    have hx : x.1.colLen 0 ≤ 2 := x.2
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen with h0 | h1
  · have hrem_nil : rem x.1 = [] := List.eq_nil_iff_length_eq_zero.mpr h0
    exact .inl (by rw [hrem_nil, nimDigraph_conwayPair_nil])
  · obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp h1
    rw [hd]
    rcases d with _ | _ | d'
    · exact .inl (by
        rw [nimDigraph_conwayPair_of_all_le_one (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; subst hz; omega)]
        decide)
    · exact .inr (.inl (by
        rw [nimDigraph_conwayPair_of_all_le_one (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; subst hz; omega)]
        decide))
    · refine .inr (.inr ⟨d' + 2, by omega, ?_⟩)
      rw [nimDigraph_conwayPair_of_exists_two_le ⟨d' + 2, List.mem_singleton_self _, by omega⟩]
      simp [Nat.xor_zero]

/-- `2-RIT` (`kRitDigraph 2`) is miserable. -/
theorem kRitDigraph_two_isMiserable :
    (kRitDigraph 2).IsMiserable (kRitDigraph_wellFounded_flip 2)
      (kRitDigraph_isOutLocallyFinite 2) :=
  kRitDigraph_two_isPet.isMiserable

/-- `2-RIT` (`kRitDigraph 2`) is tame. -/
theorem kRitDigraph_two_isTame :
    (kRitDigraph 2).IsTame (kRitDigraph_wellFounded_flip 2) (kRitDigraph_isOutLocallyFinite 2) :=
  kRitDigraph_two_isPet.isTame

/-- Erratum disproof: for every `k ≥ 2` (in particular `2-RIT`), `k-RIT` is **not** forced,
witnessed by `(2, 2) → (2)`. -/
theorem kRitDigraph_not_isForced_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ (kRitDigraph k).IsForced (kRitDigraph_wellFounded_flip k)
      (kRitDigraph_isOutLocallyFinite k) := by
  intro hfor
  let x : kRitSet k := ⟨ofRows ![2, 2], (colLen_zero_ofRows_le _ _).trans hk⟩
  let y : kRitSet k := ⟨ofRows ![2], (colLen_zero_ofRows_le _ _).trans (by omega)⟩
  have hadj : (kRitDigraph k).Adj x y := kRitDigraph_adj_iff.mpr ritDigraph_adj_22_2
  have hx : (kRitDigraph k).conwayPair (kRitDigraph_wellFounded_flip k)
      (kRitDigraph_isOutLocallyFinite k) x = (0, 1) := by
    rw [kRitDigraph_conwayPair]; exact ritDigraph_conwayPair_22
  have hy : (kRitDigraph k).conwayPair (kRitDigraph_wellFounded_flip k)
      (kRitDigraph_isOutLocallyFinite k) y = (2, 2) := by
    rw [kRitDigraph_conwayPair]; exact ritDigraph_conwayPair_2
  have hbad := (hfor hadj).1 hx
  rw [hy] at hbad
  exact absurd hbad (by decide)

/-- For every `k ≥ 3`, `k-RIT` fails to be pet, witnessed by `(4, 2, 2)`. -/
theorem kRitDigraph_not_isPet_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ¬ (kRitDigraph k).IsPet (kRitDigraph_wellFounded_flip k)
      (kRitDigraph_isOutLocallyFinite k) := by
  intro hpet
  let lam := ofRows ![4, 2, 2]
  have hcol : lam.colLen 0 = 3 :=
    colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  let x : kRitSet k := ⟨lam, hcol.le.trans hk⟩
  have hrem : rem lam = [2, 2] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁
    interval_cases i <;> simp [lam]
  have hcp : (kRitDigraph k).conwayPair (kRitDigraph_wellFounded_flip k)
      (kRitDigraph_isOutLocallyFinite k) x = (0, 0) := by
    rw [kRitDigraph_conwayPair, ritDigraph_conwayPair, hrem, nimDigraph_conwayPair_two_two]
  rcases hpet x with h | h | ⟨m, hm, hmm⟩
  · rw [hcp] at h; exact absurd h (by decide)
  · rw [hcp] at h; exact absurd h (by decide)
  · rw [hcp] at hmm
    have h0 := congrArg Prod.fst hmm
    omega

end KRitCGH

end Papers.arxiv_2509_03390
