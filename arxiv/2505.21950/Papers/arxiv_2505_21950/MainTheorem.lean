module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Rooney, "Winning Probabilities of
   Balanced and Nontransitive n-tuples of Dice", arXiv:2505.21950,
   https://arxiv.org/abs/2505.21950. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21950.ParameterBridge
public import Papers.arxiv_2505_21950.CentralWordConstruction

/-!
# Main Theorems: Characterization and Least Upper Bound for Balanced Nontransitive Dice

Formalizes the main theorems of Section 1 and the Section 3 proof of `\label{mainThm}` in
Joshua E. Rooney, *Winning Probabilities of Balanced and Nontransitive $n$-tuples of Dice*
(`arXiv:2505.21950v1`), under standard Lean axioms:

1. **Bogdanov–Komisarski upper bound**:
   `bogdanov_komisarski_bound` and `bogdanov_komisarski_bound_nontransitive` show
   `diceWinProb D ≤ rooneyPi n` for `3 ≤ n`, and `winning_prob_mem_rat` shows `diceWinProb D`
   is rational for any `UniformDie α` tuple.
2. **Main realization theorem**:
   `main_theorem_nat` constructs an `m`-sided Steinhaus–Trybula `n`-tuple over `ℕ` (and
   `main_theorem` lifts it to `UniformDie ℕ+`) attaining any rational `p ∈ (1 / 2, rooneyPi n]`
   for `3 ≤ n`, splitting at `p = rooneyPi n` (forced to `n = 4` via Niven rationality) and
   `p < rooneyPi n` (`n = 3`, `n = 4`, and `5 ≤ n`).
3. **Kim–Kim–Lee–Lim–So triple theorem**:
   `kklls_triple_theorem` specializes `main_theorem` to `n = 3` and `(-1 + Real.sqrt 5) / 2`.
4. **Complete characterization and least upper bound**:
   `realizableWinProbs`, `mem_realizableWinProbs_iff_rat`, `winning_probability_lub`,
   `winning_probability_lub_four_le`, and `realizableWinProbs_nonempty`.

## Source correspondence

- `\label{Komisarski}` (`bndice-winnings.tex:152-154`):
  `Papers.arxiv_2505_21950.bogdanov_komisarski_bound`,
  `Papers.arxiv_2505_21950.bogdanov_komisarski_bound_nontransitive`.
- `\label{mainThm}` (`bndice-winnings.tex:131-138`, proof `bndice-winnings.tex:378-428`):
  `Papers.arxiv_2505_21950.main_theorem_nat`,
  `Papers.arxiv_2505_21950.main_theorem`.
- `\label{KKLLSThm}` (`bndice-winnings.tex:142-144`):
  `Papers.arxiv_2505_21950.kklls_triple_theorem`.
- `\label{KKLLSProb}` (`bndice-winnings.tex:61, 139, 146-148`):
  `Papers.arxiv_2505_21950.realizableWinProbs`,
  `Papers.arxiv_2505_21950.mem_realizableWinProbs_iff_rat`,
  `Papers.arxiv_2505_21950.winning_probability_lub`,
  `Papers.arxiv_2505_21950.winning_probability_lub_four_le`,
  `Papers.arxiv_2505_21950.realizableWinProbs_nonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21950

open PaperLib.ProbabilityTheory

/-! ### Bogdanov–Komisarski Upper Bound and Rationality -/

section UpperBoundAndRationality

/-- The Bogdanov–Komisarski upper bound: for `3 ≤ n`, every balanced `n`-tuple of uniform dice
over a linearly ordered type satisfies `diceWinProb D ≤ rooneyPi n`. -/
theorem bogdanov_komisarski_bound {α : Type*} [LinearOrder α] {n : ℕ} (hn : 3 ≤ n)
    {D : Fin n → UniformDie α} (hD : IsBalancedDice D) :
    diceWinProb D ≤ rooneyPi n := by
  rw [rooneyPi_eq_komisarskiBound]
  exact hD.diceWinProb_le_komisarskiBound hn

/-- For `3 ≤ n`, every balanced nontransitive `n`-tuple of uniform dice over a linearly ordered
type satisfies `diceWinProb D ≤ rooneyPi n`. -/
theorem bogdanov_komisarski_bound_nontransitive {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 3 ≤ n) {D : Fin n → UniformDie α} (hD : IsBalancedNontransitiveDice D) :
    diceWinProb D ≤ rooneyPi n :=
  bogdanov_komisarski_bound hn hD.1

/-- The common cyclic winning probability `diceWinProb D` of any finite tuple of uniform dice
over a linearly ordered type is a rational number. -/
theorem winning_prob_mem_rat {α : Type*} [LinearOrder α] {n : ℕ}
    (D : Fin n → UniformDie α) :
    ∃ q : ℚ, diceWinProb D = (q : ℝ) := by
  by_cases hn : 0 < n
  · let d₁ := D ⟨0, hn⟩
    let d₂ := D (diceCyclicNext ⟨0, hn⟩)
    let num : ℕ := ((d₁.faces ×ˢ d₂.faces).filter fun p ↦ p.1 < p.2).card
    let den : ℕ := d₁.sides * d₂.sides
    refine ⟨(num : ℚ) / (den : ℚ), ?_⟩
    rw [diceWinProb_def, tupleWinProb_def]
    simp only [hn, ↓reduceDIte]
    rw [← UniformDie.winProb_def, UniformDie.winProb_eq_card_div]
    dsimp [num, den, d₁, d₂]
    push_cast
    rfl
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    exact ⟨0, by simp [diceWinProb_def]⟩

end UpperBoundAndRationality

/-! ### Main Realization Theorem -/

section MainRealization

private lemma exists_steinhausTrybula_of_central_params {n : ℕ} (hn : 3 ≤ n) {p : ℚ}
    (hp_low : (1 / 2 : ℝ) < (p : ℝ)) {m s : ℕ} {a : Fin n → ℕ}
    (hm : 0 < m)
    (hs_real : (s : ℝ) = (p : ℝ) * (m : ℝ) ^ 2)
    (ha_le : ∀ i : Fin n, i ≠ lastLetter (by omega) → a i ≤ m)
    (ha_prev : a (diceCyclicPrev (lastLetter (by omega))) * m = s)
    (ha_zero : (m - a ⟨0, by omega⟩) * m = s)
    (hs_ineq : ∀ (i : Fin n) (hi : i.1 + 2 < n),
      let j : Fin n := ⟨i.1 + 1, by omega⟩
      a i * (m - a j) ≤ s ∧ s ≤ a i * m + (m - a i) * (m - a j)) :
    ∃ D : Fin n → UniformDie ℕ,
      IsSteinhausTrybulaDice D ∧
      (∀ i : Fin n, (D i).IsPosSupported) ∧
      (∀ i : Fin n, (D i).sides = m) ∧
      IsBalancedNontransitiveDice D ∧
      diceWinProb D = (p : ℝ) := by
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨σ, hmulti, hcentral, hwin⟩ :=
    exists_centralWord_wordWinCount hn (fun _ ↦ m) a (fun _ ↦ s) (fun _ ↦ hm) ha_le hs_ineq
  rw [isMultiWord_iff] at hmulti
  have hcount_all : ∀ i : Fin n, wordWinCount σ i (diceCyclicNext i) = s := by
    intro i
    by_cases hi : i.1 + 2 < n
    · have hnext : diceCyclicNext i = ⟨i.1 + 1, by omega⟩ := by
        ext
        exact val_diceCyclicNext_of_lt (by omega)
      rw [hnext]
      exact hwin i hi
    · by_cases hlast : i = lastLetter hn0
      · rw [hlast, diceCyclicNext_lastLetter, hcentral.wordWinCount_last_zero hn2,
          hmulti (lastLetter hn0), hmulti ⟨0, hn0⟩, mul_comm]
        exact ha_zero
      · have hi_eq : i = diceCyclicPrev (lastLetter hn0) := by
          ext
          have hne : i.1 ≠ n - 1 := fun h ↦ hlast (Fin.ext (by simpa [val_lastLetter] using h))
          rw [val_diceCyclicPrev_of_pos (by rw [val_lastLetter]; omega), val_lastLetter]
          omega
        rw [hi_eq, diceCyclicNext_diceCyclicPrev, hcentral.wordWinCount_prev_last hn2,
          hmulti (lastLetter hn0)]
        exact ha_prev
  have hprob_all : ∀ i : Fin n, wordWinProb σ i (diceCyclicNext i) = (p : ℝ) := by
    intro i
    rw [wordWinProb_def, hcount_all i, hmulti i, hmulti (diceCyclicNext i)]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    rw [hs_real]
    field_simp
  have hbn_word : IsBalancedNontransitiveWord σ := by
    rw [isBalancedNontransitiveWord_iff, isBalancedWord_iff, isNontransitiveWord_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [hprob_all i, hprob_all j]
    · rw [hprob_all i]
      exact hp_low
  have hpos : ∀ α : Fin n, 0 < σ.count α := fun α ↦ by rw [hmulti α]; exact hm
  refine ⟨wordToDice σ hpos, wordToDice_isSteinhausTrybulaDice σ hpos,
    wordToDice_isPosSupported σ hpos, fun i ↦ by rw [sides_wordToDice, hmulti i],
    (isBalancedNontransitiveDice_wordToDice_iff σ hpos).mpr hbn_word, ?_⟩
  rw [diceWinProb_wordToDice hn0 σ hpos, hprob_all ⟨0, hn0⟩]

private lemma main_theorem_nat_four {p : ℚ}
    (hp_low : (1 / 2 : ℝ) < (p : ℝ)) (hp_high : (p : ℝ) ≤ 2 / 3) :
    ∃ (m : ℕ) (D : Fin 4 → UniformDie ℕ),
      0 < m ∧
      IsSteinhausTrybulaDice D ∧
      (∀ i : Fin 4, (D i).IsPosSupported) ∧
      (∀ i : Fin 4, (D i).sides = m) ∧
      IsBalancedNontransitiveDice D ∧
      diceWinProb D = (p : ℝ) := by
  obtain ⟨m, a₁, a₂, a₃, s, hm, ha₁, ha₂, ha₃, hs, ha₃m, hma₁m, h12, h23⟩ :=
    exists_central_params_four hp_low hp_high
  let a : Fin 4 → ℕ := ![a₁, a₂, a₃, 0]
  have ha_le : ∀ i : Fin 4, i ≠ lastLetter (by omega) → a i ≤ m := by
    intro i hi
    fin_cases i
    · exact ha₁
    · exact ha₂
    · exact ha₃
    · exact absurd (Fin.ext (by simp [val_lastLetter])) hi
  have ha_prev : a (diceCyclicPrev (lastLetter (by omega))) * m = s := by
    have hprev : diceCyclicPrev (lastLetter (by omega : 0 < 4)) = 2 := by
      ext
      rw [val_diceCyclicPrev_of_pos (by rw [val_lastLetter]; omega), val_lastLetter]
      rfl
    rw [hprev]
    exact ha₃m
  have ha_zero : (m - a ⟨0, by omega⟩) * m = s := hma₁m
  have hs_ineq : ∀ (i : Fin 4) (hi : i.1 + 2 < 4),
      let j : Fin 4 := ⟨i.1 + 1, by omega⟩
      a i * (m - a j) ≤ s ∧ s ≤ a i * m + (m - a i) * (m - a j) := by
    intro i hi
    fin_cases i
    · exact h12
    · exact h23
    · exfalso; simp at hi
    · exfalso; simp at hi
  obtain ⟨D, hD⟩ := exists_steinhausTrybula_of_central_params (by omega) hp_low hm hs
    ha_le ha_prev ha_zero hs_ineq
  exact ⟨m, D, hm, hD⟩

/-- For any `3 ≤ n` and rational `p` with `1 / 2 < p ≤ rooneyPi n`, there exist a positive
integer `m` and a Steinhaus–Trybula balanced nontransitive `n`-tuple of `m`-sided positive
uniform dice over `ℕ` attaining `diceWinProb D = p`. -/
theorem main_theorem_nat {n : ℕ} (hn : 3 ≤ n) {p : ℚ}
    (hp_low : (1 / 2 : ℝ) < (p : ℝ)) (hp_high : (p : ℝ) ≤ rooneyPi n) :
    ∃ (m : ℕ) (D : Fin n → UniformDie ℕ),
      0 < m ∧
      IsSteinhausTrybulaDice D ∧
      (∀ i : Fin n, (D i).IsPosSupported) ∧
      (∀ i : Fin n, (D i).sides = m) ∧
      IsBalancedNontransitiveDice D ∧
      diceWinProb D = (p : ℝ) := by
  rcases eq_or_lt_of_le hp_high with hp_eq | hp_lt
  · have hn4 : n = 4 := (komisarskiBound_mem_range_ratCast_iff hn).mp
      ⟨p, by rw [← rooneyPi_eq_komisarskiBound, hp_eq]⟩
    subst hn4
    exact main_theorem_nat_four hp_low (by rw [← rooneyPi_four]; exact hp_eq.le)
  · by_cases hn3 : n = 3
    · subst hn3
      obtain ⟨m, a₁, a₂, s, hm, ha₁, ha₂, _, hs, ha₂m, hma₁m, h12⟩ :=
        exists_central_params_three hp_low hp_lt.le
      let a : Fin 3 → ℕ := ![a₁, a₂, 0]
      have ha_le : ∀ i : Fin 3, i ≠ lastLetter (by omega) → a i ≤ m := by
        intro i hi
        fin_cases i
        · exact ha₁
        · exact ha₂
        · exact absurd (Fin.ext (by simp [val_lastLetter])) hi
      have ha_prev : a (diceCyclicPrev (lastLetter (by omega))) * m = s := by
        have hprev : diceCyclicPrev (lastLetter (by omega : 0 < 3)) = 1 := by
          ext
          rw [val_diceCyclicPrev_of_pos (by rw [val_lastLetter]; omega), val_lastLetter]
          rfl
        rw [hprev]
        exact ha₂m
      have ha_zero : (m - a ⟨0, by omega⟩) * m = s := hma₁m
      have hs_ineq : ∀ (i : Fin 3) (hi : i.1 + 2 < 3),
          let j : Fin 3 := ⟨i.1 + 1, by omega⟩
          a i * (m - a j) ≤ s ∧ s ≤ a i * m + (m - a i) * (m - a j) := by
        intro i hi
        fin_cases i
        · exact h12
        · exfalso; simp at hi
        · exfalso; simp at hi
      obtain ⟨D, hD⟩ := exists_steinhausTrybula_of_central_params (by omega) hp_low hm hs
        ha_le ha_prev ha_zero hs_ineq
      exact ⟨m, D, hm, hD⟩
    · by_cases hn4 : n = 4
      · subst hn4
        exact main_theorem_nat_four hp_low (by rw [← rooneyPi_four]; exact hp_lt.le)
      · have hn5 : 5 ≤ n := by omega
        obtain ⟨m, s, a, hm, hs, ha_le, ha_last, ha_one, h_ineqs⟩ :=
          exists_central_params_of_five_le hn5 hp_low hp_lt
        let a' : Fin n → ℕ := fun i ↦ a (i.1 + 1)
        have ha'_le : ∀ i : Fin n, i ≠ lastLetter (by omega) → a' i ≤ m := by
          intro i hi
          have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext (by simpa [val_lastLetter] using h))
          exact ha_le (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have ha'_prev : a' (diceCyclicPrev (lastLetter (by omega))) * m = s := by
          have hidx : (diceCyclicPrev (lastLetter (by omega : 0 < n))).1 + 1 = n - 1 := by
            rw [val_diceCyclicPrev_of_pos (by rw [val_lastLetter]; omega), val_lastLetter]
            omega
          change a ((diceCyclicPrev (lastLetter (by omega : 0 < n))).1 + 1) * m = s
          rw [hidx]
          exact ha_last
        have ha'_zero : (m - a' ⟨0, by omega⟩) * m = s := ha_one
        have hs_ineq : ∀ (i : Fin n) (hi : i.1 + 2 < n),
            let j : Fin n := ⟨i.1 + 1, by omega⟩
            a' i * (m - a' j) ≤ s ∧ s ≤ a' i * m + (m - a' i) * (m - a' j) := by
          intro i hi
          exact h_ineqs (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        obtain ⟨D, hD⟩ := exists_steinhausTrybula_of_central_params hn hp_low hm hs
          ha'_le ha'_prev ha'_zero hs_ineq
        exact ⟨m, D, hm, hD⟩

/-- For any `3 ≤ n` and rational `p` with `1 / 2 < p ≤ rooneyPi n`, there exist a positive
integer `m` and a balanced nontransitive `n`-tuple of `m`-sided uniform dice over `ℕ+`
attaining `diceWinProb D = p`. -/
theorem main_theorem {n : ℕ} (hn : 3 ≤ n) {p : ℚ}
    (hp_low : (1 / 2 : ℝ) < (p : ℝ)) (hp_high : (p : ℝ) ≤ rooneyPi n) :
    ∃ (m : ℕ) (D : Fin n → UniformDie ℕ+),
      0 < m ∧
      (∀ i : Fin n, (D i).sides = m) ∧
      IsBalancedNontransitiveDice D ∧
      diceWinProb D = (p : ℝ) := by
  obtain ⟨m, Dnat, hm, _, hpos, hsides, hbn, hwin⟩ := main_theorem_nat hn hp_low hp_high
  let D : Fin n → UniformDie ℕ+ :=
    fun i ↦ UniformDie.pnatEquivPosSupported.symm ⟨Dnat i, hpos i⟩
  have hlift (i : Fin n) : (UniformDie.pnatEquivPosSupported (D i)).1 = Dnat i :=
    congrArg Subtype.val
      (UniformDie.pnatEquivPosSupported.apply_symm_apply ⟨Dnat i, hpos i⟩)
  have hwin_eq (i j : Fin n) : (D i).winProb (D j) = (Dnat i).winProb (Dnat j) := by
    rw [← UniformDie.winProb_pnatEquivPosSupported, hlift i, hlift j]
  have hbn_D : IsBalancedNontransitiveDice D := by
    have hbn' := isBalancedNontransitiveDice_iff.mp hbn
    rw [isBalancedNontransitiveDice_iff, isBalancedDice_iff, isNontransitiveDice_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [hwin_eq, hwin_eq]
      exact (isBalancedDice_iff.mp hbn'.1) i j
    · rw [hwin_eq]
      exact (isNontransitiveDice_iff.mp hbn'.2) i
  refine ⟨m, D, hm, fun i ↦ ?_, hbn_D, ?_⟩
  · have hfaces : (Dnat i).faces = (D i).faces.map ⟨PNat.val, PNat.coe_injective⟩ := by
      rw [← hlift i, UniformDie.faces_pnatEquivPosSupported_apply]
    rw [← hsides i, UniformDie.sides_def, UniformDie.sides_def, hfaces, Finset.card_map]
  · have hn0 : 0 < n := by omega
    rw [hbn_D.1.diceWinProb_eq ⟨0, hn0⟩, hwin_eq, ← hbn.1.diceWinProb_eq ⟨0, hn0⟩]
    exact hwin

/-- For each rational `p` with `1 / 2 < p ≤ (-1 + Real.sqrt 5) / 2`, there exist a positive
integer `m` and a balanced nontransitive triple of `m`-sided uniform dice over `ℕ+` attaining
`diceWinProb D = p`. -/
theorem kklls_triple_theorem {p : ℚ}
    (hp_low : (1 / 2 : ℝ) < (p : ℝ)) (hp_high : (p : ℝ) ≤ (-1 + Real.sqrt 5) / 2) :
    ∃ (m : ℕ) (D : Fin 3 → UniformDie ℕ+),
      0 < m ∧
      (∀ i : Fin 3, (D i).sides = m) ∧
      IsBalancedNontransitiveDice D ∧
      diceWinProb D = (p : ℝ) :=
  main_theorem (by omega : 3 ≤ 3) hp_low (by simpa [rooneyPi_three] using hp_high)

end MainRealization

/-! ### Complete Characterization and Least Upper Bound -/

section LeastUpperBound

/-- The set of winning probabilities `diceWinProb D` realized by balanced nontransitive
`n`-tuples of positive-integer uniform dice `D : Fin n → UniformDie ℕ+`. -/
def realizableWinProbs (n : ℕ) : Set ℝ :=
  {w : ℝ | ∃ D : Fin n → UniformDie ℕ+, IsBalancedNontransitiveDice D ∧ diceWinProb D = w}

/-- Unfolding formula for `realizableWinProbs`. -/
theorem realizableWinProbs_def (n : ℕ) :
    realizableWinProbs n =
      {w : ℝ | ∃ D : Fin n → UniformDie ℕ+,
        IsBalancedNontransitiveDice D ∧ diceWinProb D = w} := by
  rfl

/-- Membership characterization for `realizableWinProbs`. -/
@[simp]
theorem mem_realizableWinProbs_iff {n : ℕ} {w : ℝ} :
    w ∈ realizableWinProbs n ↔
      ∃ D : Fin n → UniformDie ℕ+, IsBalancedNontransitiveDice D ∧ diceWinProb D = w := by
  rfl

/-- Complete characterization of `realizableWinProbs n` for `3 ≤ n`: a real number `w` is
realized as `diceWinProb D` by a balanced nontransitive `n`-tuple of positive-integer uniform
dice if and only if `w` is rational and satisfies `1 / 2 < w ≤ rooneyPi n`. -/
theorem mem_realizableWinProbs_iff_rat {n : ℕ} (hn : 3 ≤ n) {w : ℝ} :
    w ∈ realizableWinProbs n ↔
      (∃ p : ℚ, (p : ℝ) = w) ∧ (1 / 2 : ℝ) < w ∧ w ≤ rooneyPi n := by
  rw [mem_realizableWinProbs_iff]
  constructor
  · rintro ⟨D, hD, rfl⟩
    have hn0 : 0 < n := by omega
    obtain ⟨p, hp⟩ := winning_prob_mem_rat D
    refine ⟨⟨p, hp.symm⟩, ?_, bogdanov_komisarski_bound_nontransitive hn hD⟩
    rw [hD.1.diceWinProb_eq ⟨0, hn0⟩]
    exact (isNontransitiveDice_iff.mp hD.2) ⟨0, hn0⟩
  · rintro ⟨⟨p, rfl⟩, hp_low, hp_high⟩
    obtain ⟨_, D, _, _, hD, hwin⟩ := main_theorem hn hp_low hp_high
    exact ⟨D, hD, hwin⟩

/-- For every `3 ≤ n`, the least upper bound of `realizableWinProbs n` is `rooneyPi n`. -/
theorem winning_probability_lub {n : ℕ} (hn : 3 ≤ n) :
    IsLUB (realizableWinProbs n) (rooneyPi n) := by
  refine ⟨fun w hw ↦ ((mem_realizableWinProbs_iff_rat hn).mp hw).2.2, fun b hb ↦ ?_⟩
  by_contra! hlt
  have hpi : (1 / 2 : ℝ) < rooneyPi n := by
    rw [rooneyPi_eq_komisarskiBound]
    exact half_lt_komisarskiBound hn
  have hmax : max (1 / 2 : ℝ) b < rooneyPi n := max_lt hpi hlt
  obtain ⟨p, hp_low, hp_high⟩ := exists_rat_btwn hmax
  have hp_mem : (p : ℝ) ∈ realizableWinProbs n :=
    (mem_realizableWinProbs_iff_rat hn).mpr
      ⟨⟨p, rfl⟩, (le_max_left (1 / 2 : ℝ) b).trans_lt hp_low, hp_high.le⟩
  have hp_le_b : (p : ℝ) ≤ b := hb hp_mem
  have hb_lt_p : b < (p : ℝ) := (le_max_right (1 / 2 : ℝ) b).trans_lt hp_low
  linarith

/-- For every `4 ≤ n`, the least upper bound of `realizableWinProbs n` is `rooneyPi n`. -/
theorem winning_probability_lub_four_le {n : ℕ} (hn : 4 ≤ n) :
    IsLUB (realizableWinProbs n) (rooneyPi n) :=
  winning_probability_lub (by omega)

/-- For every `3 ≤ n`, the set `realizableWinProbs n` is nonempty. -/
theorem realizableWinProbs_nonempty {n : ℕ} (hn : 3 ≤ n) :
    (realizableWinProbs n).Nonempty := by
  have hpi : (1 / 2 : ℝ) < rooneyPi n := by
    rw [rooneyPi_eq_komisarskiBound]
    exact half_lt_komisarskiBound hn
  obtain ⟨p, hp_low, hp_high⟩ := exists_rat_btwn hpi
  exact ⟨(p : ℝ), (mem_realizableWinProbs_iff_rat hn).mpr ⟨⟨p, rfl⟩, hp_low, hp_high.le⟩⟩

end LeastUpperBound

end Papers.arxiv_2505_21950
