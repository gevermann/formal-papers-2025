module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duaa Abdullah and Jasem Hamoud,
   "The Density of Zero and One in Fibonacci Word for Subwords and Their Palindromes",
   arXiv:2507.19351 (v1, Main.tex), https://arxiv.org/abs/2507.19351v1.
   Original paper copyright (c) 2025 Duaa Abdullah and Jasem Hamoud, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Words.SubwordComplexity
public import Papers.arxiv_2507_19351.FibonacciWord

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Character Density, Palindrome Reversal Invariance, and Asymptotic Factor Convergence

Formalizes Sections 2.2–2.4, 3.1–3.2, 3.4, and 4 of Abdullah and Hamoud (*"The Density of Zero
and One in Fibonacci Word for Subwords and Their Palindromes"*, `arXiv:2507.19351v1`, `Main.tex`
lines 106–124, 145–179, 195, 223–253):

1. **Subword extraction & reversal (`List.subwordSet`, `List.reverse`)**:
   the paper's `f_5` length-`3` subword extraction example (line 109) and reversal / palindrome
   examples `(10110)^P = 01101` and `101` (line 114).
2. **Character density**: `Papers.arxiv_2507_19351.charDensity`
   (`ℝ`-valued) and `Papers.arxiv_2507_19351.charDensityRat` (`ℚ`-valued), equivalence with
   `InfiniteWord.wordFrequency [c] w`, nonnegativity, unit upper bound, partition identity
   `charDensity false w + charDensity true w = 1` for `w ≠ []`, **exact reversal invariance**
   `charDensity c w.reverse = charDensity c w` (Sections 2.5, 3.1, and 4), and extreme `0`/`1`
   length-`1` subword densities `1` and `0` (`subword_len_one_density_extremes`).
3. **Balanced Sturmian factors and uniform density convergence (Sections 3.2, 3.4 & 4)**:
   proves exact Sturmian balance (`fibonacciWord_balanced`, `concatFibInf_balanced`), the sharp
   discrepancy bound `|charDensity c u - lim| < 1 / (L : ℝ)` for every length-`L` (`1 ≤ L`)
   factor `u` of `Papers.arxiv_2507_19351.concatFibInf` (`0`-density `1 / φ^2`, `1`-density
   `1 / φ`) and `List.fibonacciWord` (`1`-density `1 / φ^2`, `0`-density `1 / φ`), uniform
   convergence as `L → ∞`, and rational approximations `1 / φ^2 ≈ 0.381966`, `1 / φ ≈ 0.618034`.
4. **Infinite subword and palindromic factor complexity (Section 3.4)**:
   `Papers.arxiv_2507_19351.oneSidedComplexity_concatFibInf` (`L + 1`),
   `Papers.arxiv_2507_19351.oneSidedPalindromeComplexity_concatFibInf`, and
   `InfiniteWord.oneSidedPalindromeComplexity_fibonacciWord`, proving `2` palindromic factors for
   odd `L ≥ 1` and `1` for even `L ≥ 1`.

## Main declarations

- `Papers.arxiv_2507_19351.charDensity`, `Papers.arxiv_2507_19351.charDensityRat`,
  `Papers.arxiv_2507_19351.charDensity_eq_ratCast`,
  `Papers.arxiv_2507_19351.charDensity_eq_wordFrequency`:
  character density `\mathscr{D}(c, w) = C_w / |w|` in `ℝ` and `ℚ`, and single-letter word
  frequency identity.
- `Papers.arxiv_2507_19351.charDensity_nonneg`, `Papers.arxiv_2507_19351.charDensity_le_one`,
  `Papers.arxiv_2507_19351.charDensity_false_add_true`,
  `Papers.arxiv_2507_19351.charDensity_reverse`,
  `Papers.arxiv_2507_19351.charDensityRat_reverse`,
  `Papers.arxiv_2507_19351.charDensity_map_not`:
  density bounds, sum-to-one on nonempty words, reversal invariance, and complement duality.
- `Papers.arxiv_2507_19351.subword_example_f5_len3`,
  `Papers.arxiv_2507_19351.palindrome_reversal_examples`,
  `Papers.arxiv_2507_19351.subword_len_one_density_extremes`:
  concrete length-`3` subword extraction on `f_5`, reversal/palindrome witnesses, and length-`1`
  density extremes.
- `Papers.arxiv_2507_19351.fibonacciWord_balanced`,
  `Papers.arxiv_2507_19351.concatFibInf_balanced`:
  exact `±1` letter-count balance across equal-length factors of `List.fibonacciWord` and
  `Papers.arxiv_2507_19351.concatFibInf`.
- `Papers.arxiv_2507_19351.abs_charDensity_factor_characteristicSturmian_lt`,
  `Papers.arxiv_2507_19351.abs_charDensity_factor_concatFibInf_lt`,
  `Papers.arxiv_2507_19351.abs_charDensity_factor_fibonacciWord_lt`,
  `Papers.arxiv_2507_19351.tendsto_charDensity_factor_concatFibInf`,
  `Papers.arxiv_2507_19351.goldenRatio_density_approx`:
  sharp `1 / L` bounds, asymptotic convergence, and decimal bounds for `1 / φ^2` and `1 / φ`.
- `Papers.arxiv_2507_19351.oneSidedComplexity_concatFibInf`,
  `Papers.arxiv_2507_19351.oneSidedPalindromeComplexity_concatFibInf` (alongside
  `InfiniteWord.oneSidedPalindromeComplexity_fibonacciWord`):
  subword complexity `L + 1` and palindromic complexity `if Odd L then 2 else 1` for `L ≥ 1`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2507.19351v1`):
- Section 2.2 (line 109) — `Papers.arxiv_2507_19351.subword_example_f5_len3`.
- Section 2.3 (line 114) — `Papers.arxiv_2507_19351.palindrome_reversal_examples`.
- Section 2.4 `\eqref{eq1densityduaa}` (lines 119–122) — `Papers.arxiv_2507_19351.charDensity`,
  `Papers.arxiv_2507_19351.charDensityRat`,
  `Papers.arxiv_2507_19351.charDensity_eq_wordFrequency`,
  `Papers.arxiv_2507_19351.charDensity_nonneg`,
  `Papers.arxiv_2507_19351.charDensity_le_one`,
  `Papers.arxiv_2507_19351.charDensity_false_add_true`.
- Sections 2.5, 3.1, 4 (lines 135, 145–158, 251) —
  `Papers.arxiv_2507_19351.charDensity_reverse`,
  `Papers.arxiv_2507_19351.charDensityRat_reverse`.
- Sections 3.2, 4 (lines 179, 253) —
  `Papers.arxiv_2507_19351.abs_charDensity_factor_concatFibInf_lt`,
  `Papers.arxiv_2507_19351.abs_charDensity_factor_fibonacciWord_lt`,
  `Papers.arxiv_2507_19351.tendsto_charDensity_factor_concatFibInf`,
  `Papers.arxiv_2507_19351.goldenRatio_density_approx`,
  `Papers.arxiv_2507_19351.subword_len_one_density_extremes`,
  `Papers.arxiv_2507_19351.fibonacciWord_balanced`,
  `Papers.arxiv_2507_19351.concatFibInf_balanced`.
- Section 3.4 (lines 195, 223) —
  `Papers.arxiv_2507_19351.oneSidedComplexity_concatFibInf`,
  `Papers.arxiv_2507_19351.oneSidedPalindromeComplexity_concatFibInf`,
  `InfiniteWord.oneSidedPalindromeComplexity_fibonacciWord`.

## Formalization Notes

None in this module (Section 3.4's misstatement of Droubay–Pirillo and palindromic prefix lengths
is addressed in `Papers.arxiv_2507_19351.ErrataCounterexamples`).
-/

public section

namespace Papers.arxiv_2507_19351

open List InfiniteWord

section CharacterDensity

/-- Real-valued character density `\mathscr{D}(c, w) = (w.count c : ℝ) / (w.length : ℝ)` of
character `c` in a binary word `w : List Bool` (totalized to `0` on `w = []`). -/
noncomputable def charDensity (c : Bool) (w : List Bool) : ℝ :=
  (w.count c : ℝ) / (w.length : ℝ)

/-- Definitional unfolding of `charDensity`. -/
lemma charDensity_def (c : Bool) (w : List Bool) :
    charDensity c w = (w.count c : ℝ) / (w.length : ℝ) := by rfl

/-- Rational-valued character density `\mathscr{D}(c, w) = (w.count c : ℚ) / (w.length : ℚ)` for
exact finite arithmetic. -/
def charDensityRat (c : Bool) (w : List Bool) : ℚ :=
  (w.count c : ℚ) / (w.length : ℚ)

/-- Definitional unfolding of `charDensityRat`. -/
lemma charDensityRat_def (c : Bool) (w : List Bool) :
    charDensityRat c w = (w.count c : ℚ) / (w.length : ℚ) := by rfl

private lemma wordOccurrenceCount_singleton (c : Bool) (w : List Bool) :
    wordOccurrenceCount [c] w = w.count c := by
  rw [wordOccurrenceCount_def]
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [Finset.card_filter, Finset.sum_range_succ']
    have hrest :
        (∑ i ∈ Finset.range w.length,
          if i + 1 + 1 ≤ w.length + 1 ∧ ((b :: w).drop (i + 1)).take 1 = [c]
            then 1 else 0) = w.count c := by
      rw [← ih, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have hhead :
        (if 0 + 1 ≤ w.length + 1 ∧ ((b :: w).drop 0).take 1 = [c] then 1 else 0) =
          if b = c then 1 else 0 := by
      simp
    rw [hrest, hhead, List.count_cons]
    cases b <;> cases c <;> simp

/-- Character density `charDensity c w` agrees with the single-letter word frequency
`InfiniteWord.wordFrequency [c] w`. -/
theorem charDensity_eq_wordFrequency (c : Bool) (w : List Bool) :
    charDensity c w = wordFrequency [c] w := by
  rw [charDensity_def, wordFrequency_def, wordOccurrenceCount_singleton]

/-- Compatibility between `charDensity` and `charDensityRat`. -/
@[grind =]
lemma charDensity_eq_ratCast (c : Bool) (w : List Bool) :
    charDensity c w = (charDensityRat c w : ℝ) := by
  rw [charDensity_def, charDensityRat_def]
  push_cast
  rfl

/-- Character density on the empty word is `0`. -/
@[simp, grind =]
lemma charDensity_nil (c : Bool) : charDensity c [] = 0 := by
  rw [charDensity_def]
  simp

/-- Rational character density on the empty word is `0`. -/
@[simp, grind =]
lemma charDensityRat_nil (c : Bool) : charDensityRat c [] = 0 := by
  rw [charDensityRat_def]
  simp

/-- Character density is always nonnegative. -/
lemma charDensity_nonneg (c : Bool) (w : List Bool) : 0 ≤ charDensity c w := by
  rw [charDensity_def]
  positivity

/-- Character density is at most `1`. -/
lemma charDensity_le_one (c : Bool) (w : List Bool) : charDensity c w ≤ 1 := by
  rw [charDensity_def]
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr List.count_le_length)

private lemma count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

/-- On any nonempty binary word, the densities of `0` (`false`) and `1` (`true`) sum to `1`. -/
theorem charDensity_false_add_true {w : List Bool} (hw : w ≠ []) :
    charDensity false w + charDensity true w = 1 := by
  have hlen_pos : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hw)
  rw [charDensity_def, charDensity_def, ← add_div]
  have hsum : (w.count false : ℝ) + (w.count true : ℝ) = (w.length : ℝ) := by
    exact_mod_cast count_false_add_count_true w
  rw [hsum, div_self hlen_pos.ne']

/-- Reversal invariance of character density: `\mathscr{D}(c, w.reverse) = \mathscr{D}(c, w)`
for every `c : Bool` and `w : List Bool`. -/
@[simp, grind =]
theorem charDensity_reverse (c : Bool) (w : List Bool) :
    charDensity c w.reverse = charDensity c w := by
  rw [charDensity_def, charDensity_def, List.count_reverse, List.length_reverse]

/-- Reversal invariance of rational character density:
`\mathscr{D}(c, w.reverse) = \mathscr{D}(c, w)`. -/
@[simp, grind =]
theorem charDensityRat_reverse (c : Bool) (w : List Bool) :
    charDensityRat c w.reverse = charDensityRat c w := by
  rw [charDensityRat_def, charDensityRat_def, List.count_reverse, List.length_reverse]

private lemma count_map_not_eq (c : Bool) (w : List Bool) :
    (w.map Bool.not).count c = w.count (!c) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases c <;> cases b <;> simp [ih]

/-- Replacing each letter by its complement swaps the densities of `false` and `true`. -/
lemma charDensity_map_not (c : Bool) (w : List Bool) :
    charDensity c (w.map Bool.not) = charDensity (!c) w := by
  rw [charDensity_def, charDensity_def, List.length_map, count_map_not_eq]

/-- Explicit length-`3` contiguous windows of `f_5 = 10110101` (`concatFibWord 5`) and its
`4`-element unique subword set `{101, 011, 110, 010}`. -/
theorem subword_example_f5_len3 :
    (List.range ((concatFibWord 5).length + 1 - 3)).map
        (fun i ↦ ((concatFibWord 5).drop i).take 3) =
      [[true, false, true], [false, true, true], [true, true, false],
       [true, false, true], [false, true, false], [true, false, true]] ∧
    (concatFibWord 5).subwordSet 3 =
      {[true, false, true], [false, true, true], [true, true, false], [false, true, false]} ∧
    (concatFibWord 5).subwordComplexity 3 = 4 := by
  decide

/-- Concrete reversal and palindrome witnesses: reversal of `10110` is `01101`, and `101` is a
palindrome. -/
theorem palindrome_reversal_examples :
    ([true, false, true, true, false] : List Bool).reverse = [false, true, true, false, true] ∧
    ([true, false, true] : List Bool).Palindrome ∧
    ([true, false, true] : List Bool).reverse = [true, false, true] := by
  decide

end CharacterDensity

section SturmianFactorDensityConvergence

private lemma count_true_infSlice (w : ℕ → Bool) (i n : ℕ) :
    (List.infSlice w i n).count true = prefixCount (fun k ↦ w (i + k)) n := by
  rw [List.infSlice_eq_ofFn, prefixCount_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.ofFn_succ', List.concat_eq_append, List.count_append,
      List.count_cons, List.count_nil, Fin.val_last]
    have hcast :
        (List.ofFn (fun j : Fin n ↦ w (i + (j.castSucc : ℕ)))).count true =
          ∑ x ∈ Finset.range n, if w (i + x) then 1 else 0 := ih
    rw [hcast]
    cases w (i + n) <;> simp

private lemma count_true_infSlice_characteristicSturmian {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (i L : ℕ) :
    ((List.infSlice (characteristicSturmian α) i L).count true : ℤ) =
      ⌊((i + 1 + L : ℕ) : ℝ) * α⌋ - ⌊((i + 1 : ℕ) : ℝ) * α⌋ := by
  have hof : List.infSlice (characteristicSturmian α) i L =
      List.ofFn (fun j : Fin L ↦ lowerSturmian α (i + 1 + j.1)) := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [List.length_infSlice] at hj
    rw [List.getElem_infSlice, List.getElem_ofFn, characteristicSturmian_def]
    dsimp only; congr 1; omega
  have hadd : prefixCount (lowerSturmian α) (i + 1 + L) =
      prefixCount (lowerSturmian α) (i + 1) +
        (List.infSlice (characteristicSturmian α) i L).count true := by
    rw [prefixCount_eq_sum, prefixCount_eq_sum, Finset.sum_range_add, ← prefixCount_eq_sum]
    congr 1
    rw [hof]
    clear hof
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, List.ofFn_succ', List.concat_eq_append, List.count_append,
        List.count_cons, List.count_nil, Fin.val_last]
      have hcast :
          (List.ofFn (fun j : Fin L ↦ lowerSturmian α (i + 1 + (j.castSucc : ℕ)))).count true =
            ∑ x ∈ Finset.range L, if lowerSturmian α (i + 1 + x) then 1 else 0 := ih.symm
      rw [hcast]
      cases lowerSturmian α (i + 1 + L) <;> simp [Nat.add_assoc]
  have h1 := prefixCount_lowerSturmian hα.1.le hα.2 (i + 1 + L)
  have h2 := prefixCount_lowerSturmian hα.1.le hα.2 (i + 1)
  omega

/-- Sharp uniform discrepancy bound for length-`L` (`L ≥ 1`) factors of any characteristic
Sturmian word of slope `α ∈ (0, 1)`:
`|charDensity true u - α| < 1 / L` and `|charDensity false u - (1 - α)| < 1 / L`. -/
theorem abs_charDensity_factor_characteristicSturmian_lt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {u : List Bool} (hu : IsFactorOfInf u (characteristicSturmian α)) (hL : 1 ≤ u.length) :
    |charDensity true u - α| < 1 / (u.length : ℝ) ∧
    |charDensity false u - (1 - α)| < 1 / (u.length : ℝ) := by
  rcases hu with ⟨i, hi⟩
  have hu_eq : List.infSlice (characteristicSturmian α) i u.length = u := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [List.length_infSlice] at hj
    have := congrArg (·[j]?) hi
    rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem hj] at this
    simpa [List.getElem_infSlice] using Option.some.inj this
  have hcnt : (u.count true : ℝ) =
      (⌊((i + 1 + u.length : ℕ) : ℝ) * α⌋ : ℝ) - (⌊((i + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by
    conv_lhs => rw [← hu_eq]
    exact_mod_cast count_true_infSlice_characteristicSturmian hα i u.length
  have hfl1_le : (⌊((i + 1 + u.length : ℕ) : ℝ) * α⌋ : ℝ) ≤ ((i + 1 + u.length : ℕ) : ℝ) * α :=
    Int.floor_le _
  have hfl1_lt : ((i + 1 + u.length : ℕ) : ℝ) * α - 1 <
      (⌊((i + 1 + u.length : ℕ) : ℝ) * α⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (((i + 1 + u.length : ℕ) : ℝ) * α)]
  have hfl2_le : (⌊((i + 1 : ℕ) : ℝ) * α⌋ : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * α := Int.floor_le _
  have hfl2_lt : ((i + 1 : ℕ) : ℝ) * α - 1 < (⌊((i + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (((i + 1 : ℕ) : ℝ) * α)]
  have hcast : ((i + 1 + u.length : ℕ) : ℝ) * α - ((i + 1 : ℕ) : ℝ) * α =
      (u.length : ℝ) * α := by
    push_cast; ring
  have habs_cnt : |(u.count true : ℝ) - (u.length : ℝ) * α| < 1 := by
    rw [hcnt, abs_lt]; constructor <;> linarith
  have hL_pos : (0 : ℝ) < (u.length : ℝ) := Nat.cast_pos.mpr hL
  have ht : |charDensity true u - α| < 1 / (u.length : ℝ) := by
    rw [charDensity_def, div_sub' hL_pos.ne', abs_div, abs_of_pos hL_pos]
    exact (div_lt_div_iff_of_pos_right hL_pos).mpr habs_cnt
  have hne : u ≠ [] := List.ne_nil_of_length_pos hL
  have hsum := charDensity_false_add_true hne
  have hf : |charDensity false u - (1 - α)| < 1 / (u.length : ℝ) := by
    have heq : charDensity false u - (1 - α) = -(charDensity true u - α) := by linarith
    rw [heq, abs_neg]
    exact ht
  exact ⟨ht, hf⟩

private lemma inv_goldenRatio_mem_Ioo : 1 / Real.goldenRatio ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [one_div, Real.inv_goldenRatio, Real.goldenConj]
  have h1 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

private lemma one_sub_inv_goldenRatio_mem_Ioo_paper :
    1 - 1 / Real.goldenRatio ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := inv_goldenRatio_mem_Ioo
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma irrational_inv_goldenRatio : Irrational (1 / Real.goldenRatio) := by
  have h := irrational_one_sub_inv_goldenRatio
  simpa [sub_eq_add_neg] using (h.ratCast_sub 1).neg

private lemma one_sub_inv_goldenRatio_eq_inv_sq_paper :
    1 - 1 / Real.goldenRatio = 1 / Real.goldenRatio ^ 2 :=
  one_sub_inv_goldenRatio_eq_inv_sq

private lemma concatFibInf_eq_comp_fibonacciWord :
    concatFibInf = Bool.not ∘ fibonacciWord :=
  funext fun k ↦ concatFibInf_apply k

private lemma characteristicSturmian_balanced {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {u v : List Bool} (hu : IsFactorOfInf u (characteristicSturmian α))
    (hv : IsFactorOfInf v (characteristicSturmian α)) (hlen : u.length = v.length) (c : Bool) :
    |(u.count c : ℤ) - (v.count c : ℤ)| ≤ 1 := by
  rw [isFactorOfInf_iff] at hu hv
  rcases hu with ⟨i, hi⟩
  rcases hv with ⟨j, hj⟩
  have htrue : |(u.count true : ℤ) - (v.count true : ℤ)| ≤ 1 := by
    rw [← hi, ← hj, hlen, count_true_infSlice, count_true_infSlice]
    simp only [characteristicSturmian_def]
    have hbal := lowerSturmian_balance hα.1.le hα.2 (i + 1) (j + 1) v.length
    simpa only [Nat.add_right_comm, Nat.add_comm 1] using hbal
  cases c
  · have hu_sum := count_false_add_count_true u
    have hv_sum := count_false_add_count_true v
    have hsub : (u.count false : ℤ) - (v.count false : ℤ) =
        -((u.count true : ℤ) - (v.count true : ℤ)) := by omega
    rw [hsub, abs_neg]
    exact htrue
  · exact htrue

/-- Balance property of the morphic Fibonacci word `List.fibonacciWord`: any two equal-length
factors differ in their counts of character `c` by at most `1`. -/
theorem fibonacciWord_balanced {u v : List Bool} (hu : IsFactorOfInf u fibonacciWord)
    (hv : IsFactorOfInf v fibonacciWord) (hlen : u.length = v.length) (c : Bool) :
    |(u.count c : ℤ) - (v.count c : ℤ)| ≤ 1 := by
  rw [← characteristicSturmian_one_sub_inv_goldenRatio_eq] at hu hv
  exact characteristicSturmian_balanced one_sub_inv_goldenRatio_mem_Ioo_paper hu hv hlen c

/-- Balance property of the concatenation Fibonacci word `concatFibInf`: any two equal-length
factors differ in their counts of character `c` by at most `1`. -/
theorem concatFibInf_balanced {u v : List Bool} (hu : IsFactorOfInf u concatFibInf)
    (hv : IsFactorOfInf v concatFibInf) (hlen : u.length = v.length) (c : Bool) :
    |(u.count c : ℤ) - (v.count c : ℤ)| ≤ 1 := by
  rw [concatFibInf_eq_comp_fibonacciWord, ← characteristicSturmian_inv_goldenRatio_eq] at hu hv
  exact characteristicSturmian_balanced inv_goldenRatio_mem_Ioo hu hv hlen c

/-- Quantitative convergence of character densities along factors of the concatenation Fibonacci
word `concatFibInf` (`f_0 = 0, f_1 = 1, f_n = f_{n-1} f_{n-2}`): for every factor `u` of length
`L ≥ 1`, `|\mathscr{D}(0, u) - 1/φ^2| < 1 / L` and `|\mathscr{D}(1, u) - 1/φ| < 1 / L`. -/
theorem abs_charDensity_factor_concatFibInf_lt {u : List Bool}
    (hu : IsFactorOfInf u concatFibInf) (hL : 1 ≤ u.length) :
    |charDensity false u - 1 / Real.goldenRatio ^ 2| < 1 / (u.length : ℝ) ∧
    |charDensity true u - 1 / Real.goldenRatio| < 1 / (u.length : ℝ) := by
  rw [concatFibInf_eq_comp_fibonacciWord, ← characteristicSturmian_inv_goldenRatio_eq] at hu
  have h := abs_charDensity_factor_characteristicSturmian_lt inv_goldenRatio_mem_Ioo hu hL
  rw [one_sub_inv_goldenRatio_eq_inv_sq_paper] at h
  exact ⟨h.2, h.1⟩

/-- Quantitative convergence of character densities along factors of the morphic Fibonacci word
`List.fibonacciWord` (`0 ↦ 01, 1 ↦ 0`): for every factor `u` of length `L ≥ 1`,
`|\mathscr{D}(1, u) - 1/φ^2| < 1 / L` and `|\mathscr{D}(0, u) - 1/φ| < 1 / L`. -/
theorem abs_charDensity_factor_fibonacciWord_lt {u : List Bool}
    (hu : IsFactorOfInf u fibonacciWord) (hL : 1 ≤ u.length) :
    |charDensity true u - 1 / Real.goldenRatio ^ 2| < 1 / (u.length : ℝ) ∧
    |charDensity false u - 1 / Real.goldenRatio| < 1 / (u.length : ℝ) := by
  rw [← characteristicSturmian_one_sub_inv_goldenRatio_eq] at hu
  have h := abs_charDensity_factor_characteristicSturmian_lt
    one_sub_inv_goldenRatio_mem_Ioo_paper hu hL
  rw [one_sub_inv_goldenRatio_eq_inv_sq_paper] at h
  have hsub : 1 - 1 / Real.goldenRatio ^ 2 = 1 / Real.goldenRatio := by
    rw [← one_sub_inv_goldenRatio_eq_inv_sq_paper]; ring
  rw [hsub] at h
  exact ⟨h.1, h.2⟩

/-- Asymptotic convergence of factor character densities along any sequence `u L` of length-`L`
factors of `concatFibInf`: `\mathscr{D}(0, u L) → 1 / φ^2` and `\mathscr{D}(1, u L) → 1 / φ`
as `L → ∞`. -/
theorem tendsto_charDensity_factor_concatFibInf (u : ℕ → List Bool)
    (hu : ∀ L ≥ 1, IsFactorOfInf (u L) concatFibInf ∧ (u L).length = L) :
    Filter.Tendsto (fun L ↦ charDensity false (u L))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 2)) ∧
    Filter.Tendsto (fun L ↦ charDensity true (u L))
      Filter.atTop (nhds (1 / Real.goldenRatio)) := by
  have h_lim : ∀ (target : ℝ) (f : ℕ → ℝ),
      (∀ L ≥ 1, |f L - target| ≤ 1 / (L : ℝ)) →
      Filter.Tendsto f Filter.atTop (nhds target) := by
    intro target f hf
    have hsub : Filter.Tendsto (fun L ↦ f L - target) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      exact hf L hL
    simpa using hsub.add_const target
  refine ⟨h_lim _ _ fun L hL ↦ ?_, h_lim _ _ fun L hL ↦ ?_⟩
  · obtain ⟨hfac, hlen⟩ := hu L hL
    have hb := (abs_charDensity_factor_concatFibInf_lt hfac (by omega)).1
    rw [hlen] at hb
    exact hb.le
  · obtain ⟨hfac, hlen⟩ := hu L hL
    have hb := (abs_charDensity_factor_concatFibInf_lt hfac (by omega)).2
    rw [hlen] at hb
    exact hb.le

/-- Decimal approximations `1 / φ^2 ≈ 0.381966` and `1 / φ ≈ 0.618034` accurate within `10⁻⁶`. -/
theorem goldenRatio_density_approx :
    |1 / Real.goldenRatio ^ 2 - 0.381966| < 1e-6 ∧ |1 / Real.goldenRatio - 0.618034| < 1e-6 := by
  have hlo : (2.236066 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < (2.236070 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv : 1 / Real.goldenRatio = (Real.sqrt 5 - 1) / 2 := by
    rw [one_div, Real.inv_goldenRatio, Real.goldenConj]; ring
  have hinv_sq : 1 / Real.goldenRatio ^ 2 = (3 - Real.sqrt 5) / 2 := by
    rw [← one_sub_inv_goldenRatio_eq_inv_sq_paper, hinv]; ring
  rw [hinv, hinv_sq, abs_lt, abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Length-`1` subwords `[false]` and `[true]` appear in `concatFibWord 5` and `concatFibInf` and
realize the extreme `0`-densities `1` and `0`. -/
theorem subword_len_one_density_extremes :
    [false] ∈ (concatFibWord 5).subwordSet 1 ∧
    [true] ∈ (concatFibWord 5).subwordSet 1 ∧
    IsFactorOfInf [false] concatFibInf ∧
    IsFactorOfInf [true] concatFibInf ∧
    charDensity false [false] = 1 ∧
    charDensity false [true] = 0 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · refine isFactorOfInf_iff.mpr ⟨1, ?_⟩
    rw [List.infSlice_eq_ofFn, List.ofFn_succ, List.ofFn_zero]
    simp [concatFibInf_apply, fibonacciWord_one]
  · refine isFactorOfInf_iff.mpr ⟨0, ?_⟩
    rw [List.infSlice_eq_ofFn, List.ofFn_succ, List.ofFn_zero]
    simp [concatFibInf_apply, fibonacciWord_zero]
  · rw [charDensity_def]; norm_num
  · rw [charDensity_def]; norm_num

/-- Subword complexity of `concatFibInf` equals `L + 1` for every length `L : ℕ`. -/
theorem oneSidedComplexity_concatFibInf (L : ℕ) :
    oneSidedComplexity concatFibInf L = L + 1 := by
  rw [concatFibInf_eq_comp_fibonacciWord, ← characteristicSturmian_inv_goldenRatio_eq]
  exact oneSidedComplexity_characteristicSturmian
    inv_goldenRatio_mem_Ioo irrational_inv_goldenRatio L

/-- Exact palindromic factor complexity of the concatenation infinite Fibonacci word
`concatFibInf` for all `L ≥ 1`: `2` palindromic factors for odd `L`, and `1` for even `L`. -/
theorem oneSidedPalindromeComplexity_concatFibInf {L : ℕ} (hL : 1 ≤ L) :
    oneSidedPalindromeComplexity concatFibInf L = if Odd L then 2 else 1 := by
  rw [concatFibInf_eq_comp_fibonacciWord, ← characteristicSturmian_inv_goldenRatio_eq]
  exact oneSidedPalindromeComplexity_characteristicSturmian_eq
    inv_goldenRatio_mem_Ioo irrational_inv_goldenRatio hL

end SturmianFactorDensityConvergence

end Papers.arxiv_2507_19351
