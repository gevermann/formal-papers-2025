module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataly Brukhim, Ariel Bruner, Orit E. Raz,
   "A note on the distinct distances problem over finite fields", arXiv:2510.10869,
   https://arxiv.org/abs/2510.10869. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10869.SimplexCodes
public import PaperLib.Combinatorics.SetFamily.HammingDistance.Basic
public import PaperLib.Combinatorics.Additive.SidonExtraction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Section 4: Rainbow Sets, Distance-Rainbow Separation, and Binary Extremal Bounds

This module formalizes Section 4 and Theorems `\label{thm:gap}`, and
`\label{thm:large_set_large_rainbow}` (`1-intro.tex`
and `3-rainbow.tex`) of `arXiv:2510.10869`, strictly under standard Lean axioms:

1. **Alphabet construction `aSet` and Claim `clm:An`** (`aVec`, `aSet`, `hammingDist_aVec`,
   `not_clm_An_literal`, `maxRainbowCard_aSet`): constructs `A_n ⊆ Fin n → Fin (n + 1)` with
   `hammingPosDistSet (aSet n) = Icc 1 n`, `hammingDistSet (aSet n) = Icc 0 n`, and
   `maxRainbowCard (aSet n) = 2` (`1 ≤ n`), while documenting and proving the off-by-one errata
   in `clm:An` and `|\Delta(A)| = n`.
2. **Distance-rainbow separation (`thm_gap`, `gapSet`)**: embeds `aSet n` into `Fin N → ZMod 2`
   via `binarySimplexEmb` and `Finset.zeroPadEmb`, proving `|\Delta(S_N)| = \Theta(\sqrt{N})`
   with explicit constants `(1 / Real.sqrt 3) * Real.sqrt N ≤ #Δ ≤ 2 * Real.sqrt N` (`12 ≤ N`)
   and `maxRainbowCard (S_N) = 2` for all `N ≥ 1`.
3. **Large binary rainbow sets (`thm_existence_huge_rainbow`)**: applies `thm_erdos1941problem`
   (`Finset.erdos_turan_sidon_asymptotic`) to binary prefix vectors `prefixOnes` to obtain
   rainbow sets of size `(1 / Real.sqrt 2 - ε) * Real.sqrt n` for all `n > n₀(ε)`.
4. **Chain pigeonhole and dense rainbow extraction (`lem_pigeonhole`,
   `thm_large_set_large_rainbow`)**: defines the coordinate inclusion partial order `coordLe` on
   `Fin n → ZMod 2`, counts maximal permutation chains `permChain` per nonzero vector, proves
   `lem_pigeonhole` (`∃ a, ∃ C ⊆ S + a, IsCoordChain C ∧ α * n ≤ #C`), and combines it with
   `thm_komlos1975linear` (`Finset.komlos_sulyok_szemeredi_sidon`) to prove
   `maxRainbowCard S ≥ (1 / 40) * Real.sqrt (α * n)` whenever `|S| ≥ α * 2^n`.

## Main declarations

* `Papers.arxiv_2510_10869.aVec`, `Papers.arxiv_2510_10869.aSet`
* `Papers.arxiv_2510_10869.not_clm_An_literal`, `Papers.arxiv_2510_10869.hammingDist_aVec`
* `Papers.arxiv_2510_10869.hammingPosDistSet_aSet`
* `Papers.arxiv_2510_10869.hammingDistSet_aSet`
* `Papers.arxiv_2510_10869.aSet_card_hammingDistSet_succ_ne`
* `Papers.arxiv_2510_10869.maxRainbowCard_aSet`
* `Papers.arxiv_2510_10869.gapSet`, `Papers.arxiv_2510_10869.thm_gap`
* `Papers.arxiv_2510_10869.thm_erdos1941problem`, `Papers.arxiv_2510_10869.prefixOnes`
* `Papers.arxiv_2510_10869.thm_existence_huge_rainbow`
* `Papers.arxiv_2510_10869.coordLe`, `Papers.arxiv_2510_10869.IsCoordChain`
* `Papers.arxiv_2510_10869.permChain`, `Papers.arxiv_2510_10869.lem_pigeonhole`
* `Papers.arxiv_2510_10869.thm_komlos1975linear`
* `Papers.arxiv_2510_10869.thm_large_set_large_rainbow_explicit`
* `Papers.arxiv_2510_10869.thm_large_set_large_rainbow`
* `Papers.arxiv_2510_10869.rainbow_domain_witness`

## Source correspondence

* `3-rainbow.tex:14-60`: `aVec`, `aSet`, `hammingDist_aVec`,
  `hammingPosDistSet_aSet`, `hammingDistSet_aSet`, `maxRainbowCard_aSet`.
* `1-intro.tex:65-67`, `3-rainbow.tex:62-66`: `gapSet`,
  `gapSet_card_hammingDistSet_bounds`, `maxRainbowCard_gapSet`, `thm_gap`.
* `1-intro.tex:71-74`, `3-rainbow.tex:70-103`: `thm_erdos1941problem`, `prefixOnes`,
  `thm_existence_huge_rainbow`.
* `1-intro.tex:77-80`, `3-rainbow.tex:105-171`: `coordLe`,
  `IsCoordChain`, `permChain`, `lem_pigeonhole`, `thm_komlos1975linear`,
  `thm_large_set_large_rainbow_explicit`, `thm_large_set_large_rainbow`.

## Formalization Notes

* `3-rainbow.tex:28` states `dist_H(a_{i₁}, a_{i₂}) = i₂` for
  `1 ≤ i₁ < i₂ ≤ n + 1`, whereas the proof counts `1 ≤ j < i₂` and yields `i₂ - 1` (impossible
  as written when `i₂ = n + 1`, formalized in `not_clm_An_literal` and `hammingDist_aVec`).
* `3-rainbow.tex:52` writes `|\Delta(A)| = n`, omitting `0 ∈ \Delta(A)`
  (`aSet_card_hammingDistSet_succ_ne` gives `|\Delta(A_2)| = 3 ≠ 2`).
* `3-rainbow.tex:60` writes `|A_n \setminus \{a_m\}| ≤ 1` in place of `|R \setminus \{a_m\}| ≤ 1`.
* `3-rainbow.tex:101` writes `j - 1` instead of `j - i` for `w(x_j) - w(x_i)`.
* `3-rainbow.tex:118` writes `w(x)!(n - w(x))!` without `x ≠ 0` (`permChain` excludes `0` so
  each vector of weight `1 ≤ w ≤ n` lies in `w!(n - w)!` chains and `0` lies in `0`).
-/

public section

namespace Papers.arxiv_2510_10869

open Filter Finset PaperLib

/-! ### 1. Alphabet construction `aSet` and Claim `clm:An` -/

/-- The `(n + 1)` vectors `aVec n i ∈ Fin n → Fin (n + 1)` defined by
`(aVec n i j).val = if j.val ≤ i.val then i.val - j.val else 0`. -/
def aVec (n : ℕ) (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  ⟨if j.val ≤ i.val then i.val - j.val else 0, by split_ifs <;> omega⟩

/-- Definitional expansion of `aVec`. -/
theorem aVec_def (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    (aVec n i j).val = if j.val ≤ i.val then i.val - j.val else 0 := by rfl

@[simp]
theorem aVec_val (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    (aVec n i j).val = if j.val ≤ i.val then i.val - j.val else 0 := by rfl

/-- Refutes the literal 1-based statement of Claim `clm:An` (`3-rainbow.tex:28`): for every
`n ≥ 1`, no function `a : Fin (n + 1) → Fin n → Fin (n + 1)` satisfies
`hammingDist (a i₁) (a i₂) = i₂.val + 1` for all `i₁ < i₂`, since `i₂ = n` would exceed `n`. -/
theorem not_clm_An_literal {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n + 1) → Fin n → Fin (n + 1)) :
    ¬ ∀ i₁ i₂ : Fin (n + 1), i₁ < i₂ → hammingDist (a i₁) (a i₂) = i₂.val + 1 := by
  intro h
  let z : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let m : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have h0n : z < m := by simpa [Fin.lt_def, z, m] using (by omega : 0 < n)
  have hdist := h z m h0n
  have hle : hammingDist (a z) (a m) ≤ n := by
    simpa using (hammingDist_le_card_fintype : hammingDist (a z) (a m) ≤ Fintype.card (Fin n))
  have hm : m.val = n := rfl
  omega

/-- Concrete `n = 2` refutation of the literal `clm:An` distance formula. -/
theorem not_clm_An_literal_two (a : Fin 3 → Fin 2 → Fin 3) :
    ¬ ∀ i₁ i₂ : Fin 3, i₁ < i₂ → hammingDist (a i₁) (a i₂) = i₂.val + 1 :=
  not_clm_An_literal (by omega) a

/-- Corrected Claim `clm:An`: for `i₁ < i₂` in `Fin (n + 1)`,
`hammingDist (aVec n i₁) (aVec n i₂) = i₂.val` (i.e., `i₂ - 1` in 1-based indexing). -/
theorem hammingDist_aVec {n : ℕ} {i₁ i₂ : Fin (n + 1)} (hi : i₁ < i₂) :
    hammingDist (aVec n i₁) (aVec n i₂) = i₂.val := by
  have hi_val : i₁.val < i₂.val := hi
  have hne : ∀ j : Fin n, aVec n i₁ j ≠ aVec n i₂ j ↔ j.val < i₂.val := by
    intro j
    rw [ne_eq, Fin.ext_iff, aVec_val, aVec_val]
    split_ifs <;> omega
  rw [hammingDist]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ aVec n i₁ j ≠ aVec n i₂ j) =
      Finset.univ.filter fun j : Fin n ↦ j.val < i₂.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hne j]
  rw [hfilt]
  refine (Finset.card_bij (fun j _ ↦ j.val)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ?_).trans (Finset.card_range i₂.val)
  have hm_lt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.lt_succ_iff.mp i₂.isLt)
  exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩

/-- The map `aVec n : Fin (n + 1) → Fin n → Fin (n + 1)` is injective. -/
theorem aVec_injective (n : ℕ) : Function.Injective (aVec n) := by
  intro i₁ i₂ h
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have hdist := hammingDist_aVec hlt
    rw [h, hammingDist_self] at hdist
    have : (0 : ℕ) < i₂.val := lt_of_le_of_lt (Nat.zero_le _) hlt
    omega
  · rfl
  · have hdist := hammingDist_aVec hgt
    rw [h, hammingDist_self] at hdist
    have : (0 : ℕ) < i₁.val := lt_of_le_of_lt (Nat.zero_le _) hgt
    omega

/-- The set `A_n = {aVec n i | i : Fin (n + 1)} ⊆ Fin n → Fin (n + 1)`. -/
def aSet (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  Finset.univ.image (aVec n)

/-- Definitional expansion of `aSet`. -/
theorem aSet_def (n : ℕ) : aSet n = Finset.univ.image (aVec n) := by rfl

@[simp]
theorem mem_aSet {n : ℕ} {x : Fin n → Fin (n + 1)} :
    x ∈ aSet n ↔ ∃ i : Fin (n + 1), aVec n i = x := by
  simp [aSet_def]

/-- `aSet n` has cardinality `n + 1`. -/
theorem card_aSet (n : ℕ) : (aSet n).card = n + 1 := by
  rw [aSet_def, Finset.card_image_of_injective _ (aVec_injective n), Finset.card_univ,
    Fintype.card_fin]

/-- The positive Hamming distance set of `aSet n` is `Finset.Icc 1 n`. -/
theorem hammingPosDistSet_aSet (n : ℕ) :
    Finset.hammingPosDistSet (aSet n) = Finset.Icc 1 n := by
  ext d
  simp only [Finset.mem_hammingPosDistSet, mem_aSet, Finset.mem_Icc]
  constructor
  · rintro ⟨_, ⟨i₁, rfl⟩, _, ⟨i₂, rfl⟩, hne, rfl⟩
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg (aVec n) h)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · rw [hammingDist_aVec hlt]
      exact ⟨lt_of_le_of_lt (Nat.zero_le _) hlt, Nat.lt_succ_iff.mp i₂.isLt⟩
    · rw [hammingDist_comm, hammingDist_aVec hgt]
      exact ⟨lt_of_le_of_lt (Nat.zero_le _) hgt, Nat.lt_succ_iff.mp i₁.isLt⟩
  · rintro ⟨hd1, hdn⟩
    let i₁ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let i₂ : Fin (n + 1) := ⟨d, Nat.lt_succ_of_le hdn⟩
    have hi : i₁ < i₂ := by simpa [Fin.lt_def, i₁, i₂] using (by omega : 0 < d)
    refine ⟨aVec n i₁, ⟨i₁, rfl⟩, aVec n i₂, ⟨i₂, rfl⟩,
      fun h ↦ hi.ne (aVec_injective n h), ?_⟩
    simpa [i₂] using hammingDist_aVec hi

/-- The full Hamming distance set of `aSet n` is `Finset.Icc 0 n`. -/
theorem hammingDistSet_aSet (n : ℕ) :
    Finset.hammingDistSet (aSet n) = Finset.Icc 0 n := by
  have hne : (aSet n).Nonempty := ⟨aVec n ⟨0, Nat.zero_lt_succ n⟩, by simp⟩
  rw [Finset.hammingDistSet_eq_insert_hammingPosDistSet hne, hammingPosDistSet_aSet]
  ext d
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

/-- `aSet n` spans `n + 1` distinct Hamming distances (including distance `0`). -/
theorem card_hammingDistSet_aSet (n : ℕ) :
    (Finset.hammingDistSet (aSet n)).card = n + 1 := by
  rw [hammingDistSet_aSet]
  simp [Nat.card_Icc]

/-- Concrete witness for the `3-rainbow.tex:52` off-by-one discrepancy:
`aSet 2` has `#Δ(A_2) = 3 ≠ 2` (and `hammingDist (aVec 2 0) (aVec 2 2) = 2 ≠ 3`). -/
theorem aSet_card_hammingDistSet_succ_ne :
    (Finset.hammingDistSet (aSet 2)).card = 3 ∧
      (Finset.hammingDistSet (aSet 2)).card ≠ 2 ∧
      hammingDist (aVec 2 ⟨0, by omega⟩) (aVec 2 ⟨2, by omega⟩) = 2 := by
  have hcard : (Finset.hammingDistSet (aSet 2)).card = 3 := card_hammingDistSet_aSet 2
  have hdist : hammingDist (aVec 2 ⟨0, by omega⟩) (aVec 2 ⟨2, by omega⟩) = 2 :=
    hammingDist_aVec (by decide)
  exact ⟨hcard, by omega, hdist⟩

/-- For all `n ≥ 1`, `Finset.maxRainbowCard (aSet n) = 2`. -/
theorem maxRainbowCard_aSet {n : ℕ} (hn : 1 ≤ n) :
    Finset.maxRainbowCard (aSet n) = 2 := by
  apply le_antisymm
  · rw [Finset.maxRainbowCard_le_iff]
    intro R hRS hR
    by_cases hR0 : R = ∅
    · subst hR0; simp
    · let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ aVec n i ∈ R
      have hR_img : R = I.image (aVec n) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I]
        constructor
        · intro hx
          obtain ⟨i, rfl⟩ := mem_aSet.mp (hRS hx)
          exact ⟨i, hx, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact hi
      have hI_ne : I.Nonempty := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
        obtain ⟨i, rfl⟩ := mem_aSet.mp (hRS hx)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      let m := I.max' hI_ne
      have hm_mem : aVec n m ∈ R := (Finset.mem_filter.mp (I.max'_mem hI_ne)).2
      have hsub_le : (I.erase m).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        simp only [Finset.mem_erase] at hi₁ hi₂
        have hi₁R : aVec n i₁ ∈ R := (Finset.mem_filter.mp hi₁.2).2
        have hi₂R : aVec n i₂ ∈ R := (Finset.mem_filter.mp hi₂.2).2
        have hi₁_lt : i₁ < m := lt_of_le_of_ne (I.le_max' i₁ hi₁.2) hi₁.1
        have hi₂_lt : i₂ < m := lt_of_le_of_ne (I.le_max' i₂ hi₂.2) hi₂.1
        have hd₁ : hammingDist (aVec n m) (aVec n i₁) = m.val := by
          rw [hammingDist_comm, hammingDist_aVec hi₁_lt]
        have hd₂ : hammingDist (aVec n m) (aVec n i₂) = m.val := by
          rw [hammingDist_comm, hammingDist_aVec hi₂_lt]
        have hne_m : aVec n m ≠ aVec n i₁ := fun h ↦ hi₁.1 (aVec_injective n h).symm
        rcases hR hm_mem hi₁R hm_mem hi₂R hne_m (hd₁.trans hd₂.symm) with
          ⟨_, heq⟩ | ⟨_, heq⟩
        · exact aVec_injective n heq
        · exact absurd (aVec_injective n heq) hi₁.1
      have hI_card : I.card ≤ 2 := by
        have hcard_eq : (I.erase m).card + 1 = I.card :=
          Finset.card_erase_add_one (I.max'_mem hI_ne)
        omega
      calc
        R.card = (I.image (aVec n)).card := by rw [hR_img]
        _ = I.card := Finset.card_image_of_injective _ (aVec_injective n)
        _ ≤ 2 := hI_card
  · rw [Finset.two_le_maxRainbowCard_iff, card_aSet]
    omega

/-! ### 2. Distance-rainbow separation (`thm:gap`) -/

private lemma two_le_sqrt_div_three {N : ℕ} (h12 : 12 ≤ N) : 2 ≤ Nat.sqrt (N / 3) :=
  Nat.le_sqrt.mpr (by omega)

private lemma gapSet_dim_le {N : ℕ} (h12 : 12 ≤ N) :
    Nat.sqrt (N / 3) * (2 ^ binaryExp (Nat.sqrt (N / 3) + 1) - 1) ≤ N := by
  set n := Nat.sqrt (N / 3)
  have hn2 : 2 ≤ n := two_le_sqrt_div_three h12
  have hpow : 2 ^ binaryExp (n + 1) ≤ 2 * (n + 1) - 1 :=
    two_pow_binaryExp_le_two_mul_sub_one (by omega)
  have hpow1 : 1 ≤ 2 ^ binaryExp (n + 1) := Nat.one_le_two_pow
  have hsub : 2 ^ binaryExp (n + 1) - 1 ≤ 2 * n := by omega
  have hn_sq : n * n ≤ N / 3 := Nat.sqrt_le (N / 3)
  calc
    n * (2 ^ binaryExp (n + 1) - 1) ≤ n * (2 * n) := Nat.mul_le_mul_left n hsub
    _ = 2 * (n * n) := by ring
    _ ≤ 3 * (n * n) := by omega
    _ ≤ 3 * (N / 3) := Nat.mul_le_mul_left 3 hn_sq
    _ ≤ N := Nat.mul_div_le N 3

/-- Binary family `gapSet N ⊆ Fin N → ZMod 2` witnessing Theorem `thm:gap`:
- for `N = 0`: `∅`;
- for `1 ≤ N < 12`: `{0, e₀}` (two vectors at distance `1`);
- for `12 ≤ N`: `aSet (Nat.sqrt (N / 3))` embedded via `binarySimplexEmb` and `zeroPadEmb`. -/
noncomputable def gapSet (N : ℕ) : Finset (Fin N → ZMod 2) :=
  if h12 : 12 ≤ N then
    let n := Nat.sqrt (N / 3)
    ((aSet n).image (binarySimplexEmb (n + 1) n)).image
      (Finset.zeroPadEmb (gapSet_dim_le h12))
  else if _h1 : 1 ≤ N then
    {0, fun i ↦ if i.val = 0 then 1 else 0}
  else
    ∅

private lemma gapSet_of_ge_twelve {N : ℕ} (h12 : 12 ≤ N) :
    gapSet N =
      ((aSet (Nat.sqrt (N / 3))).image (binarySimplexEmb (Nat.sqrt (N / 3) + 1)
        (Nat.sqrt (N / 3)))).image (Finset.zeroPadEmb (gapSet_dim_le h12)) := by
  dsimp only [gapSet]
  split_ifs
  rfl

private lemma gapSet_of_one_le_lt_twelve {N : ℕ} (h1 : 1 ≤ N) (h12 : ¬ 12 ≤ N) :
    gapSet N = {0, fun i ↦ if i.val = 0 then (1 : ZMod 2) else 0} := by
  dsimp only [gapSet]
  split_ifs
  rfl

/-- Exact distance-set cardinality of `gapSet N` for `12 ≤ N`. -/
theorem card_hammingDistSet_gapSet_of_ge_twelve {N : ℕ} (h12 : 12 ≤ N) :
    (Finset.hammingDistSet (gapSet N)).card = Nat.sqrt (N / 3) + 1 := by
  set n := Nat.sqrt (N / 3)
  have hn2 : 2 ≤ n := two_le_sqrt_div_three h12
  rw [gapSet_of_ge_twelve h12, Finset.hammingDistSet_image_zeroPadEmb,
    card_hammingDistSet_image_binarySimplexEmb (by omega : 2 ≤ n + 1),
    card_hammingDistSet_aSet]

/-- Explicit finite-`N` bounds on `#Δ(gapSet N)` for all `N ≥ 12`. -/
theorem gapSet_card_hammingDistSet_bounds {N : ℕ} (h12 : 12 ≤ N) :
    (1 / Real.sqrt 3) * Real.sqrt N ≤ ((Finset.hammingDistSet (gapSet N)).card : ℝ) ∧
      ((Finset.hammingDistSet (gapSet N)).card : ℝ) ≤ 2 * Real.sqrt N := by
  set n := Nat.sqrt (N / 3)
  have hcard : ((Finset.hammingDistSet (gapSet N)).card : ℝ) = (n : ℝ) + 1 := by
    rw [card_hammingDistSet_gapSet_of_ge_twelve h12]
    push_cast
    rfl
  rw [hcard]
  have hn2 : 2 ≤ n := two_le_sqrt_div_three h12
  have hlt_sq : N < 3 * (n + 1) ^ 2 := by
    have h1 : N / 3 < (n + 1) ^ 2 := Nat.lt_succ_sqrt' (N / 3)
    have h2 : N ≤ 3 * (N / 3) + 2 := by omega
    nlinarith
  have hlt_real : (N : ℝ) < 3 * ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hlt_sq
  have hlo : (1 / Real.sqrt 3) * Real.sqrt N ≤ (n : ℝ) + 1 := by
    have hdiv : (N : ℝ) / 3 ≤ ((n : ℝ) + 1) ^ 2 := by linarith
    have hsqrt : Real.sqrt ((N : ℝ) / 3) ≤ (n : ℝ) + 1 := by
      calc
        Real.sqrt ((N : ℝ) / 3) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
    calc
      (1 / Real.sqrt 3) * Real.sqrt N = Real.sqrt N / Real.sqrt 3 := by ring
      _ = Real.sqrt ((N : ℝ) / 3) := (Real.sqrt_div (Nat.cast_nonneg N) 3).symm
      _ ≤ (n : ℝ) + 1 := hsqrt
  have hle_N : n ^ 2 ≤ N := by
    have h1 : n * n ≤ N / 3 := Nat.sqrt_le (N / 3)
    have h2 : 3 * (n * n) ≤ 3 * (N / 3) := Nat.mul_le_mul_left 3 h1
    have h3 : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
    nlinarith
  have hhi : (n : ℝ) + 1 ≤ 2 * Real.sqrt N := by
    have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt N := by
      calc
        (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hle_N)
    have hn_le_2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    linarith
  exact ⟨hlo, hhi⟩

/-- For every `N ≥ 1`, `Finset.maxRainbowCard (gapSet N) = 2`. -/
theorem maxRainbowCard_gapSet {N : ℕ} (hN : 1 ≤ N) :
    Finset.maxRainbowCard (gapSet N) = 2 := by
  by_cases h12 : 12 ≤ N
  · set n := Nat.sqrt (N / 3)
    have hn2 : 2 ≤ n := two_le_sqrt_div_three h12
    rw [gapSet_of_ge_twelve h12, Finset.maxRainbowCard_image_zeroPadEmb,
      maxRainbowCard_image_binarySimplexEmb (by omega : 2 ≤ n + 1),
      maxRainbowCard_aSet (by omega)]
  · rw [gapSet_of_one_le_lt_twelve hN h12]
    let e₀ : Fin N → ZMod 2 := fun i ↦ if i.val = 0 then 1 else 0
    have hne : (0 : Fin N → ZMod 2) ≠ e₀ := by
      intro h
      have h0 := congrFun h ⟨0, hN⟩
      simp [e₀] at h0
    have hcard : ({0, e₀} : Finset (Fin N → ZMod 2)).card = 2 := Finset.card_pair hne
    apply le_antisymm
    · exact (Finset.maxRainbowCard_le_card _).trans_eq hcard
    · exact (Finset.two_le_maxRainbowCard_iff _).mpr hcard.ge

/-- **Theorem (`thm:gap`)**: there exists a family `S N ⊆ Fin N → ZMod 2` such that
`|\Delta(S N)| = \Theta(\sqrt{N})` as `N → ∞` and `maxRainbowCard (S N) = 2` for all `N ≥ 1`. -/
theorem thm_gap :
    ∃ S : (N : ℕ) → Finset (Fin N → ZMod 2),
      (fun N : ℕ ↦ ((Finset.hammingDistSet (S N)).card : ℝ)) =Θ[atTop]
        (fun N : ℕ ↦ Real.sqrt N) ∧
      ∀ N, 1 ≤ N → Finset.maxRainbowCard (S N) = 2 := by
  refine ⟨gapSet, ⟨?_, ?_⟩, fun _ hN ↦ maxRainbowCard_gapSet hN⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 12] with N h12
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg N)]
    exact (gapSet_card_hammingDistSet_bounds h12).2
  · refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt 3, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 12] with N h12
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg N), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hlo := (gapSet_card_hammingDistSet_bounds h12).1
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    calc
      Real.sqrt N = Real.sqrt 3 * ((1 / Real.sqrt 3) * Real.sqrt N) := by
        field_simp [hsqrt3_pos.ne']
      _ ≤ Real.sqrt 3 * ((Finset.hammingDistSet (gapSet N)).card : ℝ) := by gcongr

/-! ### 3. Erdős–Turán Sidon sets and Theorem `thm:existence_huge_rainbow` -/

/-- **Theorem (`thm:erdos1941problem`)**: restatement of `Finset.erdos_turan_sidon_asymptotic`. -/
theorem thm_erdos1941problem (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∃ B ⊆ Finset.Icc 1 n, Set.IsAddSidon (B : Set ℕ) ∧
        (1 / Real.sqrt 2 - ε) * Real.sqrt n ≤ (B.card : ℝ) :=
  Finset.erdos_turan_sidon_asymptotic ε hε

/-- Binary prefix vector in `Fin n → ZMod 2` with `1`s in the first `i` coordinates and `0`s
thereafter. -/
def prefixOnes (n i : ℕ) : Fin n → ZMod 2 :=
  fun j ↦ if j.val < i then 1 else 0

/-- Definitional expansion of `prefixOnes`. -/
theorem prefixOnes_def (n i : ℕ) :
    prefixOnes n i = fun j ↦ if j.val < i then (1 : ZMod 2) else 0 := by rfl

@[simp]
theorem prefixOnes_apply (n i : ℕ) (j : Fin n) :
    prefixOnes n i j = if j.val < i then (1 : ZMod 2) else 0 := by rfl

/-- For `i ≤ n`, `hammingNorm (prefixOnes n i) = i`. -/
theorem hammingNorm_prefixOnes {n i : ℕ} (hi : i ≤ n) :
    hammingNorm (prefixOnes n i) = i := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ prefixOnes n i j ≠ 0) =
      Finset.univ.filter fun j : Fin n ↦ j.val < i := by
    ext j
    simp [prefixOnes_apply]
  change (Finset.univ.filter fun j : Fin n ↦ prefixOnes n i j ≠ 0).card = i
  rw [hfilt]
  refine (Finset.card_bij (fun j _ ↦ j.val)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ?_).trans (Finset.card_range i)
  have hm_lt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hi
  exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩

/-- `prefixOnes n` is injective on `{i : ℕ | i ≤ n}`. -/
theorem prefixOnes_injOn (n : ℕ) : Set.InjOn (prefixOnes n) {i : ℕ | i ≤ n} := by
  intro i hi j hj hij
  have hnorm := congrArg hammingNorm hij
  rwa [hammingNorm_prefixOnes hi, hammingNorm_prefixOnes hj] at hnorm

/-- For `i ≤ j ≤ n`, `hammingDist (prefixOnes n i) (prefixOnes n j) = j - i`. -/
theorem hammingDist_prefixOnes {n i j : ℕ} (hj : j ≤ n) (hij : i ≤ j) :
    hammingDist (prefixOnes n i) (prefixOnes n j) = j - i := by
  have hne : ∀ k : Fin n, prefixOnes n i k ≠ prefixOnes n j k ↔ i ≤ k.val ∧ k.val < j := by
    intro k
    simp only [prefixOnes_apply]
    by_cases hki : k.val < i <;> by_cases hkj : k.val < j <;> simp [hki, hkj] <;> omega
  rw [hammingDist]
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ prefixOnes n i k ≠ prefixOnes n j k) =
      Finset.univ.filter fun k : Fin n ↦ i ≤ k.val ∧ k.val < j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hne k]
  rw [hfilt]
  refine (Finset.card_bij (fun k _ ↦ k.val)
    (fun _ hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ?_).trans (Nat.card_Ico i j)
  have hm_ico := Finset.mem_Ico.mp hm
  have hm_lt : m < n := lt_of_lt_of_le hm_ico.2 hj
  exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_ico⟩, rfl⟩

private lemma sidon_sub_eq_sub {B : Set ℕ} (hSid : Set.IsAddSidon B) {i j k l : ℕ}
    (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (hl : l ∈ B)
    (hij : i < j) (hkl : k < l) (heq : j - i = l - k) :
    i = k ∧ j = l := by
  have hsum : j + k = i + l := by omega
  rcases (Set.isAddSidon_iff.mp hSid) hj hk hi hl hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · exact ⟨rfl, rfl⟩

/-- Any additive Sidon subset `B ⊆ Finset.Icc 0 n` maps under `prefixOnes n` to a rainbow set. -/
theorem isRainbow_image_prefixOnes_of_isAddSidon {n : ℕ} {B : Finset ℕ}
    (hBn : ∀ i ∈ B, i ≤ n) (hSid : Set.IsAddSidon (B : Set ℕ)) :
    Finset.IsRainbow (B.image (prefixOnes n)) := by
  intro x hx y hy z hz w hw hxy hdist
  simp only [Finset.mem_image] at hx hy hz hw
  rcases hx with ⟨i, hiB, rfl⟩
  rcases hy with ⟨j, hjB, rfl⟩
  rcases hz with ⟨k, hkB, rfl⟩
  rcases hw with ⟨l, hlB, rfl⟩
  have hij_ne : i ≠ j := fun h ↦ hxy (congrArg (prefixOnes n) h)
  have hzw : prefixOnes n k ≠ prefixOnes n l := by
    intro h
    rw [h, hammingDist_self, hammingDist_eq_zero] at hdist
    exact hxy hdist
  have hkl_ne : k ≠ l := fun h ↦ hzw (congrArg (prefixOnes n) h)
  have hi_le : i ≤ n := hBn i hiB
  have hj_le : j ≤ n := hBn j hjB
  have hk_le : k ≤ n := hBn k hkB
  have hl_le : l ≤ n := hBn l hlB
  rcases lt_or_gt_of_ne hij_ne with hij | hji <;>
    rcases lt_or_gt_of_ne hkl_ne with hkl | hlk
  · rw [hammingDist_prefixOnes hj_le hij.le, hammingDist_prefixOnes hl_le hkl.le] at hdist
    obtain ⟨rfl, rfl⟩ := sidon_sub_eq_sub hSid hiB hjB hkB hlB hij hkl hdist
    exact Or.inl ⟨rfl, rfl⟩
  · rw [hammingDist_prefixOnes hj_le hij.le, hammingDist_comm,
      hammingDist_prefixOnes hk_le hlk.le] at hdist
    obtain ⟨rfl, rfl⟩ := sidon_sub_eq_sub hSid hiB hjB hlB hkB hij hlk hdist
    exact Or.inr ⟨rfl, rfl⟩
  · rw [hammingDist_comm, hammingDist_prefixOnes hi_le hji.le,
      hammingDist_prefixOnes hl_le hkl.le] at hdist
    obtain ⟨rfl, rfl⟩ := sidon_sub_eq_sub hSid hjB hiB hkB hlB hji hkl hdist
    exact Or.inr ⟨rfl, rfl⟩
  · rw [hammingDist_comm, hammingDist_prefixOnes hi_le hji.le,
      hammingDist_comm, hammingDist_prefixOnes hk_le hlk.le] at hdist
    obtain ⟨rfl, rfl⟩ := sidon_sub_eq_sub hSid hjB hiB hlB hkB hji hlk hdist
    exact Or.inl ⟨rfl, rfl⟩

/-- **Theorem (`thm:existence_huge_rainbow`)**: for every `ε > 0`, for all sufficiently large
`n`, there exists a rainbow subset `R ⊆ Fin n → ZMod 2` of cardinality at least
`(1 / Real.sqrt 2 - ε) * Real.sqrt n`. -/
theorem thm_existence_huge_rainbow (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∃ R : Finset (Fin n → ZMod 2), Finset.IsRainbow R ∧
        (1 / Real.sqrt 2 - ε) * Real.sqrt n ≤ (R.card : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := thm_erdos1941problem ε hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨B, hBsub, hBSid, hBcard⟩ := hn₀ n hn
  have hBn : ∀ i ∈ B, i ≤ n := fun i hi ↦ (Finset.mem_Icc.mp (hBsub hi)).2
  refine ⟨B.image (prefixOnes n), isRainbow_image_prefixOnes_of_isAddSidon hBn hBSid, ?_⟩
  rw [Finset.card_image_of_injOn ((prefixOnes_injOn n).mono fun i hi ↦ hBn i hi)]
  exact hBcard

/-! ### 4. Coordinate chains, Lemma `lem:pigeonhole`, and Theorem `thm:large_set_large_rainbow` -/

/-- Support-inclusion partial order on `Fin n → ZMod 2`: `coordLe x y` iff every nonzero
coordinate of `x` is also nonzero in `y`. -/
def coordLe {n : ℕ} (x y : Fin n → ZMod 2) : Prop :=
  ∀ i : Fin n, x i ≠ 0 → y i ≠ 0

/-- Definitional expansion of `coordLe`. -/
theorem coordLe_def {n : ℕ} (x y : Fin n → ZMod 2) :
    coordLe x y = ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 := by rfl

@[simp]
theorem coordLe_iff {n : ℕ} {x y : Fin n → ZMod 2} :
    coordLe x y ↔ ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 := Iff.rfl

theorem coordLe_refl {n : ℕ} (x : Fin n → ZMod 2) : coordLe x x :=
  fun _ h ↦ h

private lemma zmod_two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem coordLe_antisymm {n : ℕ} {x y : Fin n → ZMod 2}
    (hxy : coordLe x y) (hyx : coordLe y x) : x = y := by
  ext i
  rcases zmod_two_cases (x i) with hx | hx <;> rcases zmod_two_cases (y i) with hy | hy
  · rw [hx, hy]
  · exact absurd (hyx i (by simp [hy])) (by simp [hx])
  · exact absurd (hxy i (by simp [hx])) (by simp [hy])
  · rw [hx, hy]

theorem coordLe_trans {n : ℕ} {x y z : Fin n → ZMod 2}
    (hxy : coordLe x y) (hyz : coordLe y z) : coordLe x z :=
  fun i hx ↦ hyz i (hxy i hx)

theorem hammingNorm_le_of_coordLe {n : ℕ} {x y : Fin n → ZMod 2} (hxy : coordLe x y) :
    hammingNorm x ≤ hammingNorm y := by
  change (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤
    (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0).card
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hxy i hi

/-- If `coordLe x y`, then `hammingDist x y = hammingNorm y - hammingNorm x`. -/
theorem hammingDist_eq_sub_of_coordLe {n : ℕ} {x y : Fin n → ZMod 2} (hxy : coordLe x y) :
    hammingDist x y = hammingNorm y - hammingNorm x := by
  let Sx : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  let Sy : Finset (Fin n) := Finset.univ.filter fun i ↦ y i ≠ 0
  have hsub : Sx ⊆ Sy := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sx, Sy] at hi ⊢
    exact hxy i hi
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) = Sy \ Sx := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Sx, Sy]
    rcases zmod_two_cases (x i) with hx | hx <;> rcases zmod_two_cases (y i) with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · exact absurd (hxy i (by simp [hx])) (by simp [hy])
    · simp [hx, hy]
  change (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = Sy.card - Sx.card
  rw [hfilt, Finset.card_sdiff_of_subset hsub]

/-- A finite subset `C ⊆ Fin n → ZMod 2` is a `coordLe`-chain if every two elements of `C`
are comparable under `coordLe`. -/
def IsCoordChain {n : ℕ} (C : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, coordLe x y ∨ coordLe y x

/-- Definitional expansion of `IsCoordChain`. -/
theorem isCoordChain_def {n : ℕ} (C : Finset (Fin n → ZMod 2)) :
    IsCoordChain C = ∀ x ∈ C, ∀ y ∈ C, coordLe x y ∨ coordLe y x := by rfl

@[simp]
theorem isCoordChain_iff {n : ℕ} {C : Finset (Fin n → ZMod 2)} :
    IsCoordChain C ↔ ∀ x ∈ C, ∀ y ∈ C, coordLe x y ∨ coordLe y x := Iff.rfl

theorem IsCoordChain.mono {n : ℕ} {C₁ C₂ : Finset (Fin n → ZMod 2)}
    (hsub : C₁ ⊆ C₂) (hC : IsCoordChain C₂) : IsCoordChain C₁ :=
  fun x hx y hy ↦ hC x (hsub hx) y (hsub hy)

/-- `hammingNorm` is injective on any `coordLe`-chain. -/
theorem hammingNorm_injOn_of_isCoordChain {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    (hC : IsCoordChain C) : Set.InjOn hammingNorm (C : Set (Fin n → ZMod 2)) := by
  intro x hx y hy hnorm
  rcases hC x hx y hy with hxy | hyx
  · exact hammingDist_eq_zero.mp (by rw [hammingDist_eq_sub_of_coordLe hxy, hnorm, Nat.sub_self])
  · exact (hammingDist_eq_zero.mp
      (by rw [hammingDist_eq_sub_of_coordLe hyx, hnorm, Nat.sub_self])).symm

private lemma isRainbow_of_isCoordChain_isAddSidon {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    (hC : IsCoordChain C) {B : Finset ℕ} (hSid : Set.IsAddSidon (B : Set ℕ)) :
    Finset.IsRainbow (C.filter fun x ↦ hammingNorm x ∈ B) := by
  let R := C.filter fun x ↦ hammingNorm x ∈ B
  have hRC : R ⊆ C := Finset.filter_subset _ C
  have hinj := (hammingNorm_injOn_of_isCoordChain hC).mono (by exact_mod_cast hRC)
  intro x hx y hy z hz w hw hxy hdist
  have hxB : hammingNorm x ∈ B := (Finset.mem_filter.mp hx).2
  have hyB : hammingNorm y ∈ B := (Finset.mem_filter.mp hy).2
  have hzB : hammingNorm z ∈ B := (Finset.mem_filter.mp hz).2
  have hwB : hammingNorm w ∈ B := (Finset.mem_filter.mp hw).2
  have hzw : z ≠ w := by
    intro h
    rw [h, hammingDist_self, hammingDist_eq_zero] at hdist
    exact hxy hdist
  have hne_xy : hammingNorm x ≠ hammingNorm y := fun h ↦ hxy (hinj hx hy h)
  have hne_zw : hammingNorm z ≠ hammingNorm w := fun h ↦ hzw (hinj hz hw h)
  have hcomp_xy : (coordLe x y ∧ hammingNorm x < hammingNorm y) ∨
      (coordLe y x ∧ hammingNorm y < hammingNorm x) := by
    rcases hC x (hRC hx) y (hRC hy) with h | h
    · exact Or.inl ⟨h, lt_of_le_of_ne (hammingNorm_le_of_coordLe h) hne_xy⟩
    · exact Or.inr ⟨h, lt_of_le_of_ne (hammingNorm_le_of_coordLe h) hne_xy.symm⟩
  have hcomp_zw : (coordLe z w ∧ hammingNorm z < hammingNorm w) ∨
      (coordLe w z ∧ hammingNorm w < hammingNorm z) := by
    rcases hC z (hRC hz) w (hRC hw) with h | h
    · exact Or.inl ⟨h, lt_of_le_of_ne (hammingNorm_le_of_coordLe h) hne_zw⟩
    · exact Or.inr ⟨h, lt_of_le_of_ne (hammingNorm_le_of_coordLe h) hne_zw.symm⟩
  rcases hcomp_xy with ⟨h1, hlt1⟩ | ⟨h1, hlt1⟩ <;>
    rcases hcomp_zw with ⟨h2, hlt2⟩ | ⟨h2, hlt2⟩
  · rw [hammingDist_eq_sub_of_coordLe h1, hammingDist_eq_sub_of_coordLe h2] at hdist
    obtain ⟨hxz, hyw⟩ := sidon_sub_eq_sub hSid hxB hyB hzB hwB hlt1 hlt2 hdist
    exact Or.inl ⟨hinj hx hz hxz, hinj hy hw hyw⟩
  · rw [hammingDist_eq_sub_of_coordLe h1, hammingDist_comm,
      hammingDist_eq_sub_of_coordLe h2] at hdist
    obtain ⟨hxw, hyz⟩ := sidon_sub_eq_sub hSid hxB hyB hwB hzB hlt1 hlt2 hdist
    exact Or.inr ⟨hinj hx hw hxw, hinj hy hz hyz⟩
  · rw [hammingDist_comm, hammingDist_eq_sub_of_coordLe h1,
      hammingDist_eq_sub_of_coordLe h2] at hdist
    obtain ⟨hyz, hxw⟩ := sidon_sub_eq_sub hSid hyB hxB hzB hwB hlt1 hlt2 hdist
    exact Or.inr ⟨hinj hx hw hxw, hinj hy hz hyz⟩
  · rw [hammingDist_comm, hammingDist_eq_sub_of_coordLe h1,
      hammingDist_comm, hammingDist_eq_sub_of_coordLe h2] at hdist
    obtain ⟨hyw, hxz⟩ := sidon_sub_eq_sub hSid hyB hxB hwB hzB hlt1 hlt2 hdist
    exact Or.inl ⟨hinj hx hz hxz, hinj hy hw hyw⟩

/-- Maximal nonzero coordinate chain associated with permutation `π : Equiv.Perm (Fin n)`:
the `n` prefix vectors of weights `1, …, n` along `π`. -/
def permChain (n : ℕ) (π : Equiv.Perm (Fin n)) : Finset (Fin n → ZMod 2) :=
  (Finset.Icc 1 n).image fun k j ↦ if (π.symm j).val < k then (1 : ZMod 2) else 0

/-- Definitional expansion of `permChain`. -/
theorem permChain_def (n : ℕ) (π : Equiv.Perm (Fin n)) :
    permChain n π =
      (Finset.Icc 1 n).image fun k j ↦ if (π.symm j).val < k then (1 : ZMod 2) else 0 := by
  rfl

/-- Every `permChain n π` is a `coordLe`-chain. -/
theorem isCoordChain_permChain (n : ℕ) (π : Equiv.Perm (Fin n)) :
    IsCoordChain (permChain n π) := by
  intro x hx y hy
  simp only [permChain_def, Finset.mem_image] at hx hy
  rcases hx with ⟨k₁, _, rfl⟩
  rcases hy with ⟨k₂, _, rfl⟩
  rcases le_total k₁ k₂ with h | h
  · exact Or.inl fun j hj ↦ by
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hj ⊢
      exact lt_of_lt_of_le hj h
  · exact Or.inr fun j hj ↦ by
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hj ⊢
      exact lt_of_lt_of_le hj h

private lemma card_filter_lt_fin (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  refine (Finset.card_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ?_).trans (Finset.card_range k)
  have hm_lt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hk
  exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩

private lemma hammingNorm_permPrefix {n k : ℕ} (hk : k ≤ n) (π : Equiv.Perm (Fin n)) :
    hammingNorm (fun j : Fin n ↦ if (π.symm j).val < k then (1 : ZMod 2) else 0) = k := by
  change (Finset.univ.filter fun j : Fin n ↦
    (if (π.symm j).val < k then (1 : ZMod 2) else 0) ≠ 0).card = k
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      (if (π.symm j).val < k then (1 : ZMod 2) else 0) ≠ 0) =
      Finset.univ.filter fun j : Fin n ↦ (π.symm j).val < k := by
    ext j; simp
  rw [hfilt]
  have heq : (Finset.univ.filter fun j : Fin n ↦ (π.symm j).val < k).card =
      (Finset.univ.filter fun i : Fin n ↦ i.val < k).card := by
    refine Finset.card_equiv π.symm ?_
    intro j; simp
  rw [heq, card_filter_lt_fin n k hk]

private lemma hammingNorm_le_fin {n : ℕ} (y : Fin n → ZMod 2) : hammingNorm y ≤ n := by
  simpa [hammingNorm] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun j ↦ y j ≠ 0

private lemma mem_permChain_iff {n : ℕ} {y : Fin n → ZMod 2} (hw : 1 ≤ hammingNorm y)
    (π : Equiv.Perm (Fin n)) :
    y ∈ permChain n π ↔ ∀ i : Fin n, i.val < hammingNorm y ↔ y (π i) ≠ 0 := by
  set w := hammingNorm y
  have hw_le : w ≤ n := hammingNorm_le_fin y
  constructor
  · intro hy i
    simp only [permChain_def, Finset.mem_image, Finset.mem_Icc] at hy
    rcases hy with ⟨k, ⟨_, hkn⟩, rfl⟩
    dsimp only [w]
    rw [hammingNorm_permPrefix hkn π]
    simp
  · intro h
    rw [permChain_def, Finset.mem_image]
    refine ⟨w, Finset.mem_Icc.mpr ⟨hw, hw_le⟩, ?_⟩
    ext j
    have hj : (π.symm j).val < w ↔ y j ≠ 0 := by simpa using h (π.symm j)
    rcases zmod_two_cases (y j) with hy0 | hy1
    · have : ¬ (π.symm j).val < w := by simp [hj, hy0]
      simp [this, hy0]
    · have : (π.symm j).val < w := by simp [hj, hy1]
      simp [this, hy1]

private lemma card_perm_mem_permChain {n : ℕ} (y : Fin n → ZMod 2) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ y ∈ permChain n π).card =
      if hammingNorm y = 0 then 0
      else (hammingNorm y).factorial * (n - hammingNorm y).factorial := by
  set w := hammingNorm y
  by_cases hw0 : w = 0
  · simp only [hw0, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hy
    simp only [permChain_def, Finset.mem_image, Finset.mem_Icc] at hy
    rcases hy with ⟨k, ⟨hk1, hkn⟩, rfl⟩
    have hk_eq := hammingNorm_permPrefix hkn π
    dsimp only [w] at hw0
    omega
  · have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
    have hw_le : w ≤ n := hammingNorm_le_fin y
    simp only [hw0, ↓reduceIte]
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ y ∈ permChain n π) =
        Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, i.val < w ↔ y (π i) ≠ 0 := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_permChain_iff hw1 π
    rw [hfilt, ← Fintype.card_subtype]
    let P := {i : Fin n // i.val < w}
    let P' := {i : Fin n // ¬ i.val < w}
    let Q := {j : Fin n // y j ≠ 0}
    let Q' := {j : Fin n // ¬ y j ≠ 0}
    have hcardP : Fintype.card P = w := by
      rw [Fintype.card_subtype]
      exact card_filter_lt_fin n w hw_le
    have hcardQ : Fintype.card Q = w := by
      rw [Fintype.card_subtype]
      rfl
    have hcardP' : Fintype.card P' = n - w := by
      simpa [P', Fintype.card_subtype, Fintype.card_fin, card_filter_lt_fin n w hw_le] using
        Fintype.card_subtype_compl (fun i : Fin n ↦ i.val < w)
    have hcardQ' : Fintype.card Q' = n - w := by
      simpa [Q', Fintype.card_subtype, Fintype.card_fin, w, hammingNorm] using
        Fintype.card_subtype_compl (fun j : Fin n ↦ y j ≠ 0)
    let e0 : {π : Equiv.Perm (Fin n) // ∀ i : Fin n, i.val < w ↔ y (π i) ≠ 0} ≃
        (P ≃ Q) × (P' ≃ Q') :=
      { toFun := fun ⟨π, hπ⟩ ↦
          ( { toFun := fun i ↦ ⟨π i.1, (hπ i.1).mp i.2⟩
              invFun := fun j ↦ ⟨π.symm j.1, (hπ (π.symm j.1)).mpr (by simpa using j.2)⟩
              left_inv := fun i ↦ Subtype.ext (by simp)
              right_inv := fun j ↦ Subtype.ext (by simp) },
            { toFun := fun i ↦ ⟨π i.1, fun h ↦ i.2 ((hπ i.1).mpr h)⟩
              invFun := fun j ↦ ⟨π.symm j.1, fun h ↦ j.2 (by simpa using (hπ _).mp h)⟩
              left_inv := fun i ↦ Subtype.ext (by simp)
              right_inv := fun j ↦ Subtype.ext (by simp) } )
        invFun := fun ⟨f, g⟩ ↦
          ⟨(Equiv.sumCompl (fun i : Fin n ↦ i.val < w)).symm.trans
              ((Equiv.sumCongr f g).trans (Equiv.sumCompl (fun j : Fin n ↦ y j ≠ 0))),
            by
              intro i
              dsimp [Equiv.sumCompl]
              by_cases hi : i.val < w
              · simpa [hi] using (f ⟨i, hi⟩).2
              · simpa [hi] using not_not.mp (g ⟨i, hi⟩).2⟩
        left_inv := fun ⟨π, hπ⟩ ↦ by
          ext i
          dsimp [Equiv.sumCompl]
          by_cases hi : i.val < w <;> simp [hi]
        right_inv := fun ⟨f, g⟩ ↦ by
          ext x
          · dsimp [Equiv.sumCompl]
            simp [x.2]
          · dsimp [Equiv.sumCompl]
            simp [x.2] }
    let ePQ : (P ≃ Q) ≃ Equiv.Perm (Fin w) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq hcardP) (Fintype.equivFinOfCardEq hcardQ)
    let ePQ' : (P' ≃ Q') ≃ Equiv.Perm (Fin (n - w)) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq hcardP') (Fintype.equivFinOfCardEq hcardQ')
    rw [Fintype.card_congr (e0.trans (Equiv.prodCongr ePQ ePQ')),
      Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin]

private lemma card_filter_hammingNorm_eq (n w : ℕ) :
    ((Finset.univ : Finset (Fin n → ZMod 2)).filter fun y ↦ hammingNorm y = w).card =
      n.choose w := by
  refine (Finset.card_bij
    (fun y _ ↦ Finset.univ.filter fun i : Fin n ↦ y i ≠ 0)
    (fun y hy ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
    (fun y₁ _ y₂ _ h ↦ ?_)
    fun T hT ↦ ?_).trans (by simp [Finset.card_powersetCard])
  · ext i
    have hi : (i ∈ Finset.univ.filter fun i : Fin n ↦ y₁ i ≠ 0) ↔
        (i ∈ Finset.univ.filter fun i : Fin n ↦ y₂ i ≠ 0) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases zmod_two_cases (y₁ i) with h1 | h1 <;> rcases zmod_two_cases (y₂ i) with h2 | h2
    · rw [h1, h2]
    · exact absurd (hi.mpr (by simp [h2])) (by simp [h1])
    · exact absurd (hi.mp (by simp [h1])) (by simp [h2])
    · rw [h1, h2]
  · rw [Finset.mem_powersetCard] at hT
    refine ⟨fun i ↦ if i ∈ T then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change (Finset.univ.filter fun i : Fin n ↦ (if i ∈ T then (1 : ZMod 2) else 0) ≠ 0).card = w
      have hfilt : (Finset.univ.filter fun i : Fin n ↦
          (if i ∈ T then (1 : ZMod 2) else 0) ≠ 0) = T := by
        ext i; simp
      rw [hfilt, hT.2]
    · ext i; simp

/-- **Lemma (`lem:pigeonhole`)**: if `S ⊆ Fin n → ZMod 2` satisfies `α * 2^n ≤ |S|`, then
there exist `a` and a `coordLe`-chain `C ⊆ S.image (· + a)` of size `|C| ≥ α * n`. -/
theorem lem_pigeonhole {n : ℕ} {α : ℝ} (S : Finset (Fin n → ZMod 2))
    (hS : α * (2 : ℝ) ^ n ≤ (S.card : ℝ)) :
    ∃ a : Fin n → ZMod 2, ∃ C ⊆ S.image (· + a),
      IsCoordChain C ∧ α * (n : ℝ) ≤ (C.card : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨0, ∅, Finset.empty_subset _, fun _ hx ↦ by simp at hx, by simp⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hsum_y : ∑ y : Fin n → ZMod 2,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦
          y ∈ permChain n π).card = n * n.factorial := by
      simp_rw [card_perm_mem_permChain]
      have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
          hammingNorm y ∈ Finset.Icc 0 n := fun y _ ↦
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hammingNorm_le_fin y⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun y ↦
        if hammingNorm y = 0 then 0
        else (hammingNorm y).factorial * (n - hammingNorm y).factorial)]
      have hfib : ∑ w ∈ Finset.Icc 0 n,
          ∑ y ∈ (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun y ↦ hammingNorm y = w),
            (if hammingNorm y = 0 then 0
              else (hammingNorm y).factorial * (n - hammingNorm y).factorial) =
          ∑ w ∈ Finset.Icc 0 n,
            n.choose w * (if w = 0 then 0 else w.factorial * (n - w).factorial) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hconst :
            (∑ y ∈ (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun y ↦ hammingNorm y = w),
              if hammingNorm y = 0 then 0
              else (hammingNorm y).factorial * (n - hammingNorm y).factorial) =
            ∑ _y ∈ (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun y ↦ hammingNorm y = w),
              (if w = 0 then 0 else w.factorial * (n - w).factorial) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [(Finset.mem_filter.mp hy).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, card_filter_hammingNorm_eq n w]
      have h0_mem : (0 : ℕ) ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩
      have hIcc_erase : (Finset.Icc 0 n).erase 0 = Finset.Icc 1 n := by
        ext w; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [hfib, ← Finset.add_sum_erase _ _ h0_mem, hIcc_erase]
      simp only [↓reduceIte, mul_zero, zero_add]
      have hterm : (∑ w ∈ Finset.Icc 1 n,
          n.choose w * (if w = 0 then 0 else w.factorial * (n - w).factorial)) =
          ∑ _w ∈ Finset.Icc 1 n, n.factorial := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (Finset.mem_Icc.mp hw).2
      rw [hterm, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
      simp
    have htotal : ∑ a : Fin n → ZMod 2, ∑ π : Equiv.Perm (Fin n),
        (S.image (· + a) ∩ permChain n π).card = S.card * (n * n.factorial) := by
      have hterm : ∀ a : Fin n → ZMod 2, ∀ π : Equiv.Perm (Fin n),
          (S.image (· + a) ∩ permChain n π).card =
            ∑ x ∈ S, if x + a ∈ permChain n π then 1 else 0 := by
        intro a π
        rw [← Finset.filter_mem_eq_inter, Finset.filter_image,
          Finset.card_image_of_injective _ (add_left_injective a), Finset.card_filter]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap : ∀ π : Equiv.Perm (Fin n),
          (∑ a : Fin n → ZMod 2, ∑ x ∈ S, if x + a ∈ permChain n π then 1 else 0) =
            ∑ x ∈ S, ∑ a : Fin n → ZMod 2, if x + a ∈ permChain n π then 1 else 0 :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      have hx_eq : ∀ x ∈ S,
          (∑ π : Equiv.Perm (Fin n), ∑ a : Fin n → ZMod 2,
            if x + a ∈ permChain n π then 1 else 0) = n * n.factorial := by
        intro x _
        have hequiv : ∀ π : Equiv.Perm (Fin n),
            (∑ a : Fin n → ZMod 2, if x + a ∈ permChain n π then 1 else 0) =
              ∑ b : Fin n → ZMod 2, if b ∈ permChain n π then 1 else 0 :=
          fun π ↦ Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
        simp_rw [hequiv]
        rw [Finset.sum_comm]
        simp_rw [← Finset.card_filter]
        exact hsum_y
      rw [Finset.sum_congr rfl hx_eq, Finset.sum_const, smul_eq_mul]
    have hpair_ne : ((Finset.univ : Finset (Fin n → ZMod 2)) ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Fin n)))).Nonempty :=
      ⟨(0, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    by_contra! hcontra
    have hlt_sum :
        ∑ p ∈ (Finset.univ : Finset (Fin n → ZMod 2)) ×ˢ
            (Finset.univ : Finset (Equiv.Perm (Fin n))),
          ((S.image (· + p.1) ∩ permChain n p.2).card : ℝ) <
          ∑ _p ∈ (Finset.univ : Finset (Fin n → ZMod 2)) ×ˢ
            (Finset.univ : Finset (Equiv.Perm (Fin n))), α * (n : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hpair_ne fun p _ ↦
        hcontra p.1 (S.image (· + p.1) ∩ permChain n p.2) Finset.inter_subset_left
          ((isCoordChain_permChain n p.2).mono Finset.inter_subset_right)
    rw [Finset.sum_product, Finset.sum_const, Finset.card_product, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul] at hlt_sum
    have htotal_real :
        (∑ a : Fin n → ZMod 2, ∑ π : Equiv.Perm (Fin n),
          ((S.image (· + a) ∩ permChain n π).card : ℝ)) =
          (S.card : ℝ) * ((n : ℝ) * (n.factorial : ℝ)) := by
      exact_mod_cast htotal
    rw [htotal_real] at hlt_sum
    have hnn_pos : (0 : ℝ) < (n : ℝ) * (n.factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr (Nat.factorial_pos n))
    have hbad : (S.card : ℝ) * ((n : ℝ) * (n.factorial : ℝ)) <
        (α * (2 : ℝ) ^ n) * ((n : ℝ) * (n.factorial : ℝ)) := by
      push_cast at hlt_sum
      linarith
    have hltS : (S.card : ℝ) < α * (2 : ℝ) ^ n := (mul_lt_mul_iff_left₀ hnn_pos).mp hbad
    linarith

/-- **Theorem (`thm:komlos1975linear`)**: restatement of
`Finset.komlos_sulyok_szemeredi_sidon`. -/
theorem thm_komlos1975linear :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ,
      ∃ B ⊆ A, Set.IsAddSidon (B : Set ℕ) ∧ c * Real.sqrt (A.card : ℝ) ≤ (B.card : ℝ) :=
  Finset.komlos_sulyok_szemeredi_sidon

/-- Explicit-constant form of Theorem `thm:large_set_large_rainbow` (`c = 1 / 40`). -/
theorem thm_large_set_large_rainbow_explicit (n : ℕ) {α : ℝ}
    (S : Finset (Fin n → ZMod 2)) (hS : α * (2 : ℝ) ^ n ≤ (S.card : ℝ)) :
    (1 / 40 : ℝ) * Real.sqrt (α * n) ≤ (Finset.maxRainbowCard S : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero]
    exact Nat.cast_nonneg _
  · obtain ⟨a, C, hCS, hC_chain, hC_card⟩ := lem_pigeonhole S hS
    let A := C.image hammingNorm
    have hA_card : A.card = C.card :=
      Finset.card_image_of_injOn (hammingNorm_injOn_of_isCoordChain hC_chain)
    obtain ⟨B, hBA, hBSid, hB_card⟩ := Finset.exists_subset_isAddSidon_card_ge A
    let R := C.filter fun x ↦ hammingNorm x ∈ B
    have hR_rain : Finset.IsRainbow R := isRainbow_of_isCoordChain_isAddSidon hC_chain hBSid
    have hR_img : R.image hammingNorm = B := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, R]
      constructor
      · rintro ⟨x, ⟨_, hxB⟩, rfl⟩
        exact hxB
      · intro hmB
        obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp (hBA hmB)
        exact ⟨x, ⟨hxC, hmB⟩, rfl⟩
    have hR_card : R.card = B.card := by
      rw [← hR_img]
      exact (Finset.card_image_of_injOn
        ((hammingNorm_injOn_of_isCoordChain hC_chain).mono
          (by exact_mod_cast Finset.filter_subset _ C))).symm
    have hR_le : (R.card : ℝ) ≤ (Finset.maxRainbowCard S : ℝ) := by
      rw [← Finset.maxRainbowCard_image_add_right S a]
      exact_mod_cast hR_rain.card_le_maxRainbowCard ((Finset.filter_subset _ C).trans hCS)
    have hsqrt_le : Real.sqrt (α * n) ≤ Real.sqrt (A.card : ℝ) := by
      rw [hA_card]
      exact Real.sqrt_le_sqrt hC_card
    calc
      (1 / 40 : ℝ) * Real.sqrt (α * n) ≤ (1 / 40 : ℝ) * Real.sqrt (A.card : ℝ) := by gcongr
      _ ≤ (B.card : ℝ) := hB_card
      _ = (R.card : ℝ) := by rw [hR_card]
      _ ≤ (Finset.maxRainbowCard S : ℝ) := hR_le

/-- **Theorem (`thm:large_set_large_rainbow`)**: there exists an absolute constant `c > 0` such
that every `S ⊆ Fin n → ZMod 2` of size `|S| ≥ α * 2^n` (`0 ≤ α ≤ 1`) satisfies
`maxRainbowCard S ≥ c * Real.sqrt (α * n)`. -/
theorem thm_large_set_large_rainbow :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (α : ℝ), 0 ≤ α → α ≤ 1 →
      ∀ S : Finset (Fin n → ZMod 2), α * (2 : ℝ) ^ n ≤ (S.card : ℝ) →
        c * Real.sqrt (α * n) ≤ (Finset.maxRainbowCard S : ℝ) :=
  ⟨1 / 40, by norm_num, fun n _ _ _ S hS ↦ thm_large_set_large_rainbow_explicit n S hS⟩

/-- Non-vacuity and sharpness witnesses across Section 4:
1. `gapSet 12` has `#Δ = 3` (`maxRainbowCard = 2`), satisfying the explicit `\sqrt{N}` bounds.
2. `Finset.evenWeightCode 3` has size `4 = (1/2) * 2^3`, satisfying the hypotheses of
   `lem_pigeonhole` and `thm_large_set_large_rainbow_explicit` (`maxRainbowCard = 2`). -/
theorem rainbow_domain_witness :
    ((Finset.hammingDistSet (gapSet 12)).card = 3 ∧
      Finset.maxRainbowCard (gapSet 12) = 2 ∧
      (1 / Real.sqrt 3) * Real.sqrt 12 ≤ ((Finset.hammingDistSet (gapSet 12)).card : ℝ) ∧
      ((Finset.hammingDistSet (gapSet 12)).card : ℝ) ≤ 2 * Real.sqrt 12) ∧
    (((1 / 2 : ℝ) * (2 : ℝ) ^ 3 ≤ ((Finset.evenWeightCode 3).card : ℝ)) ∧
      (∃ a C, C ⊆ (Finset.evenWeightCode 3).image (· + a) ∧
        IsCoordChain C ∧ (1 / 2 : ℝ) * (3 : ℕ) ≤ (C.card : ℝ)) ∧
      (1 / 40 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * 3) ≤
        (Finset.maxRainbowCard (Finset.evenWeightCode 3) : ℝ)) := by
  have h12_card : (Finset.hammingDistSet (gapSet 12)).card = 3 := by
    rw [card_hammingDistSet_gapSet_of_ge_twelve (by omega)]
    have h1 : 2 ≤ Nat.sqrt (12 / 3) := Nat.le_sqrt.mpr (by omega)
    have h2 : Nat.sqrt (12 / 3) < 3 := Nat.sqrt_lt'.mpr (by omega)
    omega
  have h12_rain : Finset.maxRainbowCard (gapSet 12) = 2 := maxRainbowCard_gapSet (by omega)
  have h12_bnds := gapSet_card_hammingDistSet_bounds (by omega : 12 ≤ 12)
  have heven_card : (Finset.evenWeightCode 3).card = 4 := Finset.card_evenWeightCode (by omega)
  have heven_hyp : (1 / 2 : ℝ) * (2 : ℝ) ^ 3 ≤ ((Finset.evenWeightCode 3).card : ℝ) := by
    rw [heven_card]
    norm_num
  have hpig := lem_pigeonhole (Finset.evenWeightCode 3) heven_hyp
  have hrain := thm_large_set_large_rainbow_explicit 3 (Finset.evenWeightCode 3) heven_hyp
  exact ⟨⟨h12_card, h12_rain, h12_bnds.1, h12_bnds.2⟩, ⟨heven_hyp, hpig, hrain⟩⟩

end Papers.arxiv_2510_10869
