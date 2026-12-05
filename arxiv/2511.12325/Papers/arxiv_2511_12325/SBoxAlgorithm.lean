module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Cherkaoui, Indrakshi Dey,
   "Dyadic-Chaotic Lifting S-Boxes for Enhanced Physical-Layer Security within 6G Networks",
   arXiv:2511.12325, https://arxiv.org/abs/2511.12325. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2511_12325.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_12325.Refutations

/-!
# S-Box Generation Algorithm and Cryptographic Metrics (`arXiv:2511.12325`, §§3–4)

This module formalizes Algorithm 1 (`main.tex:172-194`) and the cryptographic S-box evaluation
metrics of Section 4 (`main.tex:216-268`) from Cherkaoui and Dey (`arXiv:2511.12325`), reusing
`Cslib.BitString` and `CslibFrontier.Foundations.BooleanAnalysis.{Fourier,Mobius}`:

## Main definitions

- `Papers.arxiv_2511_12325.windowWord`, `collectDistinctWords`, `generateSBox`: faithful
  formalization of Algorithm 1 (`main.tex:172-192`), collecting distinct dyadically gated `n`-bit
  words from the `β`-expansion and applying an optional post-permutation `π`.
- `Papers.arxiv_2511_12325.walshTransform`, `latEntry`, `linearBias`, `sboxNonlinearity`:
  Walsh–Hadamard transform, Linear Approximation Table (LAT), linear bias, and nonlinearity
  (`main.tex:218, 262`) expressed via `Cslib.BitString.chi` and `Cslib.BitString.parityOn`.
- `Papers.arxiv_2511_12325.ddtEntry`, `diffUniformity`, `diffProb`: Differential Distribution
  Table (DDT), differential uniformity, and differential probability (`main.tex:234`).
- `Papers.arxiv_2511_12325.anfCoeff`, `anfDegree`, `sboxAlgebraicDegree`: Algebraic Normal Form
  (ANF) over `ZMod 2` via `Cslib.BitString.subsetMobius` (`main.tex:266`).

## Main results

- `Papers.arxiv_2511_12325.generateSBox_bijective`: whenever Algorithm 1 succeeds, the resulting
  S-box is a bijection `Fin (2 ^ n) → Fin (2 ^ n)` (`main.tex:176, 194`).
- `Papers.arxiv_2511_12325.generateSBox_multiset_invariant`: the optional post-permutation `π`
  preserves the multiset of S-box outputs (`main.tex:194`).
- `Papers.arxiv_2511_12325.generateSBox_nonempty_witness`: non-vacuity witness demonstrating
  that Algorithm 1 succeeds and produces a `2`-bit bijection (`4` elements) for the irrational
  base `β = 2 + √2 ∈ ℬ`.
- `Papers.arxiv_2511_12325.generateSBox_sqrt_two_none`: for `β = √2` and `n ≥ 2`, Algorithm 1
  always takes the explicit failure branch (`main.tex:186`) for every seed, dyadic set, and budget.
- `Papers.arxiv_2511_12325.latEntry_eq_walshTransform` and `linearBias_eq_abs_latEntry`: exact
  equivalences linking LAT, Walsh–Hadamard transform, and linear bias.
- `Papers.arxiv_2511_12325.sum_ddtEntry_eq`, `even_ddtEntry_of_ne_zero`, and
  `ddtEntry_zero_of_bijective`: structural DDT identities.
- `Papers.arxiv_2511_12325.anf_reconstruction` and `sboxAlgebraicDegree_le_sub_one_of_bijective`:
  ANF reconstruction and the optimal degree upper bound `deg(S) ≤ n - 1` for `n`-bit bijections
  (`n ≥ 2`, giving degree `≤ 7` for `n = 8`, `main.tex:266`).
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2511_12325

/-! ### Part 1: Algorithm 1 — Complete S-Box Generation from `β`-Expansions (`main.tex:172-194`) -/

/-- The `n`-bit sliding window word `y_k = ∑_{j=0}^{n-1} b_{τ+j} 2^j ∈ Fin (2 ^ n)` extracted
at step `τ` in Algorithm 1 (`main.tex:181-182`). -/
noncomputable def windowWord (β : ℝ) (n : ℕ) (x₀ : ℝ) (τ : ℕ) : Fin (2 ^ n) :=
  ⟨bitsToWord n (fun j ↦ binaryDigit β x₀ (τ + j)), bitsToWord_lt n _⟩

/-- Iterative deduplicating collection loop of Algorithm 1 (`main.tex:179-185`): processes orbit
indices `τ = 0, 1, ..., steps - 1` in order, appending `windowWord β n x₀ τ` whenever `|L| < 2^n`,
`T_β^τ(x₀) ∈ C`, and the word has not yet been seen. -/
noncomputable def collectLoop (β x₀ : ℝ) (C : Set ℝ) (n : ℕ) :
    ℕ → List (Fin (2 ^ n)) → List (Fin (2 ^ n))
  | 0, L => L
  | τ + 1, L =>
    let L' := collectLoop β x₀ C n τ L
    if L'.length < 2 ^ n then
      @ite _ ((betaTransform β)^[τ] x₀ ∈ C) (Classical.propDecidable _)
        (let y := windowWord β n x₀ τ
         if y ∈ L' then L' else L' ++ [y])
        L'
    else L'

/-- Distinct `n`-bit words collected by Algorithm 1 within iteration budget `M`
(`main.tex:178-185`). -/
noncomputable def collectDistinctWords (β x₀ : ℝ) (C : Set ℝ) (n M : ℕ) : List (Fin (2 ^ n)) :=
  collectLoop β x₀ C n (M - n) []

/-- **Algorithm 1** (`main.tex:172-192`): returns `some S` with `S(x) = L[π(x)]` when all `2^n`
distinct words are collected within budget `M`, and `none` (explicit failure signal,
`main.tex:186`) otherwise. -/
noncomputable def generateSBox (β x₀ : ℝ) (C : Set ℝ) (n M : ℕ)
    (π : Equiv.Perm (Fin (2 ^ n))) : Option (Fin (2 ^ n) → Fin (2 ^ n)) :=
  let L := collectDistinctWords β x₀ C n M
  if h : L.length = 2 ^ n then
    some fun x ↦ L[(π x).val]'(by omega)
  else
    none

theorem collectLoop_nodup (β x₀ : ℝ) (C : Set ℝ) (n steps : ℕ) {L : List (Fin (2 ^ n))}
    (hL : L.Nodup) : (collectLoop β x₀ C n steps L).Nodup := by
  induction steps with
  | zero => exact hL
  | succ τ ih =>
    unfold collectLoop
    dsimp only
    by_cases hlen : (collectLoop β x₀ C n τ L).length < 2 ^ n
    · simp only [hlen, ↓reduceIte]
      by_cases hmem : (betaTransform β)^[τ] x₀ ∈ C
      · simp only [hmem, ↓reduceIte]
        by_cases hy : windowWord β n x₀ τ ∈ collectLoop β x₀ C n τ L
        · simp only [hy, ↓reduceIte]; exact ih
        · simp only [hy, ↓reduceIte]
          exact List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun a ha b hb ↦ by
            rw [List.mem_singleton.mp hb]; intro heq; exact hy (heq ▸ ha)⟩
      · simp only [hmem, ↓reduceIte]; exact ih
    · simp only [hlen, ↓reduceIte]; exact ih

theorem collectLoop_length_le (β x₀ : ℝ) (C : Set ℝ) (n steps : ℕ) {L : List (Fin (2 ^ n))}
    (hL : L.length ≤ 2 ^ n) : (collectLoop β x₀ C n steps L).length ≤ 2 ^ n := by
  induction steps with
  | zero => exact hL
  | succ τ ih =>
    unfold collectLoop
    dsimp only
    by_cases hlen : (collectLoop β x₀ C n τ L).length < 2 ^ n
    · simp only [hlen, ↓reduceIte]
      by_cases hmem : (betaTransform β)^[τ] x₀ ∈ C
      · simp only [hmem, ↓reduceIte]
        by_cases hy : windowWord β n x₀ τ ∈ collectLoop β x₀ C n τ L
        · simp only [hy, ↓reduceIte]; exact ih
        · simp only [hy, ↓reduceIte, List.length_append, List.length_singleton]; omega
      · simp only [hmem, ↓reduceIte]; exact ih
    · simp only [hlen, ↓reduceIte]; exact ih

theorem collectDistinctWords_nodup (β x₀ : ℝ) (C : Set ℝ) (n M : ℕ) :
    (collectDistinctWords β x₀ C n M).Nodup :=
  collectLoop_nodup β x₀ C n (M - n) List.nodup_nil

theorem collectDistinctWords_length_le (β x₀ : ℝ) (C : Set ℝ) (n M : ℕ) :
    (collectDistinctWords β x₀ C n M).length ≤ 2 ^ n :=
  collectLoop_length_le β x₀ C n (M - n) (Nat.zero_le _)

/-- **Soundness of Algorithm 1** (`main.tex:176, 194`): whenever Algorithm 1 terminates with
`some S`, the resulting S-box `S : Fin (2 ^ n) → Fin (2 ^ n)` is a bijection. -/
theorem generateSBox_bijective {β x₀ : ℝ} {C : Set ℝ} {n M : ℕ}
    {π : Equiv.Perm (Fin (2 ^ n))} {S : Fin (2 ^ n) → Fin (2 ^ n)}
    (hS : generateSBox β x₀ C n M π = some S) : Function.Bijective S := by
  unfold generateSBox at hS
  dsimp only at hS
  by_cases hlen : (collectDistinctWords β x₀ C n M).length = 2 ^ n
  · simp only [hlen, ↓reduceDIte] at hS
    injection hS with hEq
    rw [← hEq]
    have hnodup : (collectDistinctWords β x₀ C n M).Nodup :=
      collectDistinctWords_nodup β x₀ C n M
    have hinj : Function.Injective (fun x : Fin (2 ^ n) ↦
        (collectDistinctWords β x₀ C n M)[(π x).val]'(by omega)) := by
      intro x y hxy
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hxy
      exact π.injective (Fin.ext hidx)
    exact (Finite.injective_iff_bijective).mp hinj
  · simp only [hlen, ↓reduceDIte] at hS
    cases hS

/-- **Post-permutation multiset invariance** (`main.tex:194`): whenever Algorithm 1 succeeds with
any index mixer `π`, the multiset of S-box outputs is identical to the full multiset of
`Fin (2 ^ n)` (independent of `π`). -/
theorem generateSBox_multiset_invariant {β x₀ : ℝ} {C : Set ℝ} {n M : ℕ}
    {π : Equiv.Perm (Fin (2 ^ n))} {S : Fin (2 ^ n) → Fin (2 ^ n)}
    (hS : generateSBox β x₀ C n M π = some S) :
    Finset.univ.val.map S = Finset.univ.val := by
  have hbij := generateSBox_bijective hS
  let e : Equiv.Perm (Fin (2 ^ n)) := Equiv.ofBijective S hbij
  have hmap : Finset.univ.map e.toEmbedding = Finset.univ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  have hval : (Finset.univ.map e.toEmbedding).val = Finset.univ.val := congrArg Finset.val hmap
  rw [Finset.map_val] at hval
  exact hval

/-! ### Reachability of both the success and failure branches of Algorithm 1 -/

private lemma mem_collectLoop_elim {β x₀ : ℝ} {C : Set ℝ} {n steps : ℕ}
    {L : List (Fin (2 ^ n))} {y : Fin (2 ^ n)}
    (hy : y ∈ collectLoop β x₀ C n steps L) :
    y ∈ L ∨ ∃ τ < steps, y = windowWord β n x₀ τ := by
  induction steps with
  | zero => exact Or.inl hy
  | succ τ ih =>
    unfold collectLoop at hy
    dsimp only at hy
    by_cases hlen : (collectLoop β x₀ C n τ L).length < 2 ^ n
    · simp only [hlen, ↓reduceIte] at hy
      by_cases hmem : (betaTransform β)^[τ] x₀ ∈ C
      · simp only [hmem, ↓reduceIte] at hy
        by_cases hyin : windowWord β n x₀ τ ∈ collectLoop β x₀ C n τ L
        · simp only [hyin, ↓reduceIte] at hy
          rcases ih hy with hL | ⟨t, ht, hEq⟩
          · exact Or.inl hL
          · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hEq⟩
        · simp only [hyin, ↓reduceIte] at hy
          rcases List.mem_append.mp hy with hy' | hsing
          · rcases ih hy' with hL | ⟨t, ht, hEq⟩
            · exact Or.inl hL
            · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hEq⟩
          · exact Or.inr ⟨τ, Nat.lt_succ_self τ, List.mem_singleton.mp hsing⟩
      · simp only [hmem, ↓reduceIte] at hy
        rcases ih hy with hL | ⟨t, ht, hEq⟩
        · exact Or.inl hL
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hEq⟩
    · simp only [hlen, ↓reduceIte] at hy
      rcases ih hy with hL | ⟨t, ht, hEq⟩
      · exact Or.inl hL
      · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hEq⟩

/-- Failure-branch reachability (`main.tex:186`): for `β = √2` and `n ≥ 2`, Algorithm 1 returns
`none` for *every* seed `x₀ ∈ [0, 1)`, dyadic set `C`, budget `M`, and permutation `π`, because
the all-ones word `2 ^ n - 1` can never occur in the `√2`-expansion. -/
theorem generateSBox_sqrt_two_none {n : ℕ} (hn : 2 ≤ n) {x₀ : ℝ} (hx₀ : x₀ ∈ seedSpace)
    (C : Set ℝ) (M : ℕ) (π : Equiv.Perm (Fin (2 ^ n))) :
    generateSBox (Real.sqrt 2) x₀ C n M π = none := by
  unfold generateSBox
  dsimp only
  split_ifs with hlen
  · exfalso
    have hpow_pos : 0 < 2 ^ n := by positivity
    let w : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt hpow_pos zero_lt_one⟩
    have hnodup := collectDistinctWords_nodup (Real.sqrt 2) x₀ C n M
    have hfinset_eq : (collectDistinctWords (Real.sqrt 2) x₀ C n M).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnodup, hlen, Fintype.card_fin]
    have hw_mem : w ∈ collectDistinctWords (Real.sqrt 2) x₀ C n M := by
      rw [← List.mem_toFinset, hfinset_eq]
      exact Finset.mem_univ w
    rcases mem_collectLoop_elim hw_mem with hnil | ⟨τ, _, hw_eq⟩
    · cases hnil
    · have hval : bitsToWord n (fun j ↦ binaryDigit (Real.sqrt 2) x₀ (τ + j)) = 2 ^ n - 1 := by
        have := congrArg Fin.val hw_eq
        simpa [windowWord, w] using this.symm
      have hall := (bitsToWord_eq_sub_one_iff
        (fun j _ ↦ binaryDigit_lt_two (Real.sqrt 2) x₀ (τ + j))).mp hval
      have hb0 : binaryDigit (Real.sqrt 2) x₀ τ = 1 := by simpa using hall 0 (by omega)
      have hb1 : binaryDigit (Real.sqrt 2) x₀ (τ + 1) = 1 := hall 1 (by omega)
      exact sqrt_two_no_adjacent_ones hx₀ τ ⟨hb0, hb1⟩
  · rfl

/-- Non-vacuity witness for Algorithm 1: for the irrational base `β = 2 + √2 ∈ ℬ`, seed
`x₀ = 2 / β^3 + 2 / β^4 ∈ [0, 1)`, dyadic set `C = [0, 1)`, word size `n = 2`, and budget `M = 6`,
Algorithm 1 succeeds and outputs a `2`-bit bijection `Fin 4 → Fin 4` for any mixer `π`. -/
theorem generateSBox_nonempty_witness (π : Equiv.Perm (Fin (2 ^ 2))) :
    ∃ β ∈ betaParamSpace, ∃ x₀ ∈ seedSpace, ∃ C : Set ℝ, IsDyadicConvexSet C ∧
      ∃ S : Fin (2 ^ 2) → Fin (2 ^ 2),
        generateSBox β x₀ C 2 6 π = some S ∧ Function.Bijective S := by
  classical
  set β : ℝ := 2 + Real.sqrt 2
  have hβ_irr : Irrational β := by
    have h := irrational_sqrt_two.ratCast_add (2 : ℚ)
    simpa [β, add_comm] using h
  have hβ_gt3 : 3 < β := by dsimp only [β]; linarith [one_lt_sqrt_two]
  have hβ_lt4 : β < 4 := by dsimp only [β]; linarith [sqrt_two_lt_two]
  have hβ_gt1 : 1 < β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_mem : β ∈ betaParamSpace := mem_betaParamSpace.mpr ⟨hβ_irr, hβ_gt1⟩
  have hflβ : ⌊β⌋₊ = 3 := by
    rw [Nat.floor_eq_iff hβ_pos.le]
    norm_num
    exact ⟨hβ_gt3.le, hβ_lt4⟩
  set x₀ : ℝ := 2 / β ^ 3 + 2 / β ^ 4
  have hx₀_nonneg : 0 ≤ x₀ := by dsimp only [x₀]; positivity
  have hβ2 : (9 : ℝ) < β ^ 2 := by nlinarith
  have hβ3 : (27 : ℝ) < β ^ 3 := by nlinarith
  have hβ4 : (81 : ℝ) < β ^ 4 := by nlinarith
  have hx₀_lt1 : x₀ < 1 := by
    dsimp only [x₀]
    have h1 : 2 / β ^ 3 < 2 / 27 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hβ3
    have h2 : 2 / β ^ 4 < 2 / 81 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hβ4
    linarith
  have hx₀_mem : x₀ ∈ seedSpace := mem_seedSpace.mpr ⟨hx₀_nonneg, hx₀_lt1⟩
  -- Compute the first 5 orbit points and digits of `x₀` exactly.
  have hmul0 : β * x₀ = 2 / β ^ 2 + 2 / β ^ 3 := by
    dsimp only [x₀]; field_simp [hβ_pos.ne']
  have hmul0_lt1 : β * x₀ < 1 := by
    rw [hmul0]
    have ha : 2 / β ^ 2 < 2 / 9 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hβ2
    have hb : 2 / β ^ 3 < 2 / 27 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hβ3
    linarith
  have hT1 : (betaTransform β)^[1] x₀ = 2 / β ^ 2 + 2 / β ^ 3 := by
    rw [Function.iterate_one, betaTransform_eq_mul_of_lt_one (by positivity) hmul0_lt1, hmul0]
  have hd0 : betaDigit β x₀ 0 = 0 := by
    rw [betaDigit_zero, Nat.floor_eq_zero]
    exact hmul0_lt1
  have hmul1 : β * (betaTransform β)^[1] x₀ = 2 / β + 2 / β ^ 2 := by
    rw [hT1]; field_simp [hβ_pos.ne']
  have hmul1_lt1 : β * (betaTransform β)^[1] x₀ < 1 := by
    rw [hmul1]
    have ha : 2 / β < 2 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hβ_gt3
    have hb : 2 / β ^ 2 < 2 / 9 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hβ2
    linarith
  have hT2 : (betaTransform β)^[2] x₀ = 2 / β + 2 / β ^ 2 := by
    have hnonneg1 : 0 ≤ β * (betaTransform β)^[1] x₀ :=
      mul_nonneg hβ_pos.le (betaTransform_iterate_nonneg β hx₀_mem 1)
    rw [Function.iterate_succ_apply', betaTransform_eq_mul_of_lt_one hnonneg1 hmul1_lt1, hmul1]
  have hd1 : betaDigit β x₀ 1 = 0 := by
    rw [betaDigit_eq_iff hβ_pos hx₀_mem 1 0]
    exact ⟨by simpa using betaTransform_iterate_nonneg β hx₀_mem 1, by
      rw [Nat.cast_zero, zero_add, lt_div_iff₀ hβ_pos]; linarith⟩
  have hmul2 : β * (betaTransform β)^[2] x₀ = 2 + 2 / β := by
    rw [hT2]; field_simp [hβ_pos.ne']
  have h2divβ_lt1 : 2 / β < 1 := (div_lt_one hβ_pos).mpr (by linarith)
  have hd2 : betaDigit β x₀ 2 = 2 := by
    rw [betaDigit_eq_iff hβ_pos hx₀_mem 2 2, div_le_iff₀' hβ_pos, lt_div_iff₀' hβ_pos, hmul2]
    norm_num
    exact ⟨by positivity, by linarith [h2divβ_lt1]⟩
  have hT3 : (betaTransform β)^[3] x₀ = 2 / β := by
    rw [betaTransform_iterate_succ_eq hβ_pos.le hx₀_mem 2, hmul2, hd2]
    norm_num
  have hmul3 : β * (betaTransform β)^[3] x₀ = 2 := by
    rw [hT3]; field_simp [hβ_pos.ne']
  have hd3 : betaDigit β x₀ 3 = 2 := by
    rw [betaDigit_eq_iff hβ_pos hx₀_mem 3 2, div_le_iff₀' hβ_pos, lt_div_iff₀' hβ_pos, hmul3]
    norm_num
  have hT4 : (betaTransform β)^[4] x₀ = 0 := by
    rw [betaTransform_iterate_succ_eq hβ_pos.le hx₀_mem 3, hmul3, hd3]
    norm_num
  have hd4 : betaDigit β x₀ 4 = 0 := by
    rw [betaDigit_eq_iff hβ_pos hx₀_mem 4 0]
    rw [hT4]
    exact ⟨by norm_num, by positivity⟩
  -- Thresholded binary digits: `b = (0, 0, 1, 1, 0)`.
  have hb0 : binaryDigit β x₀ 0 = 0 := by
    rw [binaryDigit_eq_zero_iff, hd0, hflβ]; norm_num
  have hb1 : binaryDigit β x₀ 1 = 0 := by
    rw [binaryDigit_eq_zero_iff, hd1, hflβ]; norm_num
  have hb2 : binaryDigit β x₀ 2 = 1 := by
    rw [binaryDigit_eq_one_iff, hd2, hflβ]; norm_num
  have hb3 : binaryDigit β x₀ 3 = 1 := by
    rw [binaryDigit_eq_one_iff, hd3, hflβ]; norm_num
  have hb4 : binaryDigit β x₀ 4 = 0 := by
    rw [binaryDigit_eq_zero_iff, hd4, hflβ]; norm_num
  -- Evaluate the four consecutive 2-bit windows.
  have hw0 : windowWord β 2 x₀ 0 = ⟨0, by decide⟩ := by
    apply Fin.ext
    change bitsToWord 2 (fun j ↦ binaryDigit β x₀ (0 + j)) = 0
    rw [bitsToWord_eq_sum_of_lt_two (fun j _ ↦ binaryDigit_lt_two β x₀ _)]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hw1 : windowWord β 2 x₀ 1 = ⟨2, by decide⟩ := by
    apply Fin.ext
    change bitsToWord 2 (fun j ↦ binaryDigit β x₀ (1 + j)) = 2
    rw [bitsToWord_eq_sum_of_lt_two (fun j _ ↦ binaryDigit_lt_two β x₀ _)]
    simp [Finset.sum_range_succ, hb1, hb2]
  have hw2 : windowWord β 2 x₀ 2 = ⟨3, by decide⟩ := by
    apply Fin.ext
    change bitsToWord 2 (fun j ↦ binaryDigit β x₀ (2 + j)) = 3
    rw [bitsToWord_eq_sum_of_lt_two (fun j _ ↦ binaryDigit_lt_two β x₀ _)]
    simp [Finset.sum_range_succ, hb2, hb3]
  have hw3 : windowWord β 2 x₀ 3 = ⟨1, by decide⟩ := by
    apply Fin.ext
    change bitsToWord 2 (fun j ↦ binaryDigit β x₀ (3 + j)) = 1
    rw [bitsToWord_eq_sum_of_lt_two (fun j _ ↦ binaryDigit_lt_two β x₀ _)]
    simp [Finset.sum_range_succ, hb3, hb4]
  -- Evaluate `collectDistinctWords β x₀ seedSpace 2 6` step-by-step.
  have hcol : collectDistinctWords β x₀ seedSpace 2 6 =
      [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] := by
    have hm0 : (betaTransform β)^[0] x₀ ∈ seedSpace := hx₀_mem
    have hm1 : (betaTransform β)^[1] x₀ ∈ seedSpace :=
      betaTransform_iterate_mem_seedSpace β hx₀_mem 1
    have hm2 : (betaTransform β)^[2] x₀ ∈ seedSpace :=
      betaTransform_iterate_mem_seedSpace β hx₀_mem 2
    have hm3 : (betaTransform β)^[3] x₀ ∈ seedSpace :=
      betaTransform_iterate_mem_seedSpace β hx₀_mem 3
    have hstep1 : collectLoop β x₀ seedSpace 2 1 [] = [⟨0, by decide⟩] := by
      unfold collectLoop
      simp only [collectLoop, List.length_nil, Nat.reducePow, Nat.zero_lt_succ, hm0, hw0,
        List.not_mem_nil, List.nil_append, ↓reduceIte]
    have hstep2 : collectLoop β x₀ seedSpace 2 2 [] = [⟨0, by decide⟩, ⟨2, by decide⟩] := by
      conv_lhs => unfold collectLoop
      rw [hstep1]
      simp only [List.length_cons, List.length_nil, Nat.reducePow, hm1, hw1, ↓reduceIte]
      decide
    have hstep3 : collectLoop β x₀ seedSpace 2 3 [] =
        [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by
      conv_lhs => unfold collectLoop
      rw [hstep2]
      simp only [List.length_cons, List.length_nil, Nat.reducePow, hm2, hw2, ↓reduceIte]
      decide
    have hstep4 : collectLoop β x₀ seedSpace 2 4 [] =
        [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] := by
      conv_lhs => unfold collectLoop
      rw [hstep3]
      simp only [List.length_cons, List.length_nil, Nat.reducePow, hm3, hw3, ↓reduceIte]
      decide
    exact hstep4
  have hlen : (collectDistinctWords β x₀ seedSpace 2 6).length = 2 ^ 2 := by
    rw [hcol]; decide
  refine ⟨β, hβ_mem, x₀, hx₀_mem, seedSpace, isDyadicConvexSet_seedSpace, ?_⟩
  refine ⟨fun x ↦ (collectDistinctWords β x₀ seedSpace 2 6)[(π x).val]'(by omega), ?_, ?_⟩
  · unfold generateSBox
    simp only [hlen, ↓reduceDIte]
  · refine generateSBox_bijective (β := β) (x₀ := x₀) (C := seedSpace) (n := 2) (M := 6) (π := π) ?_
    unfold generateSBox
    simp only [hlen, ↓reduceDIte]

/-! ### Part 2: Cryptographic S-Box Evaluation Metrics (`main.tex:216-268`) -/

/-- Support set `{i : Fin n | a i = true}` of a bitstring mask `a : Cslib.BitString n`. -/
def maskSet {n : ℕ} (a : Cslib.BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i = true

/-- Binary inner product `a · x = ⨁_{i=0}^{n-1} a_i x_i` over `𝔽_2` (`main.tex:218, 262`),
expressed via `Cslib.parityOn`. -/
def bitDot {n : ℕ} (a x : Cslib.BitString n) : Bool :=
  Cslib.parityOn (maskSet a) x

/-- Walsh–Hadamard transform `W_S(a, b) = ∑_{x ∈ 𝔽_2^n} (-1)^{a·x ⊕ b·S(x)}` (`main.tex:218`),
expressed via `Cslib.BitString.chi`. -/
def walshTransform {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    (a b : Cslib.BitString n) : ℤ :=
  ∑ x : Cslib.BitString n,
    Cslib.BitString.chi ℤ (maskSet a) x * Cslib.BitString.chi ℤ (maskSet b) (S x)

/-- Linear Approximation Table entry `LAT(a, b) = #{x : a·x = b·S(x)} - #{x : a·x ≠ b·S(x)}`
(`main.tex:262`). -/
def latEntry {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    (a b : Cslib.BitString n) : ℤ :=
  ((Finset.univ.filter fun x ↦ bitDot a x = bitDot b (S x)).card : ℤ) -
    ((Finset.univ.filter fun x ↦ bitDot a x ≠ bitDot b (S x)).card : ℤ)

/-- Linear approximation bias `ε(a, b) = |Pr[a·x = b·S(x)] - 1/2|` (`main.tex:262`). -/
noncomputable def linearBias {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    (a b : Cslib.BitString n) : ℝ :=
  |((Finset.univ.filter fun x ↦ bitDot a x = bitDot b (S x)).card : ℝ) / ((2 : ℝ) ^ n) - 1 / 2|

/-- Vectorial Boolean nonlinearity `NL(S) = 2^{n-1} - (1/2) max_{b ≠ 0, a} |W_S(a, b)|`
(`main.tex:218`). -/
noncomputable def sboxNonlinearity {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n) : ℝ :=
  (2 : ℝ) ^ (n - 1) -
    (((Finset.univ.filter fun p : Cslib.BitString n × Cslib.BitString n ↦ p.2 ≠ 0).sup
      (fun p ↦ (walshTransform S p.1 p.2).natAbs) : ℕ) : ℝ) / 2

/-- Differential Distribution Table entry `DDT_S(Δx, Δy) = #{x : S(x) ⊕ S(x ⊕ Δx) = Δy}`
(`main.tex:234`). -/
def ddtEntry {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    (dx dy : Cslib.BitString n) : ℕ :=
  (Finset.univ.filter fun x : Cslib.BitString n ↦ S x + S (x + dx) = dy).card

/-- Differential uniformity `δ(S) = max_{Δx ≠ 0, Δy} DDT_S(Δx, Δy)` (`main.tex:234`). -/
def diffUniformity {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n) : ℕ :=
  (Finset.univ.filter fun p : Cslib.BitString n × Cslib.BitString n ↦ p.1 ≠ 0).sup
    fun p ↦ ddtEntry S p.1 p.2

/-- Differential probability `DP(Δx → Δy) = DDT_S(Δx, Δy) / 2^n` (`main.tex:234`). -/
noncomputable def diffProb {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    (dx dy : Cslib.BitString n) : ℝ :=
  (ddtEntry S dx dy : ℝ) / ((2 : ℝ) ^ n)

/-- The `i`-th coordinate Boolean function `S_i : 𝔽_2^n → 𝔽_2` (`main.tex:266`). -/
def coordFunc {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n) (i : Fin n)
    (x : Cslib.BitString n) : ZMod 2 :=
  if S x i then 1 else 0

/-- Algebraic Normal Form (ANF) coefficient `a_I ∈ 𝔽_2` of a Boolean function `f : 𝔽_2^n → 𝔽_2`
at monomial `I ⊆ Fin n`, via `Cslib.BitString.subsetMobius` (`main.tex:266`). -/
def anfCoeff {n : ℕ} (f : Cslib.BitString n → ZMod 2) (I : Finset (Fin n)) : ZMod 2 :=
  Cslib.BitString.subsetMobius (fun T ↦ f fun i ↦ decide (i ∈ T)) I

/-- Algebraic degree `deg(f) = max { |I| : a_I ≠ 0 }` of a Boolean function (`main.tex:266`). -/
def anfDegree {n : ℕ} (f : Cslib.BitString n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun I : Finset (Fin n) ↦ anfCoeff f I ≠ 0).sup Finset.card

/-- Algebraic degree `deg(S) = max_{0 ≤ i < n} deg(S_i)` of an `n`-bit S-box (`main.tex:266`). -/
def sboxAlgebraicDegree {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ anfDegree (coordFunc S i)

/-! ### Exact identities for LAT, Walsh–Hadamard, DDT, and ANF degree -/

/-- Exact equality `LAT(a, b) = W_S(a, b)` between the Linear Approximation Table and the
Walsh–Hadamard transform (`main.tex:218, 262`). -/
theorem latEntry_eq_walshTransform {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    (a b : Cslib.BitString n) : latEntry S a b = walshTransform S a b := by
  unfold latEntry walshTransform
  have hterm : ∀ x : Cslib.BitString n,
      Cslib.BitString.chi ℤ (maskSet a) x * Cslib.BitString.chi ℤ (maskSet b) (S x) =
        if bitDot a x = bitDot b (S x) then (1 : ℤ) else (-1 : ℤ) := by
    intro x
    rw [Cslib.BitString.chi_eq_neg_one_pow_parityOn, Cslib.BitString.chi_eq_neg_one_pow_parityOn]
    change (-1 : ℤ) ^ (bitDot a x).toNat * (-1 : ℤ) ^ (bitDot b (S x)).toNat = _
    cases bitDot a x <;> cases bitDot b (S x) <;> decide
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    mul_neg_one, ← sub_eq_add_neg]

/-- Exact relation `ε(a, b) = |LAT(a, b)| / 2^{n+1}` (`main.tex:262`). -/
theorem linearBias_eq_abs_latEntry {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    (a b : Cslib.BitString n) :
    linearBias S a b = |(latEntry S a b : ℝ)| / ((2 : ℝ) ^ (n + 1)) := by
  unfold linearBias latEntry
  set k : ℕ := (Finset.univ.filter fun x : Cslib.BitString n ↦ bitDot a x = bitDot b (S x)).card
  set m : ℕ := (Finset.univ.filter fun x : Cslib.BitString n ↦ bitDot a x ≠ bitDot b (S x)).card
  have hsum : k + m = 2 ^ n := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Cslib.BitString n))) (p := fun x ↦ bitDot a x = bitDot b (S x))
    simpa [k, m, Fintype.card_bool, Fintype.card_fin] using hcard
  have hsumR : (k : ℝ) + (m : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hsum
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have heq : (k : ℝ) / (2 : ℝ) ^ n - 1 / 2 = ((k : ℝ) - (m : ℝ)) / (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    field_simp [hpow.ne']
    linarith
  push_cast
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))]

/-- Every row of the Differential Distribution Table sums to `2 ^ n` (so the average DDT entry
is `1`, `main.tex:234`). -/
theorem sum_ddtEntry_eq {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    (dx : Cslib.BitString n) :
    ∑ dy : Cslib.BitString n, ddtEntry S dx dy = 2 ^ n := by
  unfold ddtEntry
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : Cslib.BitString n ↦ S x + S (x + dx))
    (fun _ _ ↦ Finset.mem_univ _)]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Any finite set equipped with a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fpf_invol {α : Type*} (T : Finset α)
    (f : α → α) (hmem : ∀ x ∈ T, f x ∈ T) (hne : ∀ x ∈ T, f x ≠ x)
    (hinv : ∀ x ∈ T, f (f x) = x) : Even T.card := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | ind m ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hn]; simp
    · let T' : Finset α := (T.erase x).erase (f x)
      have hfx : f x ∈ T.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
      have hcard' : T'.card + 2 = m := by
        have h1 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
        have h2 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hfx
        omega
      have hT'_sub : T' ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hev' : Even T'.card := by
        refine ih T'.card (by omega) T' ?_ ?_ ?_ rfl
        · intro y hy
          have hyT : y ∈ T := hT'_sub hy
          have hy_ne_fx : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy_ne_x : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyT⟩⟩
          · intro hEq; exact hy_ne_x (by rw [← hinv y hyT, hEq, hinv x hx])
          · intro hEq; exact hy_ne_fx (by rw [← hinv y hyT, hEq])
        · intro y hy; exact hne y (hT'_sub hy)
        · intro y hy; exact hinv y (hT'_sub hy)
      rcases hev' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

/-- For every nonzero input difference `Δx ≠ 0`, every DDT entry `DDT_S(Δx, Δy)` is even, since
`x ↦ x ⊕ Δx` is a fixed-point-free involution on the solution set. -/
theorem even_ddtEntry_of_ne_zero {n : ℕ} (S : Cslib.BitString n → Cslib.BitString n)
    {dx : Cslib.BitString n} (hdx : dx ≠ 0) (dy : Cslib.BitString n) :
    Even (ddtEntry S dx dy) := by
  unfold ddtEntry
  let T : Finset (Cslib.BitString n) := Finset.univ.filter fun x ↦ S x + S (x + dx) = dy
  have hadd_self : ∀ y : Cslib.BitString n, y + y = 0 := fun y ↦ by
    ext i; simp [Pi.add_apply, Bool.add_eq_xor, Bool.zero_eq_false]
  have hadd_cancel : ∀ x : Cslib.BitString n, x + dx + dx = x := fun x ↦ by
    rw [add_assoc, hadd_self, add_zero]
  have hinv_mem : ∀ x ∈ T, x + dx ∈ T := by
    intro x hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hadd_cancel, add_comm]
    exact hx
  have hne : ∀ x ∈ T, x + dx ≠ x := by
    intro x _ heq
    apply hdx
    have h1 := congrArg (x + ·) heq
    rw [← add_assoc, hadd_self, zero_add] at h1
    exact h1
  exact even_card_of_fpf_invol T (· + dx) hinv_mem hne (fun x _ ↦ hadd_cancel x)

/-- For any bijective S-box `S` and nonzero input difference `Δx ≠ 0`, `DDT_S(Δx, 0) = 0`. -/
theorem ddtEntry_zero_of_bijective {n : ℕ} {S : Cslib.BitString n → Cslib.BitString n}
    (hS : Function.Bijective S) {dx : Cslib.BitString n} (hdx : dx ≠ 0) :
    ddtEntry S dx 0 = 0 := by
  unfold ddtEntry
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ heq
  have hadd_self : ∀ y : Cslib.BitString n, y + y = 0 := fun y ↦ by
    ext i; simp [Pi.add_apply, Bool.add_eq_xor, Bool.zero_eq_false]
  have hSeq : S x = S (x + dx) := by
    have h1 := congrArg (S x + ·) heq
    rw [← add_assoc, hadd_self, zero_add, add_zero] at h1
    exact h1.symm
  have hxeq := hS.injective hSeq
  have hdx0 : dx = 0 := by
    have h1 := congrArg (x + ·) hxeq
    rw [← add_assoc, hadd_self, zero_add] at h1
    exact h1.symm
  exact hdx hdx0

/-- **Algebraic Normal Form reconstruction** (`main.tex:266`): every Boolean function
`f : 𝔽_2^n → 𝔽_2` equals the `𝔽_2`-sum of its ANF monomials, directly via
`Cslib.BitString.eq_sum_subsetMobius_smul_monomial`. -/
theorem anf_reconstruction {n : ℕ} (f : Cslib.BitString n → ZMod 2) :
    f = ∑ I : Finset (Fin n), anfCoeff f I • Cslib.BitString.monomial (ZMod 2) I :=
  Cslib.BitString.eq_sum_subsetMobius_smul_monomial f

/-- **Optimal algebraic degree bound** (`main.tex:266`): for `n ≥ 2`, every bijective `n`-bit
S-box `S : 𝔽_2^n → 𝔽_2^n` has algebraic degree at most `n - 1` (e.g. `≤ 7` for `n = 8`). -/
theorem sboxAlgebraicDegree_le_sub_one_of_bijective {n : ℕ} (hn : 2 ≤ n)
    {S : Cslib.BitString n → Cslib.BitString n} (hS : Function.Bijective S) :
    sboxAlgebraicDegree S ≤ n - 1 := by
  unfold sboxAlgebraicDegree
  refine Finset.sup_le fun i _ ↦ ?_
  unfold anfDegree
  refine Finset.sup_le fun I hI ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
  -- Show `I ≠ Finset.univ`, so `I.card < n`, hence `I.card ≤ n - 1`.
  have hIne : I ≠ Finset.univ := by
    intro hIuniv
    subst hIuniv
    apply hI
    -- Compute `anfCoeff (coordFunc S i) univ = ∑ x, coordFunc S i x = 2^(n-1) = 0` in `ZMod 2`.
    have hcoeff : anfCoeff (coordFunc S i) Finset.univ =
        ∑ x : Cslib.BitString n, coordFunc S i x := by
      unfold anfCoeff Cslib.BitString.subsetMobius
      have hneg1 : ∀ m : ℕ, (-1 : ℤ) ^ m • (1 : ZMod 2) = 1 := fun m ↦ by
        have h2 : (-1 : ZMod 2) = 1 := by decide
        rw [zsmul_eq_mul, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one, h2, one_pow]
      have hterm : ∀ T : Finset (Fin n),
          (-1 : ℤ) ^ (#(Finset.univ : Finset (Fin n)) - #T) •
            coordFunc S i (fun j ↦ decide (j ∈ T)) =
          coordFunc S i (fun j ↦ decide (j ∈ T)) := by
        intro T
        have h2 : (-1 : ZMod 2) = 1 := by decide
        rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, h2, one_pow, one_mul]
      rw [Finset.powerset_univ]
      simp_rw [hterm]
      let e : Finset (Fin n) ≃ Cslib.BitString n :=
        { toFun := fun T j ↦ decide (j ∈ T)
          invFun := fun x ↦ Finset.univ.filter fun j ↦ x j = true
          left_inv := fun T ↦ by ext j; simp
          right_inv := fun x ↦ by funext j; simp }
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hcoeff]
    -- Reindex by the bijection `S`.
    let eS : Equiv.Perm (Cslib.BitString n) := Equiv.ofBijective S hS
    have hsum_eq : (∑ x : Cslib.BitString n, coordFunc S i x) =
        ∑ y : Cslib.BitString n, (if y i then (1 : ZMod 2) else 0) :=
      Fintype.sum_equiv eS _ _ (fun _ ↦ rfl)
    rw [hsum_eq, Finset.sum_boole]
    -- The number of `y : Fin n → Bool` with `y i = true` is `2 ^ (n - 1)`, which is even.
    have hcard_half : 2 * (Finset.univ.filter fun y : Cslib.BitString n ↦ y i = true).card =
        2 ^ n := by
      let flip : Cslib.BitString n → Cslib.BitString n :=
        fun y j ↦ if j = i then !y j else y j
      have hbij : (Finset.univ.filter fun y : Cslib.BitString n ↦ y i = false).card =
          (Finset.univ.filter fun y : Cslib.BitString n ↦ y i = true).card := by
        refine Finset.card_bij (fun y _ ↦ flip y) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          simp [flip, hy]
        · intro y₁ _ y₂ _ hEq
          funext j
          have hj := congrFun hEq j
          by_cases hji : j = i
          · subst hji; simpa [flip] using hj
          · simpa [flip, hji] using hj
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨flip y, ?_, ?_⟩
          · simp [flip, hy]
          · funext j; by_cases hji : j = i <;> simp [flip, hji]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Cslib.BitString n))) (p := fun y ↦ y i = true)
      have hneg : (Finset.univ.filter fun y : Cslib.BitString n ↦ ¬ y i = true) =
          Finset.univ.filter fun y : Cslib.BitString n ↦ y i = false := by
        ext y; simp
      rw [hneg, hbij] at htot
      have hcard_all : (Finset.univ : Finset (Cslib.BitString n)).card = 2 ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      omega
    have heven : Even (Finset.univ.filter fun y : Cslib.BitString n ↦ y i = true).card := by
      have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
        have : n = (n - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      refine ⟨2 ^ (n - 2), ?_⟩
      omega
    rcases heven with ⟨r, hr⟩
    rw [hr, Nat.cast_add]
    exact CharTwo.add_self_eq_zero (r : ZMod 2)
  have hlt : I.card < n := by
    have hss : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hIne
    have hcard := Finset.card_lt_card hss
    simpa [Finset.card_univ, Fintype.card_fin] using hcard
  omega

end Papers.arxiv_2511_12325
