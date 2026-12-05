module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, Michael Lucas, Steven J.
   Miller, Iana Vranesko, Ren Watson, Cameron White, "The Ordered Zeckendorf Game",
   arXiv:2508.20222, https://arxiv.org/abs/2508.20222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2508_20222.HigherRepetitions
public import Papers.arxiv_2508_20222.UpperBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.Additive.FibonacciPartition.Asymptotics

/-!
# The Ordered Zeckendorf Game: Lower Bound and Asymptotic Characterization

This module formalizes the logarithmic lower bound on the Long Game Strategy (LGS) play length
and the resulting asymptotic characterization of the maximal game length $M(n)$ for
Bortnovskyi, Lucas, Miller, Vranesko, Watson, and White (*The Ordered Zeckendorf Game*,
`arXiv:2508.20222`, Sections 1.2 and 3).

## Main declarations

- `Papers.arxiv_2508_20222.lgsHigherBound`, `higherTermMaxCount`,
  `length_higherTerms_le`, `higherTermMaxCount_cast_le_log`,
  `higherTermMaxCount_cast_le_lgsHigherBound`: upper bound on the number of higher-index terms
  (`i ≥ 3`) at every reachable normalized LGS state.
- `Papers.arxiv_2508_20222.lgsPlay_replicate_one_two`, `lgsPlay_phaseOne`,
  `isNormalizedLGSState_phaseOneTarget`: Phase 1 reduction of `(F_1, ..., F_1)` to
  `(F_1^{n mod 2}, F_2^{⌊n/2⌋})` in `⌊n/2⌋ * (n - ⌊n/2⌋)` moves.
- `Papers.arxiv_2508_20222.lgs_half_round_zero_to_one`, `lgs_half_round_one_to_zero`,
  `lgs_reduce_length_step`, `lgsLength_ge_phaseOne_add_sum`: Phase 2 length-reduction rounds
  from `⌊n/2⌋` down to `higherTermMaxCount n + 5`.
- `Papers.arxiv_2508_20222.lgsLength_ge_real_sub_log`, `lower_bound_termination`: explicit
  and little-$o$ lower bounds on `lgsLength n` (`n^2 / 2 - n * log_φ n + o(n * log_φ n)`).
- `Papers.arxiv_2508_20222.maxGameLength_asymp`, `maxGameLength_sub_half_sq_isTheta`:
  asymptotic equivalence `M(n) ~ n^2 / 2` and sharp second-order rate
  `n^2 / 2 - M(n) = Θ(n * log_φ n)`.

## Source correspondence

- `finilized.tex` (up to `\end{document}` at line 602):
  - Definition (`\label{def:c_n}`, line 371): `lgsHigherBound`, `higherTermMaxCount`,
    `length_higherTerms_le`, `higherTermMaxCount_cast_le_log`,
    `higherTermMaxCount_cast_le_lgsHigherBound`.
  - Theorem (`\label{thm:lower-bound-termination}`, lines 257-264, proof lines 368-462):
    `lgsPlay_replicate_one_two`, `lgsPlay_phaseOne`, `lgs_half_round_zero_to_one`,
    `lgs_half_round_one_to_zero`, `lgs_reduce_length_step`, `lgsLength_ge_phaseOne_add_sum`,
    `lgsLength_ge_real_sub_log`, `lower_bound_termination`.
  - Corollary (`\label{cor:bound-termination}`, lines 277-287): `maxGameLength_asymp`,
    `maxGameLength_sub_half_sq_isTheta`.

## Formalization Notes

In `finilized.tex` (`arXiv:2508.20222`), the proof of Theorem 1.10 contains three minor
arithmetic slips:
1. Line 370 swaps the parity expressions $n^2/4$ and $(n^2-1)/4$ for the Phase 1 move count
   $\sum_{j=0}^{\lfloor(n-2)/2\rfloor}(n-2j-1) = \lfloor n/2\rfloor(n-\lfloor n/2\rfloor)$.
2. Line 372 states $k - c_n - 1$ rather than $k - c_n$ for the minimum count of $F_2$ terms in
   a normalized $k$-tuple with no $F_1$ terms, leading to $k - c_n - 2$ and $k - c_n - 3$ in
   Tables 2 and 4 and $2k - 2c_n - 5$ per length-reduction round; the exact count gives
   $k - c_n - 1$ per half-round and $2k - 2c_n - 2 \ge 2k - 2c_n - 5$ per full round.
3. Line 457 writes $(c_n + 5)(c_n + 6)$ when expanding the telescoping sum.
-/

@[expose] public section

namespace Papers.arxiv_2508_20222

open Nat List

/-! ### Higher-index term count bound -/

/-- Real-valued upper bound `c_n = log_φ(√5 * n + 1/2) - 1` on the number of higher-index terms. -/
noncomputable def lgsHigherBound (n : ℕ) : ℝ :=
  Real.log (Real.sqrt 5 * n + 1 / 2) / Real.log Real.goldenRatio - 1

theorem lgsHigherBound_def (n : ℕ) :
    lgsHigherBound n = Real.log (Real.sqrt 5 * n + 1 / 2) / Real.log Real.goldenRatio - 1 :=
  rfl

/-- Exact integer bound `Nat.greatestFib n - 2` on the number of higher-index terms in any
reachable normalized LGS state for `n ≥ 1`. -/
def higherTermMaxCount (n : ℕ) : ℕ :=
  Nat.greatestFib n - 2

theorem higherTermMaxCount_def (n : ℕ) :
    higherTermMaxCount n = Nat.greatestFib n - 2 :=
  rfl

private lemma list_length_eq_sum_count {l : List ℕ} {S : Finset ℕ} (hmem : ∀ x ∈ l, x ∈ S) :
    l.length = ∑ x ∈ S, l.count x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ S := hmem a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x ∈ S := fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.count_cons, Finset.sum_add_distrib, beq_iff_eq,
      Finset.sum_ite_eq, ha, ↓reduceIte, ih ht]

private lemma mem_le_sum_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons, List.sum_cons] at ha ⊢
    rcases ha with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

/-- At every normalized state `s` reached along an LGS play from `initialState n` (`n ≥ 1`), the
number of higher-index terms (`i ≥ 3`) is at most `higherTermMaxCount n`. -/
theorem length_higherTerms_le {n len : ℕ} {s : List ℕ} (hn : 1 ≤ n)
    (hplay : LGSPlay (initialState n) s len) (hnorm : IsNormalizedLGSState s) :
    (higherTerms s).length ≤ higherTermMaxCount n := by
  set M := Nat.greatestFib n
  have hM1 : 1 ≤ M := Nat.le_greatestFib.mpr (by simpa using hn)
  have hsum : sumFib s = n := by
    have hreach := play_iff_reflTransGen.mp ⟨len, lgsPlay_play hplay⟩
    simpa [sumFib_initialState] using sumFib_eq_of_reflTransGen hreach
  have hlt_fibM : n < paperFib M := by
    rw [paperFib_eq_fib hM1]
    exact Nat.lt_fib_greatestFib_add_one n
  have hbound : ∀ x ∈ higherTerms s, 3 ≤ x ∧ x ≤ M - 1 := by
    intro x hx
    rw [mem_higherTerms] at hx
    have hfx : paperFib x ≤ n := by
      rw [← hsum, sumFib_def]
      exact mem_le_sum_of_mem (List.mem_map.mpr ⟨x, hx.1, rfl⟩)
    have hlt : paperFib x < paperFib M := lt_of_le_of_lt hfx hlt_fibM
    have hlt' : x < M := paperFib_lt_iff.mp hlt
    exact ⟨hx.2, by omega⟩
  by_cases hM3 : 3 ≤ M
  · let I : Finset ℕ := Finset.Icc 3 (M - 1)
    have hI_card : I.card = M - 3 := by
      simp only [I, Nat.card_Icc]
      omega
    have hmemI : ∀ x ∈ higherTerms s, x ∈ I := by
      intro x hx
      obtain ⟨h3, hM⟩ := hbound x hx
      simp [I, h3, hM]
    have hlen_eq : (higherTerms s).length = ∑ x ∈ I, (higherTerms s).count x :=
      list_length_eq_sum_count hmemI
    obtain ⟨hcnt2, huniq⟩ := higherTerms_atMostOneRepetition hplay hnorm
    rw [hlen_eq, higherTermMaxCount_def]
    by_cases hex : ∃ j ∈ I, 2 ≤ (higherTerms s).count j
    · obtain ⟨j, hjI, hj2⟩ := hex
      have hle_ite : ∀ x ∈ I, (higherTerms s).count x ≤ 1 + (if x = j then 1 else 0) := by
        intro x _
        by_cases hxj : x = j
        · subst hxj
          have := hcnt2 x
          simp only [↓reduceIte]
          omega
        · simp only [hxj, ↓reduceIte, add_zero]
          by_contra hgt
          exact hxj (huniq x j (by omega) hj2)
      calc
        ∑ x ∈ I, (higherTerms s).count x
            ≤ ∑ x ∈ I, (1 + (if x = j then 1 else 0)) := Finset.sum_le_sum hle_ite
        _ = (∑ _x ∈ I, 1) + ∑ x ∈ I, (if x = j then 1 else 0) := Finset.sum_add_distrib
        _ = I.card + 1 := by simp [hjI]
        _ ≤ M - 2 := by omega
    · push Not at hex
      calc
        ∑ x ∈ I, (higherTerms s).count x
            ≤ ∑ _x ∈ I, 1 := Finset.sum_le_sum fun x hx ↦ by have := hex x hx; omega
        _ = I.card := by simp
        _ ≤ M - 2 := by omega
  · have hnil : higherTerms s = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      obtain ⟨h3, hM⟩ := hbound x hx
      omega
    simp [hnil]

/-- For every `n ≥ 1`, `higherTermMaxCount n ≤ log_φ n`. -/
theorem higherTermMaxCount_cast_le_log {n : ℕ} (hn : 1 ≤ n) :
    (higherTermMaxCount n : ℝ) ≤ Real.log n / Real.log Real.goldenRatio := by
  set M := Nat.greatestFib n
  have hM2 : 2 ≤ M := Nat.le_greatestFib.mpr (by simpa using hn)
  have hphi : Real.goldenRatio ^ (M - 2) ≤ (n : ℝ) := by
    have h1 : Real.goldenRatio ^ (M - 2) ≤ (Nat.fib M : ℝ) :=
      PaperLib.Nat.goldenRatio_pow_sub_two_le_fib hM2
    have h2 : (Nat.fib M : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.fib_greatestFib_le n
    exact h1.trans h2
  have hpos : (0 : ℝ) < Real.goldenRatio ^ (M - 2) := pow_pos Real.goldenRatio_pos _
  have hlog : ((M - 2 : ℕ) : ℝ) * Real.log Real.goldenRatio ≤ Real.log (n : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log hpos hphi
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  rw [higherTermMaxCount_def, le_div_iff₀ hlogφ]
  exact hlog

/-- For every `n ≥ 1`, `higherTermMaxCount n ≤ lgsHigherBound n = log_φ(√5 * n + 1/2) - 1`. -/
theorem higherTermMaxCount_cast_le_lgsHigherBound {n : ℕ} (hn : 1 ≤ n) :
    (higherTermMaxCount n : ℝ) ≤ lgsHigherBound n := by
  set M := Nat.greatestFib n
  have hM2 : 2 ≤ M := Nat.le_greatestFib.mpr (by simpa using hn)
  have hphi_sub2 : Real.goldenRatio ^ (M - 2) ≤ (Nat.fib M : ℝ) :=
    PaperLib.Nat.goldenRatio_pow_sub_two_le_fib hM2
  have hfib_le_n : (Nat.fib M : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.fib_greatestFib_le n
  have hsqrt5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hphi_le_sqrt5 : Real.goldenRatio ≤ Real.sqrt 5 := by
    rw [Real.goldenRatio]
    linarith
  have hpow_le : Real.goldenRatio ^ (M - 1) ≤ Real.sqrt 5 * (n : ℝ) + 1 / 2 := by
    have hexp : M - 1 = (M - 2) + 1 := by omega
    calc
      Real.goldenRatio ^ (M - 1) = Real.goldenRatio ^ (M - 2) * Real.goldenRatio := by
        rw [hexp, pow_succ]
      _ ≤ (Nat.fib M : ℝ) * Real.sqrt 5 :=
        mul_le_mul hphi_sub2 hphi_le_sqrt5 Real.goldenRatio_pos.le (Nat.cast_nonneg _)
      _ = Real.sqrt 5 * (Nat.fib M : ℝ) := by ring
      _ ≤ Real.sqrt 5 * (n : ℝ) + 1 / 2 := by nlinarith
  have hpos : (0 : ℝ) < Real.goldenRatio ^ (M - 1) := pow_pos Real.goldenRatio_pos _
  have hlog : ((M - 1 : ℕ) : ℝ) * Real.log Real.goldenRatio ≤
      Real.log (Real.sqrt 5 * (n : ℝ) + 1 / 2) := by
    simpa [Real.log_pow] using Real.log_le_log hpos hpow_le
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hdiv : ((M - 1 : ℕ) : ℝ) ≤
      Real.log (Real.sqrt 5 * (n : ℝ) + 1 / 2) / Real.log Real.goldenRatio :=
    (le_div_iff₀ hlogφ).mpr hlog
  have hcast : ((M - 1 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) + 1 := by
    have : M - 1 = (M - 2) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  rw [higherTermMaxCount_def, lgsHigherBound_def]
  linarith

/-! ### Phase 1: Merging initial `1`s into `2`s -/

private lemma lgsPlay_trans {s u t : List ℕ} {len₁ len₂ : ℕ}
    (h₁ : LGSPlay s u len₁) (h₂ : LGSPlay u t len₂) : LGSPlay s t (len₁ + len₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | @step a b c k hstep _ ih =>
    rw [show k + 1 + len₂ = (k + len₂) + 1 by omega]
    exact LGSPlay.step hstep (ih h₂)

private lemma lgsPlay_bubble_two_right (pre : List ℕ) (r : ℕ) (post : List ℕ) :
    LGSPlay (pre ++ [2] ++ List.replicate r 1 ++ post)
      (pre ++ List.replicate r 1 ++ [2] ++ post) r := by
  induction r generalizing pre with
  | zero =>
    have heq : pre ++ [2] ++ List.replicate 0 1 ++ post =
        pre ++ List.replicate 0 1 ++ [2] ++ post := by simp
    exact heq ▸ LGSPlay.refl _
  | succ r ih =>
    have hsw : StepAt .switch pre.length
        (pre ++ [2, 1] ++ (List.replicate r 1 ++ post))
        (pre ++ [1, 2] ++ (List.replicate r 1 ++ post)) :=
      ⟨pre, List.replicate r 1 ++ post, 2, 1, le_rfl, by omega, rfl, rfl, rfl⟩
    have hstep : IsLGSStep (pre ++ [2] ++ List.replicate (r + 1) 1 ++ post)
        ((pre ++ [1]) ++ [2] ++ List.replicate r 1 ++ post) := by
      have hs1 : pre ++ [2] ++ List.replicate (r + 1) 1 ++ post =
          pre ++ [2, 1] ++ (List.replicate r 1 ++ post) := by
        simp [List.replicate_succ, List.append_assoc]
      have hs2 : (pre ++ [1]) ++ [2] ++ List.replicate r 1 ++ post =
          pre ++ [1, 2] ++ (List.replicate r 1 ++ post) := by
        simp [List.append_assoc]
      rw [hs1, hs2]
      exact Or.inl ⟨pre.length, hsw⟩
    have hrest := ih (pre ++ [1])
    have hs3 : (pre ++ [1]) ++ List.replicate r 1 ++ [2] ++ post =
        pre ++ List.replicate (r + 1) 1 ++ [2] ++ post := by
      simp [List.replicate_succ, List.append_assoc]
    rw [hs3] at hrest
    have hlen : 1 + r = r + 1 := by omega
    exact hlen ▸ LGSPlay.step hstep hrest

/-- **Phase 1**: Starting from `k` copies of `1` followed by `m` copies of `2`, LGS reaches
`List.replicate (k % 2) 1 ++ List.replicate (m + k / 2) 2` in `(k / 2) * (k - k / 2)` moves. -/
theorem lgsPlay_replicate_one_two (k m : ℕ) :
    LGSPlay (List.replicate k 1 ++ List.replicate m 2)
      (List.replicate (k % 2) 1 ++ List.replicate (m + k / 2) 2)
      ((k / 2) * (k - k / 2)) := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    match k with
    | 0 =>
      have heq : List.replicate 0 1 ++ List.replicate m 2 =
          List.replicate (0 % 2) 1 ++ List.replicate (m + 0 / 2) 2 := by simp
      exact heq ▸ LGSPlay.refl _
    | 1 =>
      have heq : List.replicate 1 1 ++ List.replicate m 2 =
          List.replicate (1 % 2) 1 ++ List.replicate (m + 1 / 2) 2 := by simp
      have h0 : (1 / 2) * (1 - 1 / 2) = 0 := rfl
      rw [h0]
      exact heq ▸ LGSPlay.refl _
    | k + 2 =>
      let s₀ := List.replicate (k + 2) 1 ++ List.replicate m 2
      let u₀ := [2] ++ List.replicate k 1 ++ List.replicate m 2
      have hval : IsValidState s₀ := by
        intro x hx
        simp only [s₀, List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
      have hpw : s₀.Pairwise (· ≤ ·) := by
        refine List.pairwise_append.mpr
          ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
           List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb ↦ ?_⟩
        rcases List.mem_replicate.mp ha with ⟨-, rfl⟩
        rcases List.mem_replicate.mp hb with ⟨-, rfl⟩
        omega
      have hnsw : ¬ HasSwitch s₀ := by
        rw [hasSwitch_iff_not_pairwise hval]
        exact fun hnpw ↦ hnpw hpw
      have hmo : StepAt .mergeOnes 0 s₀ u₀ :=
        ⟨[], List.replicate k 1 ++ List.replicate m 2, rfl,
         by simp [s₀, List.replicate_succ], by simp [u₀]⟩
      have hstep0 : IsLGSStep s₀ u₀ :=
        Or.inr (Or.inl ⟨hnsw, 0, hmo, fun _ _ _ ↦ Nat.zero_le _⟩)
      have hbubble := lgsPlay_bubble_two_right [] k (List.replicate m 2)
      have hbubble' : LGSPlay u₀ (List.replicate k 1 ++ List.replicate (m + 1) 2) k := by
        have h1 : [] ++ [2] ++ List.replicate k 1 ++ List.replicate m 2 = u₀ := by
          simp [u₀, List.append_assoc]
        have h2 : [] ++ List.replicate k 1 ++ [2] ++ List.replicate m 2 =
            List.replicate k 1 ++ List.replicate (m + 1) 2 := by
          simp [List.replicate_succ, List.append_assoc]
        rwa [h1, h2] at hbubble
      have hrec := ih k (by omega) (m + 1)
      have hcomb := lgsPlay_trans (LGSPlay.step hstep0 hbubble') hrec
      dsimp only [s₀] at hcomb
      have hmod : (k + 2) % 2 = k % 2 := by omega
      have hdiv : m + 1 + k / 2 = m + (k + 2) / 2 := by omega
      have hcnt : k + 1 + (k / 2) * (k - k / 2) =
          ((k + 2) / 2) * ((k + 2) - (k + 2) / 2) := by
        have hhalf : k / 2 ≤ k := Nat.div_le_self k 2
        have hsum_half : (k - k / 2) + k / 2 = k := Nat.sub_add_cancel hhalf
        have hdiv2 : (k + 2) / 2 = k / 2 + 1 := by omega
        have hsub2 : (k + 2) - (k + 2) / 2 = (k - k / 2) + 1 := by omega
        rw [hsub2, hdiv2]
        nlinarith
      rw [← hmod, hdiv, hcnt] at hcomb
      exact hcomb

/-- Specializing Phase 1 to `initialState n`: LGS reaches
`List.replicate (n % 2) 1 ++ List.replicate (n / 2) 2` in `(n / 2) * (n - n / 2)` moves. -/
theorem lgsPlay_phaseOne (n : ℕ) :
    LGSPlay (initialState n)
      (List.replicate (n % 2) 1 ++ List.replicate (n / 2) 2)
      ((n / 2) * (n - n / 2)) := by
  simpa [initialState_def] using lgsPlay_replicate_one_two n 0

/-! ### Phase 2: Half-rounds, length-reduction rounds, and finite lower bound -/

private lemma count_one_replicate_two (k : ℕ) : (List.replicate k 2).count 1 = 0 :=
  List.count_eq_zero.mpr (by simp)

private lemma count_one_of_forall_three_le {l : List ℕ} (h : ∀ x ∈ l, 3 ≤ x) : l.count 1 = 0 :=
  List.count_eq_zero.mpr fun hm ↦ by have := h 1 hm; omega

private lemma isNormalized_of_rep_one_two_append_high {c₁ c₂ : ℕ} (hc₁ : c₁ ≤ 1)
    {high : List ℕ} (hhigh3 : ∀ x ∈ high, 3 ≤ x) (hhigh_pw : high.Pairwise (· ≤ ·)) :
    IsNormalizedLGSState (List.replicate c₁ 1 ++ List.replicate c₂ 2 ++ high) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (⟨-, rfl⟩ | ⟨-, rfl⟩) | hx
    · omega
    · omega
    · exact le_trans (by omega) (hhigh3 x hx)
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_append.mpr
      ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
       List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb ↦ ?_⟩,
      hhigh_pw, fun a ha b hb ↦ ?_⟩
    · rcases List.mem_replicate.mp ha with ⟨-, rfl⟩
      rcases List.mem_replicate.mp hb with ⟨-, rfl⟩
      omega
    · have hb3 := hhigh3 b hb
      simp only [List.mem_append, List.mem_replicate] at ha
      rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  · rintro ⟨p, t, pre, post, -, hs_eq, -⟩
    have hcnt := congrArg (List.count 1) hs_eq
    have hch := count_one_of_forall_three_le hhigh3
    have h21 : ((2 : ℕ) == 1) = false := rfl
    simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil,
      beq_self_eq_true, ↓reduceIte, hch, h21, Bool.false_eq_true] at hcnt
    omega

/-- The target state of Phase 1 is normalized under LGS. -/
theorem isNormalizedLGSState_phaseOneTarget (n : ℕ) :
    IsNormalizedLGSState (List.replicate (n % 2) 1 ++ List.replicate (n / 2) 2) := by
  have h := isNormalized_of_rep_one_two_append_high (c₁ := n % 2) (c₂ := n / 2)
    (by omega) (high := []) (fun _ hx ↦ by simp at hx) List.Pairwise.nil
  simpa using h

private lemma lgsPlay_mergeOnes_head (k : ℕ) {high : List ℕ}
    (hhigh3 : ∀ y ∈ high, 3 ≤ y) (hhigh_pw : high.Pairwise (· ≤ ·)) :
    LGSPlay (List.replicate 1 1 ++ [1] ++ List.replicate k 2 ++ high)
      (List.replicate 0 1 ++ List.replicate (k + 1) 2 ++ high) 1 ∧
    IsNormalizedLGSState (List.replicate 0 1 ++ List.replicate (k + 1) 2 ++ high) := by
  let v := List.replicate 1 1 ++ [1] ++ List.replicate k 2 ++ high
  let w := List.replicate 0 1 ++ List.replicate (k + 1) 2 ++ high
  have hv_eq : v = [] ++ [1, 1] ++ (List.replicate k 2 ++ high) := by
    simp [v, List.append_assoc]
  have hv_val : IsValidState v := by
    intro x hx
    rw [hv_eq] at hx
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.mem_append,
      List.mem_replicate] at hx
    rcases hx with rfl | rfl | ⟨-, rfl⟩ | hx <;> [omega; omega; omega;
      exact le_trans (by omega) (hhigh3 x hx)]
  have hv_pw : v.Pairwise (· ≤ ·) := by
    rw [hv_eq]
    simp only [List.nil_append, List.cons_append, List.pairwise_cons, List.mem_cons,
      List.mem_append, List.mem_replicate]
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, List.pairwise_append.mpr
      ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hhigh_pw, fun a ha b hb ↦ ?_⟩⟩
    · rcases hy with rfl | ⟨-, rfl⟩ | hy
      · omega
      · omega
      · have := hhigh3 y hy; omega
    · rcases hy with ⟨-, rfl⟩ | hy
      · omega
      · have := hhigh3 y hy; omega
    · rcases List.mem_replicate.mp ha with ⟨-, rfl⟩
      have := hhigh3 b hb
      omega
  have hv_nsw : ¬ HasSwitch v := by
    rw [hasSwitch_iff_not_pairwise hv_val]
    exact fun hnpw ↦ hnpw hv_pw
  have hmo : StepAt .mergeOnes 0 v w :=
    ⟨[], List.replicate k 2 ++ high, rfl, hv_eq,
     by simp [w, List.replicate_succ, List.append_assoc]⟩
  have hstep : IsLGSStep v w :=
    Or.inr (Or.inl ⟨hv_nsw, 0, hmo, fun _ _ _ ↦ Nat.zero_le _⟩)
  exact ⟨LGSPlay.step hstep (LGSPlay.refl w),
    isNormalized_of_rep_one_two_append_high (Nat.zero_le 1) hhigh3 hhigh_pw⟩

private lemma lgsPlay_bubble_one_left (pre : List ℕ) (r : ℕ) (post : List ℕ) :
    LGSPlay (pre ++ List.replicate r 2 ++ [1] ++ post)
      (pre ++ [1] ++ List.replicate r 2 ++ post) r := by
  induction r generalizing post with
  | zero =>
    have heq : pre ++ List.replicate 0 2 ++ [1] ++ post =
        pre ++ [1] ++ List.replicate 0 2 ++ post := by simp
    exact heq ▸ LGSPlay.refl _
  | succ r ih =>
    have hsw : StepAt .switch (pre ++ List.replicate r 2).length
        ((pre ++ List.replicate r 2) ++ [2, 1] ++ post)
        ((pre ++ List.replicate r 2) ++ [1, 2] ++ post) :=
      ⟨pre ++ List.replicate r 2, post, 2, 1, le_rfl, by omega, rfl, rfl, rfl⟩
    have hstep : IsLGSStep (pre ++ List.replicate (r + 1) 2 ++ [1] ++ post)
        (pre ++ List.replicate r 2 ++ [1] ++ ([2] ++ post)) := by
      have hs1 : pre ++ List.replicate (r + 1) 2 ++ [1] ++ post =
          (pre ++ List.replicate r 2) ++ [2, 1] ++ post := by
        rw [List.replicate_succ']
        simp [List.append_assoc]
      have hs2 : pre ++ List.replicate r 2 ++ [1] ++ ([2] ++ post) =
          (pre ++ List.replicate r 2) ++ [1, 2] ++ post := by
        simp [List.append_assoc]
      rw [hs1, hs2]
      exact Or.inl ⟨(pre ++ List.replicate r 2).length, hsw⟩
    have hrest := ih ([2] ++ post)
    have hs3 : pre ++ [1] ++ List.replicate r 2 ++ ([2] ++ post) =
        pre ++ [1] ++ List.replicate (r + 1) 2 ++ post := by
      rw [List.replicate_succ']
      simp [List.append_assoc]
    rw [hs3] at hrest
    have hlen : 1 + r = r + 1 := by omega
    exact hlen ▸ LGSPlay.step hstep hrest

private lemma split_rightmost_of_tail_lt {pre₀ post₀ : List ℕ} {a : ℕ}
    (hhead : ∀ y ∈ post₀, a < y) (htail : post₀.Pairwise (· < ·))
    {q : ℕ} {t' : List ℕ} (hq : IsSplitAt q (pre₀ ++ [a, a] ++ post₀) t') :
    q ≤ pre₀.length := by
  have hpair : ∃ b, (pre₀ ++ [a, a] ++ post₀)[q]! = b ∧
      (pre₀ ++ [a, a] ++ post₀)[q + 1]! = b ∧ q + 1 < (pre₀ ++ [a, a] ++ post₀).length := by
    rcases hq with hq | hq
    · rcases hq with ⟨p₁, q₁, b, -, rfl, hs, -⟩
      exact ⟨b, by conv_lhs => rw [hs]; simp [List.append_assoc],
        by conv_lhs => rw [hs]; simp [List.append_assoc], by rw [hs]; simp⟩
    · rcases hq with ⟨p₁, q₁, rfl, hs, -⟩
      exact ⟨2, by conv_lhs => rw [hs]; simp [List.append_assoc],
        by conv_lhs => rw [hs]; simp [List.append_assoc], by rw [hs]; simp⟩
  rcases hpair with ⟨b, hq1, hq2, hlt⟩
  by_contra hgt
  have hdrop : pre₀ ++ [a, a] ++ post₀ = (pre₀ ++ [a]) ++ (a :: post₀) := by
    simp [List.append_assoc]
  have hapw : (a :: post₀).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hhead, htail⟩
  rw [hdrop] at hq1 hq2 hlt
  have h1 := getElem!_pos ((pre₀ ++ [a]) ++ (a :: post₀)) q (by simp at hlt ⊢; omega)
  have h2 := getElem!_pos ((pre₀ ++ [a]) ++ (a :: post₀)) (q + 1) (by simp at hlt ⊢; omega)
  rw [h1, List.getElem_append_right (by simp; omega)] at hq1
  rw [h2, List.getElem_append_right (by simp; omega)] at hq2
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hlt hq1 hq2
  have hidx : (a :: post₀)[q + 1 - (pre₀.length + 1)]'(by simp; omega) =
      (a :: post₀)[q - (pre₀.length + 1) + 1]'(by simp; omega) := by
    congr 1
    omega
  have hlt' := (List.pairwise_iff_getElem.mp hapw) (q - (pre₀.length + 1))
    (q - (pre₀.length + 1) + 1) (by simp; omega) (by simp; omega) (by omega)
  omega

private lemma isLGSStep_of_isSplitAt_rightmost {s u : List ℕ} {p : ℕ}
    (hnorm : IsNormalizedLGSState s) (hsp : IsSplitAt p s u)
    (hmax : ∀ q t', IsSplitAt q s t' → q ≤ p) : IsLGSStep s u := by
  have hnsw : ¬ HasSwitch s := by
    rw [hasSwitch_iff_not_pairwise hnorm.1]
    exact fun hnpw ↦ hnpw hnorm.2.1
  exact Or.inr (Or.inr (Or.inl ⟨hnsw, hnorm.2.2, p, hsp, hmax⟩))

private lemma pairwise_le_one_two_eq_rep {l : List ℕ} (hpw : l.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ l, x = 1 ∨ x = 2) :
    l = List.replicate (l.count 1) 1 ++ List.replicate (l.count 2) 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    have ha := hb a (List.mem_cons_self ..)
    have htb : ∀ x ∈ t, x = 1 ∨ x = 2 := fun x hx ↦ hb x (List.mem_cons_of_mem a hx)
    have iht := ih hpw.2 htb
    rcases ha with rfl | rfl
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2),
        List.replicate_succ, List.cons_append]
      congr 1
    · have ht2 : ∀ x ∈ t, x = 2 := fun x hx ↦ by
        rcases htb x hx with h1 | h2
        · have := hpw.1 x hx; omega
        · exact h2
      have htc1 : t.count 1 = 0 := List.count_eq_zero.mpr fun hm ↦ by have := ht2 1 hm; omega
      simp only [List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), List.count_cons_self, htc1,
        List.replicate_zero, List.nil_append, List.replicate_succ] at iht ⊢
      congr 1

private lemma normalized_decomp_counts {s : List ℕ} (hnorm : IsNormalizedLGSState s) :
    s.count 1 ≤ 1 ∧
      s = List.replicate (s.count 1) 1 ++ List.replicate (s.count 2) 2 ++ higherTerms s := by
  have hlow_eq : lowerTerms s = List.replicate (s.count 1) 1 ++ List.replicate (s.count 2) 2 := by
    have h1 := pairwise_le_one_two_eq_rep (l := lowerTerms s) (hnorm.2.1.filter _) fun x hx ↦ by
      rw [mem_lowerTerms] at hx; have := hnorm.1 x hx.1; omega
    have hc1 : (lowerTerms s).count 1 = s.count 1 := by
      rw [lowerTerms_def, List.count_filter]
      simp
    have hc2 : (lowerTerms s).count 2 = s.count 2 := by
      rw [lowerTerms_def, List.count_filter]
      simp
    rwa [hc1, hc2] at h1
  have hc1_le : s.count 1 ≤ 1 := by
    by_contra hgt
    obtain ⟨k, hk⟩ : ∃ k, s.count 1 = k + 2 := ⟨s.count 1 - 2, by omega⟩
    have hs_eq : s = [] ++ [1, 1] ++ (List.replicate k 1 ++ List.replicate (s.count 2) 2 ++
        higherTerms s) := by
      conv_lhs => rw [eq_lowerTerms_append_higherTerms hnorm.2.1, hlow_eq, hk,
        show k + 2 = 2 + k by omega, List.replicate_add]
      simp [List.replicate_succ, List.append_assoc]
    exact hnorm.2.2 ⟨0, [] ++ [2] ++ (List.replicate k 1 ++ List.replicate (s.count 2) 2 ++
        higherTerms s), ⟨[], _, rfl, hs_eq, rfl⟩⟩
  refine ⟨hc1_le, ?_⟩
  conv_lhs => rw [eq_lowerTerms_append_higherTerms hnorm.2.1, hlow_eq]

private lemma phaseTwo_finish_one_bubble {n : ℕ} {s : List ℕ} (hc1_le : s.count 1 ≤ 1)
    {r : ℕ} {high : List ℕ} (hhigh3 : ∀ y ∈ high, 3 ≤ y) (hhigh_pw : high.Pairwise (· ≤ ·))
    (hs_len : s.length = s.count 1 + r + high.length + 1)
    (hr_low0 : s.count 1 = 0 → s.length - higherTermMaxCount n - 1 ≤ 1 + r)
    (hr_low1 : s.count 1 = 1 → s.length - higherTermMaxCount n - 1 ≤ 1 + r + 1)
    (hto_v : LGSPlay s
      (List.replicate (s.count 1) 1 ++ [1] ++ List.replicate r 2 ++ high) (1 + r)) :
    ∃ u d, LGSPlay s u d ∧ IsNormalizedLGSState u ∧
      (s.count 1 = 0 → u.length = s.length ∧ u.count 1 = 1 ∧
        s.length - higherTermMaxCount n - 1 ≤ d) ∧
      (s.count 1 = 1 → u.length = s.length - 1 ∧ u.count 1 = 0 ∧
        s.length - higherTermMaxCount n - 1 ≤ d) := by
  let v := List.replicate (s.count 1) 1 ++ [1] ++ List.replicate r 2 ++ high
  have hch := count_one_of_forall_three_le hhigh3
  rcases (by omega : s.count 1 = 0 ∨ s.count 1 = 1) with hc1_0 | hc1_1
  · have hv_eq : v = List.replicate 1 1 ++ List.replicate r 2 ++ high := by simp [v, hc1_0]
    have hv_norm : IsNormalizedLGSState v :=
      hv_eq ▸ isNormalized_of_rep_one_two_append_high le_rfl hhigh3 hhigh_pw
    refine ⟨v, 1 + r, hto_v, hv_norm, fun _ ↦ ?_, fun h1 ↦ by omega⟩
    refine ⟨?_, ?_, hr_low0 hc1_0⟩
    · dsimp only [v]; simp [hc1_0] at hs_len ⊢; omega
    · dsimp only [v]; simp [hc1_0, count_one_replicate_two, hch]
  · have hv_eq : v = List.replicate 1 1 ++ [1] ++ List.replicate r 2 ++ high := by simp [v, hc1_1]
    obtain ⟨hmo_play, hw_norm⟩ := lgsPlay_mergeOnes_head r hhigh3 hhigh_pw
    rw [← hv_eq] at hmo_play
    let w := List.replicate 0 1 ++ List.replicate (r + 1) 2 ++ high
    refine ⟨w, 1 + r + 1, lgsPlay_trans hto_v hmo_play, hw_norm,
      fun h0 ↦ by omega, fun _ ↦ ?_⟩
    refine ⟨?_, ?_, hr_low1 hc1_1⟩
    · dsimp only [w]; simp at hs_len ⊢; omega
    · dsimp only [w]; simp [count_one_replicate_two, hch]

private lemma phaseTwo_one_macroStep {n len₀ : ℕ} {s : List ℕ} (hn : 1 ≤ n)
    (hplay : LGSPlay (initialState n) s len₀) (hnorm : IsNormalizedLGSState s)
    (hlen : higherTermMaxCount n + 5 ≤ s.length) :
    (∃ u d, LGSPlay s u d ∧ IsNormalizedLGSState u ∧ u.length = s.length ∧
      u.count 1 = s.count 1 ∧ monovariant u < monovariant s) ∨
    (∃ u d, LGSPlay s u d ∧ IsNormalizedLGSState u ∧
      (s.count 1 = 0 → u.length = s.length ∧ u.count 1 = 1 ∧
        s.length - higherTermMaxCount n - 1 ≤ d) ∧
      (s.count 1 = 1 → u.length = s.length - 1 ∧ u.count 1 = 0 ∧
        s.length - higherTermMaxCount n - 1 ≤ d)) := by
  obtain ⟨hc1_le, hs_decomp⟩ := normalized_decomp_counts hnorm
  have hhigh_len : (higherTerms s).length ≤ higherTermMaxCount n :=
    length_higherTerms_le hn hplay hnorm
  have hlen_eq : s.length = s.count 1 + s.count 2 + (higherTerms s).length := by
    have := congrArg List.length hs_decomp
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hc2_ge4 : 4 ≤ s.count 2 := by omega
  obtain ⟨st, hst⟩ := higher_repetitions_invariant hplay hnorm
  cases st with
  | noRepetitions =>
    obtain ⟨k₂, hk₂⟩ : ∃ k₂, s.count 2 = k₂ + 2 := ⟨s.count 2 - 2, by omega⟩
    let pre₂ := List.replicate (s.count 1) 1 ++ List.replicate k₂ 2
    have hs_eq : s = pre₂ ++ [2, 2] ++ higherTerms s := by
      conv_lhs => rw [hs_decomp, hk₂, List.replicate_add]
      simp [pre₂, List.replicate_succ, List.append_assoc]
    let u₁ := pre₂ ++ [1, 3] ++ higherTerms s
    have hsp : IsSplitAt pre₂.length s u₁ := Or.inr ⟨pre₂, higherTerms s, rfl, hs_eq, rfl⟩
    have hmax : ∀ q t', IsSplitAt q s t' → q ≤ pre₂.length := by
      intro q t' hq
      rw [hs_eq] at hq
      exact split_rightmost_of_tail_lt (pre₀ := pre₂) (a := 2)
        (fun y hy ↦ by have := hst.1 y hy; omega) hst.2 hq
    have hstep0 : IsLGSStep s u₁ := isLGSStep_of_isSplitAt_rightmost hnorm hsp hmax
    have hbubble := lgsPlay_bubble_one_left (List.replicate (s.count 1) 1) k₂ (3 :: higherTerms s)
    have hu₁_eq : List.replicate (s.count 1) 1 ++ List.replicate k₂ 2 ++ [1] ++
        (3 :: higherTerms s) = u₁ := by
      simp [u₁, pre₂, List.append_assoc]
    rw [hu₁_eq] at hbubble
    have hto_v : LGSPlay s (List.replicate (s.count 1) 1 ++ [1] ++ List.replicate k₂ 2 ++
        (3 :: higherTerms s)) (1 + k₂) := by
      rw [show 1 + k₂ = k₂ + 1 by omega]
      exact LGSPlay.step hstep0 hbubble
    have hhigh3_pw : (3 :: higherTerms s).Pairwise (· ≤ ·) :=
      List.pairwise_cons.mpr ⟨fun y hy ↦ hst.1 y hy, hst.2.imp le_of_lt⟩
    have hhigh3_b : ∀ y ∈ 3 :: higherTerms s, 3 ≤ y := fun y hy ↦ by
      rcases List.mem_cons.mp hy with rfl | hy <;> [exact le_rfl; exact hst.1 y hy]
    refine Or.inr (phaseTwo_finish_one_bubble hc1_le hhigh3_b hhigh3_pw
      (by simp only [List.length_cons]; omega) (fun _ ↦ by omega) (fun _ ↦ by omega) hto_v)
  | stateOne =>
    rcases hst with ⟨rest, hhr, hpw, hrest⟩
    let low := List.replicate (s.count 1) 1 ++ List.replicate (s.count 2) 2
    have hs_eq : s = low ++ [3, 3] ++ rest := by
      conv_lhs => rw [hs_decomp, hhr]
      simp [low, List.append_assoc]
    let u₁ := low ++ [1, 4] ++ rest
    have hsp : IsSplitAt low.length s u₁ :=
      Or.inl ⟨low, rest, 3, by omega, rfl, hs_eq, rfl⟩
    have hmax : ∀ q t', IsSplitAt q s t' → q ≤ low.length := by
      intro q t' hq
      rw [hs_eq] at hq
      exact split_rightmost_of_tail_lt (pre₀ := low) (a := 3)
        (fun y hy ↦ by have := hrest y hy; omega) hpw hq
    have hstep0 : IsLGSStep s u₁ := isLGSStep_of_isSplitAt_rightmost hnorm hsp hmax
    have hbubble := lgsPlay_bubble_one_left (List.replicate (s.count 1) 1) (s.count 2) (4 :: rest)
    have hu₁_eq : List.replicate (s.count 1) 1 ++ List.replicate (s.count 2) 2 ++ [1] ++
        (4 :: rest) = u₁ := by
      simp [u₁, low, List.append_assoc]
    rw [hu₁_eq] at hbubble
    have hto_v : LGSPlay s (List.replicate (s.count 1) 1 ++ [1] ++ List.replicate (s.count 2) 2 ++
        (4 :: rest)) (1 + s.count 2) := by
      rw [show 1 + s.count 2 = s.count 2 + 1 by omega]
      exact LGSPlay.step hstep0 hbubble
    have hhigh4_pw : (4 :: rest).Pairwise (· ≤ ·) :=
      List.pairwise_cons.mpr ⟨fun y hy ↦ hrest y hy, hpw.imp le_of_lt⟩
    have hhigh4_b : ∀ y ∈ 4 :: rest, 3 ≤ y := fun y hy ↦ by
      rcases List.mem_cons.mp hy with rfl | hy <;> [omega; exact le_trans (by omega) (hrest y hy)]
    have hhigh_len_eq : (higherTerms s).length = rest.length + 2 := by simp [hhr]
    refine Or.inr (phaseTwo_finish_one_bubble hc1_le hhigh4_b hhigh4_pw
      (by simp only [List.length_cons]; omega) (fun _ ↦ by omega) (fun _ ↦ by omega) hto_v)
  | stateTwo =>
    rcases hst with ⟨rest, hhr, hpw, hrest⟩
    let low := List.replicate (s.count 1) 1 ++ List.replicate (s.count 2) 2
    have hs_eq : s = low ++ [4, 4] ++ rest := by
      conv_lhs => rw [hs_decomp, hhr]
      simp [low, List.append_assoc]
    let u := List.replicate (s.count 1) 1 ++ List.replicate (s.count 2 + 1) 2 ++ (5 :: rest)
    have hsp : IsSplitAt low.length s u := Or.inl ⟨low, rest, 4, by omega, rfl, hs_eq,
      by simp [u, low, List.replicate_succ', List.append_assoc]⟩
    have hmax : ∀ q t', IsSplitAt q s t' → q ≤ low.length := by
      intro q t' hq; rw [hs_eq] at hq
      exact split_rightmost_of_tail_lt (pre₀ := low) (a := 4)
        (fun y hy ↦ by have := hrest y hy; omega) hpw hq
    have hstep0 : IsLGSStep s u := isLGSStep_of_isSplitAt_rightmost hnorm hsp hmax
    have hhigh5_pw : (5 :: rest).Pairwise (· ≤ ·) :=
      List.pairwise_cons.mpr ⟨fun y hy ↦ hrest y hy, hpw.imp le_of_lt⟩
    have hhigh5_b : ∀ y ∈ 5 :: rest, 3 ≤ y := fun y hy ↦ by
      rcases List.mem_cons.mp hy with rfl | hy <;> [omega; exact le_trans (by omega) (hrest y hy)]
    refine Or.inl ⟨u, 1, LGSPlay.step hstep0 (LGSPlay.refl u),
      isNormalized_of_rep_one_two_append_high hc1_le hhigh5_b hhigh5_pw,
      by simp [u, hhr] at hlen_eq ⊢; omega,
      by simp [u, List.count_append, List.count_replicate, count_one_of_forall_three_le hhigh5_b],
      monovariant_lt_of_move (isLGSStep_move hstep0)⟩
  | stateThree =>
    rcases hst with ⟨pre, j, post, hj, hpre, hpreb, hhr, hpost, hpostb⟩
    let low := List.replicate (s.count 1) 1 ++ List.replicate (s.count 2) 2
    have hs_eq : s = (low ++ pre) ++ [j, j] ++ post := by
      conv_lhs => rw [hs_decomp, hhr]
      simp [low, List.append_assoc]
    let high' := pre ++ [j - 2, j + 1] ++ post
    let u := List.replicate (s.count 1) 1 ++ List.replicate (s.count 2) 2 ++ high'
    have hsp : IsSplitAt (low ++ pre).length s u :=
      Or.inl ⟨low ++ pre, post, j, by omega, rfl, hs_eq, by simp [u, low, high', List.append_assoc]⟩
    have hmax : ∀ q t', IsSplitAt q s t' → q ≤ (low ++ pre).length := by
      intro q t' hq; rw [hs_eq] at hq
      exact split_rightmost_of_tail_lt (pre₀ := low ++ pre) (a := j)
        (fun y hy ↦ by have := hpostb y hy; omega) hpost hq
    have hstep0 : IsLGSStep s u := isLGSStep_of_isSplitAt_rightmost hnorm hsp hmax
    have hhigh'_b : ∀ y ∈ high', 3 ≤ y := fun y hy ↦ by
      simp only [high', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (hy | rfl | rfl) | hy
      · exact (hpreb y hy).1
      · omega
      · omega
      · exact le_trans (by omega) (hpostb y hy)
    have hhigh'_pw : high'.Pairwise (· ≤ ·) := by
      rw [show high' = pre ++ ((j - 2) :: (j + 1) :: post) by simp [high', List.append_assoc],
        List.pairwise_append]
      refine ⟨hpre.imp le_of_lt, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_,
        List.pairwise_cons.mpr ⟨fun y hy ↦ le_trans (by omega) (hpostb y hy),
          hpost.imp le_of_lt⟩⟩, fun a ha b hb ↦ ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact le_trans (by omega) (hpostb y hy)
      · have ha3 := (hpreb a ha).2
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · have := hpostb b hb; omega
    refine Or.inl ⟨u, 1, LGSPlay.step hstep0 (LGSPlay.refl u),
      isNormalized_of_rep_one_two_append_high hc1_le hhigh'_b hhigh'_pw,
      by simp [u, high', hhr] at hlen_eq ⊢; omega,
      by simp [u, List.count_append, List.count_replicate, count_one_of_forall_three_le hhigh'_b],
      monovariant_lt_of_move (isLGSStep_move hstep0)⟩

private lemma lgs_half_round_aux {n len₀ c_init c_fin dlen : ℕ} {s : List ℕ} (hn : 1 ≤ n)
    (hc_bound : c_init ≤ 1) (hc_fin : c_fin ≤ 1) (hc_ne : c_init ≠ c_fin) (hdlen : dlen = c_init)
    (hplay : LGSPlay (initialState n) s len₀) (hnorm : IsNormalizedLGSState s)
    (hlen : higherTermMaxCount n + 5 ≤ s.length) (hc1 : s.count 1 = c_init) :
    ∃ s' d, LGSPlay s s' d ∧ IsNormalizedLGSState s' ∧ s'.length = s.length - dlen ∧
      s'.count 1 = c_fin ∧ s.length - higherTermMaxCount n - 1 ≤ d := by
  suffices h : ∀ m len₀ s, monovariant s = m → LGSPlay (initialState n) s len₀ →
      IsNormalizedLGSState s → higherTermMaxCount n + 5 ≤ s.length → s.count 1 = c_init →
      ∃ s' d, LGSPlay s s' d ∧ IsNormalizedLGSState s' ∧ s'.length = s.length - dlen ∧
        s'.count 1 = c_fin ∧ s.length - higherTermMaxCount n - 1 ≤ d from
    h (monovariant s) len₀ s rfl hplay hnorm hlen hc1
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro len₀ s rfl hplay hnorm hlen hc1
    rcases phaseTwo_one_macroStep hn hplay hnorm hlen with
      ⟨u, d, hsu, hu_norm, hu_len, hu_c1, hmono⟩ | ⟨u, d, hsu, hu_norm, h0, h1⟩
    · obtain ⟨s', d₁, hus', hs'_norm, hs'_len, hs'_c1, hd₁⟩ :=
        ih (monovariant u) hmono (len₀ + d) u rfl (lgsPlay_trans hplay hsu) hu_norm
          (by omega) (by omega)
      exact ⟨s', d + d₁, lgsPlay_trans hsu hus', hs'_norm, by omega, hs'_c1, by omega⟩
    · rcases (by omega : c_init = 0 ∨ c_init = 1) with rfl | rfl
      · obtain rfl : c_fin = 1 := by omega
        obtain ⟨hu_len, hu_c1, hd⟩ := h0 hc1
        exact ⟨u, d, hsu, hu_norm, by omega, hu_c1, hd⟩
      · obtain rfl : c_fin = 0 := by omega
        obtain ⟨hu_len, hu_c1, hd⟩ := h1 hc1
        exact ⟨u, d, hsu, hu_norm, by omega, hu_c1, hd⟩

/-- **Phase 2 (Half-round 1, Tables 1-2)**: From a reachable normalized state `s` with
`higherTermMaxCount n + 5 ≤ s.length` and `s.count 1 = 0`, LGS reaches a normalized state `s'`
of the same length with `s'.count 1 = 1` in at least `s.length - higherTermMaxCount n - 1` moves. -/
theorem lgs_half_round_zero_to_one {n len₀ : ℕ} {s : List ℕ} (hn : 1 ≤ n)
    (hplay : LGSPlay (initialState n) s len₀) (hnorm : IsNormalizedLGSState s)
    (hlen : higherTermMaxCount n + 5 ≤ s.length) (hc1 : s.count 1 = 0) :
    ∃ s' d₁, LGSPlay s s' d₁ ∧ IsNormalizedLGSState s' ∧ s'.length = s.length ∧
      s'.count 1 = 1 ∧ s.length - higherTermMaxCount n - 1 ≤ d₁ := by
  simpa using lgs_half_round_aux (dlen := 0) hn
    (by omega) (by omega) (by omega) rfl hplay hnorm hlen hc1

/-- **Phase 2 (Half-round 2, Tables 3-4)**: From a reachable normalized state `s` with
`higherTermMaxCount n + 5 ≤ s.length` and `s.count 1 = 1`, LGS reaches a normalized state `s''`
of length `s.length - 1` with `s''.count 1 = 0` in at least `s.length - higherTermMaxCount n - 1`
moves. -/
theorem lgs_half_round_one_to_zero {n len₀ : ℕ} {s : List ℕ} (hn : 1 ≤ n)
    (hplay : LGSPlay (initialState n) s len₀) (hnorm : IsNormalizedLGSState s)
    (hlen : higherTermMaxCount n + 5 ≤ s.length) (hc1 : s.count 1 = 1) :
    ∃ s'' d₂, LGSPlay s s'' d₂ ∧ IsNormalizedLGSState s'' ∧ s''.length = s.length - 1 ∧
      s''.count 1 = 0 ∧ s.length - higherTermMaxCount n - 1 ≤ d₂ :=
  lgs_half_round_aux (dlen := 1) hn (by omega) (by omega) (by omega) rfl hplay hnorm hlen hc1

/-- **Full Phase 2 length-reduction round**: Combining both half-rounds converts a reachable
normalized `k`-tuple with `higherTermMaxCount n + 5 ≤ k` and `count 1 = 0` into a normalized
`(k - 1)`-tuple with `count 1 = 0` in at least `2 * k - 2 * higherTermMaxCount n - 5` moves. -/
theorem lgs_reduce_length_step {n len₀ : ℕ} {s : List ℕ} (hn : 1 ≤ n)
    (hplay : LGSPlay (initialState n) s len₀) (hnorm : IsNormalizedLGSState s)
    (hlen : higherTermMaxCount n + 5 ≤ s.length) (hc1 : s.count 1 = 0) :
    ∃ s'' d, LGSPlay s s'' d ∧ IsNormalizedLGSState s'' ∧ s''.length = s.length - 1 ∧
      s''.count 1 = 0 ∧ 2 * s.length - 2 * higherTermMaxCount n - 5 ≤ d := by
  obtain ⟨s', d₁, hss', hs'_norm, hs'_len, hs'_c1, hd₁⟩ :=
    lgs_half_round_zero_to_one hn hplay hnorm hlen hc1
  obtain ⟨s'', d₂, hs's'', hs''_norm, hs''_len, hs''_c1, hd₂⟩ :=
    lgs_half_round_one_to_zero hn (lgsPlay_trans hplay hss') hs'_norm (by omega) hs'_c1
  refine ⟨s'', d₁ + d₂, lgsPlay_trans hss' hs's'', hs''_norm, by omega, hs''_c1, by omega⟩

private lemma lgs_iter_reduce_length {n len₀ : ℕ} {s : List ℕ} (hn : 1 ≤ n)
    (hplay : LGSPlay (initialState n) s len₀) (hnorm : IsNormalizedLGSState s)
    (hc1 : s.count 1 = 0) {r : ℕ} (hr : higherTermMaxCount n + 4 + r ≤ s.length) :
    ∃ s_end d, LGSPlay s s_end d ∧
      ∑ j ∈ Finset.range r, (2 * (s.length - j) - 2 * higherTermMaxCount n - 5) ≤ d := by
  induction r generalizing len₀ s with
  | zero => exact ⟨s, 0, LGSPlay.refl s, by simp⟩
  | succ r ih =>
    obtain ⟨s₁, d₁, hss₁, hs₁_norm, hs₁_len, hs₁_c1, hd₁⟩ :=
      lgs_reduce_length_step hn hplay hnorm (by omega) hc1
    obtain ⟨s_end, d₂, hs₁_end, hd₂⟩ :=
      ih (lgsPlay_trans hplay hss₁) hs₁_norm hs₁_c1 (by omega)
    refine ⟨s_end, d₁ + d₂, lgsPlay_trans hss₁ hs₁_end, ?_⟩
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hshift : ∑ k ∈ Finset.range r,
        (2 * (s.length - (k + 1)) - 2 * higherTermMaxCount n - 5) =
      ∑ k ∈ Finset.range r, (2 * (s₁.length - k) - 2 * higherTermMaxCount n - 5) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
    rw [hshift]; omega

/-- Finite combinatorial lower bound on `lgsLength n` combining Phase 1 and Phase 2. -/
theorem lgsLength_ge_phaseOne_add_sum (n : ℕ) :
    (n / 2) * (n - n / 2) +
      ∑ k ∈ Finset.Ico (higherTermMaxCount n + 5) (n / 2 + 1),
        (2 * k - 2 * higherTermMaxCount n - 5) ≤ lgsLength n := by
  by_cases hrange : higherTermMaxCount n + 5 ≤ n / 2
  · have hn : 1 ≤ n := by omega
    let s₁ := List.replicate (n % 2) 1 ++ List.replicate (n / 2) 2
    have hp1 : LGSPlay (initialState n) s₁ ((n / 2) * (n - n / 2)) := lgsPlay_phaseOne n
    have hs₁_norm : IsNormalizedLGSState s₁ := isNormalizedLGSState_phaseOneTarget n
    have hstart : ∃ s₀ len₀, (n / 2) * (n - n / 2) ≤ len₀ ∧
        LGSPlay (initialState n) s₀ len₀ ∧ IsNormalizedLGSState s₀ ∧
        s₀.length = n / 2 ∧ s₀.count 1 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · exact ⟨s₁, (n / 2) * (n - n / 2), le_rfl, hp1, hs₁_norm,
          by simp [s₁, hmod], by simp [s₁, hmod, count_one_replicate_two]⟩
      · have hs₁_len : higherTermMaxCount n + 5 ≤ s₁.length := by
          simp only [s₁, List.length_append, List.length_replicate, hmod]; omega
        obtain ⟨s₀, d₀, hs₁s₀, hs₀_norm, hs₀_len, hs₀_c1, -⟩ :=
          lgs_half_round_one_to_zero hn hp1 hs₁_norm hs₁_len
            (by simp [s₁, hmod, count_one_replicate_two])
        refine ⟨s₀, (n / 2) * (n - n / 2) + d₀, Nat.le_add_right _ _,
          lgsPlay_trans hp1 hs₁s₀, hs₀_norm, ?_, hs₀_c1⟩
        simp only [s₁, List.length_append, List.length_replicate, hmod] at hs₀_len; omega
    obtain ⟨s₀, len₀, hlen₀, hp₀, hs₀_norm, hs₀_len, hs₀_c1⟩ := hstart
    let r := n / 2 - (higherTermMaxCount n + 4)
    obtain ⟨s_end, d, hs₀_end, hd⟩ :=
      lgs_iter_reduce_length hn hp₀ hs₀_norm hs₀_c1 (r := r) (by omega)
    obtain ⟨t_sink, hplay_sink, hsink⟩ := exists_isMaximalLGSPlay s_end
    have htot := length_eq_lgsLength_of_isMaximalLGSPlay
      ⟨t_sink, lgsPlay_trans (lgsPlay_trans hp₀ hs₀_end) hplay_sink, hsink⟩
    have hsum_eq : ∑ k ∈ Finset.Ico (higherTermMaxCount n + 5) (n / 2 + 1),
        (2 * k - 2 * higherTermMaxCount n - 5) =
      ∑ j ∈ Finset.range r, (2 * (s₀.length - j) - 2 * higherTermMaxCount n - 5) := by
      have hico : Finset.Ico (higherTermMaxCount n + 5) (n / 2 + 1) =
          (Finset.range r).image (fun j ↦ n / 2 - j) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨n / 2 - k, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
      rw [hico, Finset.sum_image]
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [hs₀_len]
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at hab; omega
    rw [hsum_eq]; omega
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
    obtain ⟨t_sink, hplay_sink, hsink⟩ :=
      exists_isMaximalLGSPlay (List.replicate (n % 2) 1 ++ List.replicate (n / 2) 2)
    have htot := length_eq_lgsLength_of_isMaximalLGSPlay
      ⟨t_sink, lgsPlay_trans (lgsPlay_phaseOne n) hplay_sink, hsink⟩
    omega

/-! ### Theorem 1.10 and Corollary 1.12: Asymptotic lower bound and characterization -/

private lemma sum_ico_linear_cast (c m : ℕ) (hcm : c + 5 ≤ m) :
    ((∑ k ∈ Finset.Ico (c + 5) (m + 1), (2 * k - 2 * c - 5) : ℕ) : ℝ) =
      ((m : ℝ) - (c : ℝ) - 4) * ((m : ℝ) - (c : ℝ)) := by
  let R := m - c - 4
  have hico : Finset.Ico (c + 5) (m + 1) = (Finset.range R).image (fun j ↦ c + 5 + j) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨k - (c + 5), by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
  have hsum_nat : ∑ k ∈ Finset.Ico (c + 5) (m + 1), (2 * k - 2 * c - 5) =
      ∑ j ∈ Finset.range R, (2 * j + 5) := by
    rw [hico, Finset.sum_image]
    · exact Finset.sum_congr rfl fun j _ ↦ by omega
    · intro a _ b _ hab; dsimp only at hab; omega
  have hind : ∀ r : ℕ, ((∑ j ∈ Finset.range r, (2 * j + 5) : ℕ) : ℝ) =
      (r : ℝ) * ((r : ℝ) + 4) := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, Nat.cast_add, ih]; push_cast; ring
  have hR_cast : (R : ℝ) = (m : ℝ) - (c : ℝ) - 4 := by
    have hc : ((R + (c + 4) : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (show m - c - 4 + (c + 4) = m by omega)
    push_cast at hc; linarith
  rw [hsum_nat, hind R, hR_cast]; ring

/-- Concrete real lower bound on `lgsLength n` valid for every `n : ℕ`. -/
theorem lgsLength_ge_real_sub_log (n : ℕ) :
    (n : ℝ) ^ 2 / 2 - (n : ℝ) * (Real.log n / Real.log Real.goldenRatio) -
      (9 / 2 : ℝ) * (n : ℝ) - 1 / 2 ≤ (lgsLength n : ℝ) := by
  cases n with
  | zero =>
    have hrhs : (0 : ℝ) ≤ (lgsLength 0 : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.log_zero, sub_zero, mul_zero]
    linarith
  | succ m₀ =>
    let n := m₀ + 1
    let c := higherTermMaxCount n
    let m := n / 2
    have hc_log : (c : ℝ) ≤ Real.log (n : ℝ) / Real.log Real.goldenRatio :=
      higherTermMaxCount_cast_le_log (by omega)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog_mul : (n : ℝ) * (c : ℝ) ≤
        (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) :=
      mul_le_mul_of_nonneg_left hc_log hn_nonneg
    by_cases hcm : c + 5 ≤ m
    · have hcomb : ((m * (n - m) +
          ∑ k ∈ Finset.Ico (c + 5) (m + 1), (2 * k - 2 * c - 5) : ℕ) : ℝ) ≤
          (lgsLength n : ℝ) := by exact_mod_cast lgsLength_ge_phaseOne_add_sum n
      rw [Nat.cast_add, sum_ico_linear_cast c m hcm, Nat.cast_mul,
        Nat.cast_sub (Nat.div_le_self n 2)] at hcomb
      have h2m_le : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      have hn_le_2m1 : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * m + 1 by omega)
      have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsq_bound : (n : ℝ) ^ 2 / 2 - (5 / 2 : ℝ) * (n : ℝ) - 1 / 2 ≤
          (m : ℝ) * ((n : ℝ) - (m : ℝ)) + (m : ℝ) ^ 2 - 4 * (m : ℝ) := by nlinarith
      have hcross : 2 * (m : ℝ) * (c : ℝ) ≤ (n : ℝ) * (c : ℝ) :=
        mul_le_mul_of_nonneg_right h2m_le hc_nonneg
      have hcsq : (0 : ℝ) ≤ (c : ℝ) ^ 2 + 4 * (c : ℝ) := by nlinarith
      dsimp only [n] at hcomb hsq_bound hlog_mul hcross ⊢
      linarith
    · have hn_le : (n : ℝ) ≤ 2 * (c : ℝ) + 9 := by exact_mod_cast (show n ≤ 2 * c + 9 by omega)
      have hquad : (n : ℝ) ^ 2 / 2 - (n : ℝ) * (c : ℝ) ≤ (9 / 2 : ℝ) * (n : ℝ) := by nlinarith
      have hrhs : (0 : ℝ) ≤ (lgsLength n : ℝ) := Nat.cast_nonneg _
      dsimp only [n] at hquad hlog_mul hrhs ⊢
      linarith

private lemma isLittleO_linear_log_mul_log :
    (fun n : ℕ ↦ -((9 / 2 : ℝ) * (n : ℝ) + 1 / 2)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * (Real.log n / Real.log Real.goldenRatio)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
      5 * Real.log Real.goldenRatio / c ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlog_ev, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have h5 : (5 : ℝ) ≤ c * (Real.log (n : ℝ) / Real.log Real.goldenRatio) := by
    rw [← mul_div_assoc, le_div_iff₀ hlogφ]
    linarith [(div_le_iff₀ hc).mp hn]
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hn0 (div_nonneg (Real.log_natCast_nonneg n) hlogφ.le))]
  nlinarith

/-- **Theorem 1.10 (`thm:lower-bound-termination`)**: The Long Game Strategy takes at least
`n ^ 2 / 2 - n * log_φ n + o(n * log_φ n)` moves as `n → ∞`. -/
theorem lower_bound_termination :
    ∃ err : ℕ → ℝ,
      err =o[Filter.atTop] (fun n ↦ (n : ℝ) * (Real.log n / Real.log Real.goldenRatio)) ∧
      ∀ n : ℕ, (n : ℝ) ^ 2 / 2 - (n : ℝ) * (Real.log n / Real.log Real.goldenRatio) +
        err n ≤ (lgsLength n : ℝ) := by
  refine ⟨fun n ↦ -((9 / 2 : ℝ) * (n : ℝ) + 1 / 2), isLittleO_linear_log_mul_log, fun n ↦ ?_⟩
  have h := lgsLength_ge_real_sub_log n
  dsimp only
  linarith

private lemma isLittleO_mul_log_sq :
    (fun n : ℕ ↦ (n : ℝ) * (Real.log n / Real.log Real.goldenRatio)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 / 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog_id := Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop
    (show 0 < c * Real.log Real.goldenRatio / 2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog_id,
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  rw [Real.norm_eq_abs, abs_of_nonneg hlog0, id_eq, Real.norm_eq_abs, abs_of_nonneg hn0] at hn
  have hdiv : Real.log (n : ℝ) / Real.log Real.goldenRatio ≤ (c / 2) * (n : ℝ) := by
    rw [div_le_iff₀ hlogφ]; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn0 (div_nonneg hlog0 hlogφ.le)),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

private lemma eventually_maxGameLength_sub_half_sq_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 16 : ℝ) * ((n : ℝ) * (Real.log n / Real.log Real.goldenRatio)) ≤
        (n : ℝ) ^ 2 / 2 - (maxGameLength n : ℝ) ∧
      (n : ℝ) ^ 2 / 2 - (maxGameLength n : ℝ) ≤
        2 * ((n : ℝ) * (Real.log n / Real.log Real.goldenRatio)) := by
  let C : ℝ := 21 / 8 + Real.log 2 / (8 * Real.log Real.goldenRatio)
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hC0 : 0 ≤ C := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    positivity
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (16 * C + 5) * Real.log Real.goldenRatio ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlog_ev, Filter.eventually_ge_atTop (1 : ℕ)] with n hlogn hn1
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog_div : 16 * C + 5 ≤ Real.log (n : ℝ) / Real.log Real.goldenRatio := by
    rw [le_div_iff₀ hlogφ]; exact hlogn
  have hlow : (n : ℝ) ^ 2 / 2 - (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) -
      (9 / 2 : ℝ) * (n : ℝ) - 1 / 2 ≤ (maxGameLength n : ℝ) := by
    have h1 := lgsLength_ge_real_sub_log n
    have h2 : (lgsLength n : ℝ) ≤ (maxGameLength n : ℝ) := by
      exact_mod_cast lgsLength_le_maxGameLength n
    linarith
  have hup : (maxGameLength n : ℝ) ≤ (n : ℝ) ^ 2 / 2 -
      (1 / 8 : ℝ) * (n : ℝ) * (Real.log n / Real.log Real.goldenRatio) + C * (n : ℝ) :=
    maxGameLength_le_real_sub_one_eighth n
  have hlin : (9 / 2 : ℝ) * (n : ℝ) + 1 / 2 ≤
      (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) := by nlinarith
  have hClin : C * (n : ℝ) ≤
      (1 / 16 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio)) := by nlinarith
  constructor <;> linarith

/-- **Corollary 1.12 (First part, `cor:bound-termination`)**: The maximal game length satisfies
`M(n) ~ n ^ 2 / 2` as `n → ∞`. -/
theorem maxGameLength_asymp :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (maxGameLength n : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ 2 / 2) := by
  change (fun n : ℕ ↦ (maxGameLength n : ℝ) - (n : ℝ) ^ 2 / 2) =o[Filter.atTop]
    (fun n : ℕ ↦ (n : ℝ) ^ 2 / 2)
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  refine (Asymptotics.IsBigO.of_bound 2 ?_).trans_isLittleO isLittleO_mul_log_sq
  filter_upwards [eventually_maxGameLength_sub_half_sq_bounds] with n ⟨hlo, hhi⟩
  have hterm : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) :=
    mul_nonneg (Nat.cast_nonneg n) (div_nonneg (Real.log_natCast_nonneg n) hlogφ.le)
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith),
    Real.norm_eq_abs, abs_of_nonneg hterm]
  exact hhi

/-- **Corollary 1.12 (Second part, `cor:bound-termination`)**: The deviation of the maximal game
length from `n ^ 2 / 2` satisfies `n ^ 2 / 2 - M(n) = Θ(n * log_φ n)` as `n → ∞`. -/
theorem maxGameLength_sub_half_sq_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ ↦ (n : ℝ) ^ 2 / 2 - (maxGameLength n : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * (Real.log n / Real.log Real.goldenRatio)) := by
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  refine ⟨Asymptotics.IsBigO.of_bound 2 ?_, Asymptotics.IsBigO.of_bound 16 ?_⟩
  · filter_upwards [eventually_maxGameLength_sub_half_sq_bounds] with n ⟨hlo, hhi⟩
    have hterm : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) :=
      mul_nonneg (Nat.cast_nonneg n) (div_nonneg (Real.log_natCast_nonneg n) hlogφ.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs, abs_of_nonneg hterm]
    exact hhi
  · filter_upwards [eventually_maxGameLength_sub_half_sq_bounds] with n ⟨hlo, _⟩
    have hterm : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) :=
      mul_nonneg (Nat.cast_nonneg n) (div_nonneg (Real.log_natCast_nonneg n) hlogφ.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hterm, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

end Papers.arxiv_2508_20222
