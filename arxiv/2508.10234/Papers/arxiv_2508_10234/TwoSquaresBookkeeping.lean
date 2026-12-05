module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "An Unimaginative Proof of
   Fermat's Two Squares Theorem", arXiv:2508.10234 (v1), https://arxiv.org/abs/2508.10234.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2508_10234.TwoSquaresSequence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bookkeeping Proof of Fermat's Two Squares Theorem

This module completes the bookkeeping proof of Fermat's two squares theorem from
`main.tex` (`arXiv:2508.10234v1`, lines 38–43 and 53–66) on top
of `Papers.arxiv_2508_10234.TwoSquaresSequence`:

1. **Uniqueness (`R < y_1`)**: if `y_1 ≤ R`, then `0 < y_1 - y_0 < R`, `0 < x_0 - x_1 < R`, and
   `(y_1 - y_0)^2 + (x_0 - x_1)^2 = p = 2p - 2(x_0 x_1 + y_0 y_1)`, contradicting oddness of `p`.
2. **Existence (`y_0 ≤ R`)**: the `R + 1` consecutive differences of `0 < y_0 < ... < y_{R-1} < p`
   sum to `p < (R + 1)^2`, so at least one difference is `≤ R` (repairing the source text's
   pigeonhole slip `< R`); checking the terminal and adjacent difference cases yields `y_0 ≤ R`
   (and `exists_yDiff_lt_sqrt` verifies that `< R` holds for the actual modular sequence).
3. **Main theorem**: `fermat_two_squares` (unordered pair uniqueness),
   `fermat_two_squares_unique_ordered` (`∃! (a, b)` with `0 < a ≤ b`), and
   `fermat_two_squares_unique_sym2` (`∃! s : Sym2 ℕ`).

## Main declarations

- `Papers.arxiv_2508_10234.sqrt_lt_ySeq_one`: uniqueness step `p.sqrt < ySeq 1`.
- `Papers.arxiv_2508_10234.yExt`, `Papers.arxiv_2508_10234.yDiff`,
  `Papers.arxiv_2508_10234.yDiff_pos`, `Papers.arxiv_2508_10234.sum_yDiff_eq_prime`,
  `Papers.arxiv_2508_10234.exists_yDiff_le_sqrt`: extended sequence and consecutive-difference
  pigeonhole bound.
- `Papers.arxiv_2508_10234.ySeq_zero_le_sqrt`,
  `Papers.arxiv_2508_10234.exists_yDiff_lt_sqrt`: existence step `ySeq 0 ≤ p.sqrt` and strict
  difference verification.
- `Papers.arxiv_2508_10234.fermat_two_squares`,
  `Papers.arxiv_2508_10234.fermat_two_squares_unique_ordered`,
  `Papers.arxiv_2508_10234.fermat_two_squares_unique_sym2`: Fermat's two squares theorem.

## Source correspondence

- `main.tex`, lines 38–43 (`\begin{theorem}`):
  `fermat_two_squares`, `fermat_two_squares_unique_ordered`, `fermat_two_squares_unique_sym2`.
- `main.tex`, lines 53–56: `sqrt_lt_ySeq_one`.
- `main.tex`, lines 57–66: `yExt`, `yDiff`, `sum_yDiff_eq_prime`,
  `exists_yDiff_le_sqrt`, `ySeq_zero_le_sqrt`, `exists_yDiff_lt_sqrt`.

Note that at `main.tex:57-59`, the pigeonhole claim that the sum of the `R + 1` consecutive
differences equaling `p` implies one difference is `< R` does not hold from the sum alone whenever
`R(R + 1) < p < (R + 1)^2` (first occurring at `p = 13, R = 3`). Here `exists_yDiff_le_sqrt`
establishes the sharp pigeonhole bound `≤ R` from `p < (R + 1)^2`, under which `ySeq_zero_le_sqrt`
executes all remaining cases faithfully; `exists_yDiff_lt_sqrt` also verifies that `< R` does
hold for the paper's actual modular sequence `ySeq`.
-/

public section

namespace Papers.arxiv_2508_10234

/-! ### Uniqueness (`R < y_1`) and Existence (`y_0 ≤ R`) -/

/-- **Uniqueness step (`R < y_1`)**: if `y_0 < y_1 ≤ R`, then `(y_1 - y_0)^2 + (x_0 - x_1)^2 = p`
equals `2p - 2(x_0 x_1 + y_0 y_1)`, contradicting that `p ≡ 1 (mod 4)` is odd. -/
theorem sqrt_lt_ySeq_one {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    p.sqrt <
      ySeq hp hp4 hu ⟨1, lt_of_lt_of_le one_lt_two (two_le_sqrt_of_prime_mod_four hp hp4)⟩ := by
  have h2R := two_le_sqrt_of_prime_mod_four hp hp4
  let i0 : Fin p.sqrt := ⟨0, lt_of_lt_of_le zero_lt_two h2R⟩
  let i1 : Fin p.sqrt := ⟨1, lt_of_lt_of_le one_lt_two h2R⟩
  by_contra hle1
  push Not at hle1
  have hy01 : ySeq hp hp4 hu i0 < ySeq hp hp4 hu i1 :=
    ySeq_strictMono hp hp4 hu (Fin.mk_lt_mk.mpr zero_lt_one)
  have h0le : ySeq hp hp4 hu i0 ≤ p.sqrt := le_trans (le_of_lt hy01) hle1
  have heq0 := xSeq_sq_add_ySeq_sq_eq_of_le hp hp4 hu h0le
  have heq1 := xSeq_sq_add_ySeq_sq_eq_of_le hp hp4 hu hle1
  have hb0 := ySeq_mem_bounds_and_xSeq hp hp4 hu i0
  have hb1 := ySeq_mem_bounds_and_xSeq hp hp4 hu i1
  set x₀ := xSeq hp hp4 hu i0
  set y₀ := ySeq hp hp4 hu i0
  set x₁ := xSeq hp hp4 hu i1
  set y₁ := ySeq hp hp4 hu i1
  have hx10 : x₁ < x₀ := by nlinarith
  set dy := y₁ - y₀
  set dx := x₀ - x₁
  have hdy_pos : 0 < dy := Nat.sub_pos_of_lt hy01
  have hdx_pos : 0 < dx := Nat.sub_pos_of_lt hx10
  have hdy_lt : dy < p.sqrt := by omega
  have hdx_lt : dx < p.sqrt := by omega
  have hsq_u : (u : ZMod p) ^ 2 = -1 := zmod_sq_eq_neg_one_of_dvd hu
  have hdx_mod : (dx : ZMod p) = (u : ZMod p) * (dy : ZMod p) := by
    have hy0_z : (y₀ : ZMod p) = (u : ZMod p) * (x₀ : ZMod p) := by
      rw [← hb0.2.2.2.2, yVal_zmod hp]
    have hy1_z : (y₁ : ZMod p) = (u : ZMod p) * (x₁ : ZMod p) := by
      rw [← hb1.2.2.2.2, yVal_zmod hp]
    rw [Nat.cast_sub (le_of_lt hx10), Nat.cast_sub (le_of_lt hy01), hy0_z, hy1_z]
    calc
      (x₀ : ZMod p) - (x₁ : ZMod p)
          = -((-1 : ZMod p) * ((x₀ : ZMod p) - (x₁ : ZMod p))) := by ring
      _ = -((u : ZMod p) ^ 2 * ((x₀ : ZMod p) - (x₁ : ZMod p))) := by rw [hsq_u]
      _ = (u : ZMod p) * ((u : ZMod p) * (x₁ : ZMod p) - (u : ZMod p) * (x₀ : ZMod p)) := by ring
  have hnew : dy ^ 2 + dx ^ 2 = p :=
    eq_sq_add_sq_of_le_sqrt_of_zmod hp hu hdy_pos (le_of_lt hdy_lt) hdx_pos (le_of_lt hdx_lt)
      hdx_mod
  have heven_z : ((dy ^ 2 + dx ^ 2 : ℕ) : ℤ) + 2 * ((x₀ : ℤ) * x₁ + y₀ * y₁) = 2 * (p : ℤ) := by
    have hdyz : (dy : ℤ) = (y₁ : ℤ) - y₀ := by exact_mod_cast Nat.cast_sub (le_of_lt hy01)
    have hdxz : (dx : ℤ) = (x₀ : ℤ) - x₁ := by exact_mod_cast Nat.cast_sub (le_of_lt hx10)
    have h0z : (x₀ : ℤ) ^ 2 + y₀ ^ 2 = p := by exact_mod_cast heq0
    have h1z : (x₁ : ℤ) ^ 2 + y₁ ^ 2 = p := by exact_mod_cast heq1
    push_cast
    rw [hdyz, hdxz]
    linear_combination h0z + h1z
  have heven : dy ^ 2 + dx ^ 2 + 2 * (x₀ * x₁ + y₀ * y₁) = 2 * p := by exact_mod_cast heven_z
  rw [hnew] at heven
  omega

/-- Extended boundary sequence `0 = yExt 0 < y_0 < ... < y_{R-1} < yExt (R + 1) = p`. -/
noncomputable def yExt {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    (i : Fin (p.sqrt + 2)) : ℕ :=
  if h0 : i.1 = 0 then 0
  else if hR : i.1 ≤ p.sqrt then ySeq hp hp4 hu ⟨i.1 - 1, by omega⟩
  else p

/-- Definitional unfolding of `yExt`. -/
theorem yExt_def {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    (i : Fin (p.sqrt + 2)) :
    yExt hp hp4 hu i =
      if h0 : i.1 = 0 then 0
      else if hR : i.1 ≤ p.sqrt then ySeq hp hp4 hu ⟨i.1 - 1, by omega⟩
      else p := by
  unfold yExt
  rfl

/-- Consecutive differences of `yExt` (`R + 1` positive integers summing to `p`). -/
noncomputable def yDiff {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    (i : Fin (p.sqrt + 1)) : ℕ :=
  yExt hp hp4 hu i.succ - yExt hp hp4 hu i.castSucc

/-- Definitional unfolding of `yDiff`. -/
theorem yDiff_def {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    (i : Fin (p.sqrt + 1)) :
    yDiff hp hp4 hu i = yExt hp hp4 hu i.succ - yExt hp hp4 hu i.castSucc := by
  unfold yDiff
  rfl

private lemma yExt_zero {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    yExt hp hp4 hu 0 = 0 := by
  simp [yExt]

private lemma yExt_last {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    yExt hp hp4 hu ⟨p.sqrt + 1, by omega⟩ = p := by
  simp [yExt]

private lemma yExt_mid {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkR : k ≤ p.sqrt) :
    yExt hp hp4 hu ⟨k, by omega⟩ = ySeq hp hp4 hu ⟨k - 1, by omega⟩ := by
  have hk0 : k ≠ 0 := by omega
  simp [yExt, hk0, hkR]

private lemma yExt_strictMono {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    StrictMono (yExt hp hp4 hu) := by
  intro a b hab
  have hlt : a.1 < b.1 := hab
  by_cases ha0 : a.1 = 0
  · have hb0 : b.1 ≠ 0 := by omega
    by_cases hbR : b.1 ≤ p.sqrt
    · have hyb := (ySeq_mem_bounds_and_xSeq hp hp4 hu ⟨b.1 - 1, by omega⟩).1
      simp only [yExt, ha0, ↓reduceDIte, hb0, hbR]
      omega
    · simp only [yExt, ha0, ↓reduceDIte, hb0, hbR]
      exact hp.pos
  · have hb0 : b.1 ≠ 0 := by omega
    by_cases hbR : b.1 ≤ p.sqrt
    · have haR : a.1 ≤ p.sqrt := by omega
      simp only [yExt, ha0, ↓reduceDIte, haR, hb0, hbR]
      exact ySeq_strictMono hp hp4 hu (by change a.1 - 1 < b.1 - 1; omega)
    · by_cases haR : a.1 ≤ p.sqrt
      · have hyb := (ySeq_mem_bounds_and_xSeq hp hp4 hu ⟨a.1 - 1, by omega⟩).2.1
        simp only [yExt, ha0, ↓reduceDIte, haR, hb0, hbR]
        exact hyb
      · omega

/-- Every consecutive difference `yDiff hp hp4 hu i` is strictly positive. -/
theorem yDiff_pos {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    (i : Fin (p.sqrt + 1)) :
    0 < yDiff hp hp4 hu i :=
  Nat.sub_pos_of_lt (yExt_strictMono hp hp4 hu Fin.castSucc_lt_succ)

/-- Telescoping sum of the `R + 1` consecutive differences equals `p`. -/
theorem sum_yDiff_eq_prime {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    ∑ i : Fin (p.sqrt + 1), yDiff hp hp4 hu i = p := by
  have hmono : Monotone (yExt hp hp4 hu) := (yExt_strictMono hp hp4 hu).monotone
  have hsum : ∀ n (hn : n ≤ p.sqrt + 1),
      ∑ i : Fin n, (yExt hp hp4 hu ⟨i.1 + 1, by omega⟩ - yExt hp hp4 hu ⟨i.1, by omega⟩) =
        yExt hp hp4 hu ⟨n, by omega⟩ - yExt hp hp4 hu 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have ih' := ih (Nat.le_of_succ_le hn)
      have hle1 : yExt hp hp4 hu 0 ≤ yExt hp hp4 hu ⟨k, by omega⟩ :=
        hmono (Fin.zero_le _)
      have hle2 : yExt hp hp4 hu ⟨k, by omega⟩ ≤ yExt hp hp4 hu ⟨k + 1, by omega⟩ :=
        hmono (by change k ≤ k + 1; omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  have h1 := hsum (p.sqrt + 1) le_rfl
  rw [yExt_last hp hp4 hu, yExt_zero hp hp4 hu, Nat.sub_zero] at h1
  calc
    ∑ i : Fin (p.sqrt + 1), yDiff hp hp4 hu i
        = ∑ i : Fin (p.sqrt + 1),
          (yExt hp hp4 hu ⟨i.1 + 1, by omega⟩ - yExt hp hp4 hu ⟨i.1, by omega⟩) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = p := h1

/-- Repaired pigeonhole step: since `(R + 1) ^ 2 > p`, at least one of the `R + 1` differences
satisfies `yDiff i ≤ p.sqrt`. -/
theorem exists_yDiff_le_sqrt {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) :
    ∃ i : Fin (p.sqrt + 1), yDiff hp hp4 hu i ≤ p.sqrt := by
  by_contra hnone
  push Not at hnone
  have hge : ∀ i : Fin (p.sqrt + 1), p.sqrt + 1 ≤ yDiff hp hp4 hu i := fun i ↦ hnone i
  have hsum_le : (p.sqrt + 1) ^ 2 ≤ ∑ i : Fin (p.sqrt + 1), yDiff hp hp4 hu i := by
    calc
      (p.sqrt + 1) ^ 2 = ∑ _i : Fin (p.sqrt + 1), (p.sqrt + 1) := by simp [sq]
      _ ≤ ∑ i : Fin (p.sqrt + 1), yDiff hp hp4 hu i := Finset.sum_le_sum fun i _ ↦ hge i
  rw [sum_yDiff_eq_prime hp hp4 hu] at hsum_le
  have hlt : p < (p.sqrt + 1) ^ 2 := by simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' p
  omega

private lemma yDiff_zero_eq {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    yDiff hp hp4 hu 0 =
      ySeq hp hp4 hu ⟨0, lt_of_lt_of_le zero_lt_two (two_le_sqrt_of_prime_mod_four hp hp4)⟩ := by
  have h2R := two_le_sqrt_of_prime_mod_four hp hp4
  rw [yDiff]
  have hs : (0 : Fin (p.sqrt + 1)).succ = ⟨1, by omega⟩ := rfl
  have hc : (0 : Fin (p.sqrt + 1)).castSucc = 0 := rfl
  rw [hs, hc, yExt_zero hp hp4 hu, Nat.sub_zero, yExt_mid hp hp4 hu le_rfl (by omega)]

private lemma yDiff_last_eq {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    yDiff hp hp4 hu ⟨p.sqrt, Nat.lt_succ_self _⟩ =
      p - ySeq hp hp4 hu ⟨p.sqrt - 1, by
        have := two_le_sqrt_of_prime_mod_four hp hp4; omega⟩ := by
  have h2R := two_le_sqrt_of_prime_mod_four hp hp4
  rw [yDiff]
  have hs : (⟨p.sqrt, Nat.lt_succ_self _⟩ : Fin (p.sqrt + 1)).succ = ⟨p.sqrt + 1, by omega⟩ := rfl
  have hc : (⟨p.sqrt, Nat.lt_succ_self _⟩ : Fin (p.sqrt + 1)).castSucc = ⟨p.sqrt, by omega⟩ := rfl
  rw [hs, hc, yExt_last hp hp4 hu, yExt_mid hp hp4 hu (by omega) le_rfl]

private lemma yDiff_mid_eq {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1)
    {k : ℕ} (hk0 : k ≠ 0) (hklt : k < p.sqrt) :
    yDiff hp hp4 hu ⟨k, by omega⟩ =
      ySeq hp hp4 hu ⟨k, hklt⟩ - ySeq hp hp4 hu ⟨k - 1, by omega⟩ := by
  rw [yDiff]
  have hs : (⟨k, by omega⟩ : Fin (p.sqrt + 1)).succ = ⟨k + 1, by omega⟩ := rfl
  have hc : (⟨k, by omega⟩ : Fin (p.sqrt + 1)).castSucc = ⟨k, by omega⟩ := rfl
  rw [hs, hc, yExt_mid hp hp4 hu (by omega) (by omega), yExt_mid hp hp4 hu (by omega) (by omega)]
  rfl

/-- **Existence step (`y_0 ≤ R`)**: checking all `R + 1` difference cases under `yDiff i ≤ R`
gives `ySeq 0 ≤ p.sqrt`. -/
theorem ySeq_zero_le_sqrt {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    ySeq hp hp4 hu ⟨0, lt_of_lt_of_le zero_lt_two (two_le_sqrt_of_prime_mod_four hp hp4)⟩ ≤
      p.sqrt := by
  have h2R := two_le_sqrt_of_prime_mod_four hp hp4
  let i0 : Fin p.sqrt := ⟨0, lt_of_lt_of_le zero_lt_two h2R⟩
  have hmono := ySeq_strictMono hp hp4 hu
  obtain ⟨k, hk⟩ := exists_yDiff_le_sqrt hp hp4 hu
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    rw [hk_eq, yDiff_zero_eq hp hp4 hu] at hk
    exact hk
  · by_cases hkR : k.1 = p.sqrt
    · have hk_eq : k = ⟨p.sqrt, Nat.lt_succ_self _⟩ := Fin.ext hkR
      rw [hk_eq, yDiff_last_eq hp hp4 hu] at hk
      let ilast : Fin p.sqrt := ⟨p.sqrt - 1, by omega⟩
      have hbl := ySeq_mem_bounds_and_xSeq hp hp4 hu ilast
      have hd1 : 1 ≤ p - ySeq hp hp4 hu ilast := by omega
      obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu hd1 hk
      have hbj := ySeq_mem_bounds_and_xSeq hp hp4 hu j
      have hyj : ySeq hp hp4 hu j = xSeq hp hp4 hu ilast := by
        have hlt_p := sqrt_lt_prime_of_mod_four hp hp4
        have hsq_u : (u : ZMod p) ^ 2 = -1 := zmod_sq_eq_neg_one_of_dvd hu
        have hmodz : (ySeq hp hp4 hu j : ZMod p) = (xSeq hp hp4 hu ilast : ZMod p) := by
          have hy_last : (ySeq hp hp4 hu ilast : ZMod p) =
              (u : ZMod p) * (xSeq hp hp4 hu ilast : ZMod p) := by
            rw [← hbl.2.2.2.2, yVal_zmod hp]
          rw [← hbj.2.2.2.2, yVal_zmod hp, hj, Nat.cast_sub (le_of_lt hbl.2.1),
            ZMod.natCast_self, zero_sub, hy_last]
          calc
            (u : ZMod p) * -((u : ZMod p) * (xSeq hp hp4 hu ilast : ZMod p))
                = -((u : ZMod p) ^ 2) * (xSeq hp hp4 hu ilast : ZMod p) := by ring
            _ = -(-1 : ZMod p) * (xSeq hp hp4 hu ilast : ZMod p) := by rw [hsq_u]
            _ = (xSeq hp hp4 hu ilast : ZMod p) := by ring
        have hv := congrArg ZMod.val hmodz
        rwa [ZMod.val_natCast_of_lt hbj.2.1, ZMod.val_natCast_of_lt (by omega)] at hv
      calc
        ySeq hp hp4 hu i0 ≤ ySeq hp hp4 hu j := hmono.monotone (show i0 ≤ j from Nat.zero_le j.1)
        _ = xSeq hp hp4 hu ilast := hyj
        _ ≤ p.sqrt := hbl.2.2.2.1
    · have hklt : k.1 < p.sqrt := by omega
      have hk_eq : k = ⟨k.1, by omega⟩ := Fin.ext rfl
      rw [hk_eq, yDiff_mid_eq hp hp4 hu hk0 hklt] at hk
      let ia : Fin p.sqrt := ⟨k.1 - 1, by omega⟩
      let ib : Fin p.sqrt := ⟨k.1, hklt⟩
      have hba := ySeq_mem_bounds_and_xSeq hp hp4 hu ia
      have hbb := ySeq_mem_bounds_and_xSeq hp hp4 hu ib
      have hiab : ySeq hp hp4 hu ia < ySeq hp hp4 hu ib := hmono (by change k.1 - 1 < k.1; omega)
      have hlt_p := sqrt_lt_prime_of_mod_four hp hp4
      have hsq_u : (u : ZMod p) ^ 2 = -1 := zmod_sq_eq_neg_one_of_dvd hu
      have hya_z : (ySeq hp hp4 hu ia : ZMod p) = (u : ZMod p) * (xSeq hp hp4 hu ia : ZMod p) := by
        rw [← hba.2.2.2.2, yVal_zmod hp]
      have hyb_z : (ySeq hp hp4 hu ib : ZMod p) = (u : ZMod p) * (xSeq hp hp4 hu ib : ZMod p) := by
        rw [← hbb.2.2.2.2, yVal_zmod hp]
      have hne_x : xSeq hp hp4 hu ia ≠ xSeq hp hp4 hu ib := by
        intro heq
        have hy_eq : ySeq hp hp4 hu ia = ySeq hp hp4 hu ib := by
          rw [← hba.2.2.2.2, ← hbb.2.2.2.2, heq]
        omega
      rcases lt_or_gt_of_ne hne_x with hxab | hxba
      · have hdx1 : 1 ≤ xSeq hp hp4 hu ib - xSeq hp hp4 hu ia := by omega
        have hdxR : xSeq hp hp4 hu ib - xSeq hp hp4 hu ia ≤ p.sqrt := by omega
        obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu hdx1 hdxR
        have hbj := ySeq_mem_bounds_and_xSeq hp hp4 hu j
        have hyj : ySeq hp hp4 hu j = ySeq hp hp4 hu ib - ySeq hp hp4 hu ia := by
          have hmodz : (ySeq hp hp4 hu j : ZMod p) =
              ((ySeq hp hp4 hu ib - ySeq hp hp4 hu ia : ℕ) : ZMod p) := by
            rw [← hbj.2.2.2.2, yVal_zmod hp, hj,
              Nat.cast_sub (le_of_lt hxab), Nat.cast_sub (le_of_lt hiab),
              hyb_z, hya_z]
            ring
          have hv := congrArg ZMod.val hmodz
          rwa [ZMod.val_natCast_of_lt hbj.2.1, ZMod.val_natCast_of_lt (by omega)] at hv
        calc
          ySeq hp hp4 hu i0 ≤ ySeq hp hp4 hu j := hmono.monotone (show i0 ≤ j from Nat.zero_le j.1)
          _ = ySeq hp hp4 hu ib - ySeq hp hp4 hu ia := hyj
          _ ≤ p.sqrt := hk
      · have hdy1 : 1 ≤ ySeq hp hp4 hu ib - ySeq hp hp4 hu ia := by omega
        obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu hdy1 hk
        have hbj := ySeq_mem_bounds_and_xSeq hp hp4 hu j
        have hyj : ySeq hp hp4 hu j = xSeq hp hp4 hu ia - xSeq hp hp4 hu ib := by
          have hmodz : (ySeq hp hp4 hu j : ZMod p) =
              ((xSeq hp hp4 hu ia - xSeq hp hp4 hu ib : ℕ) : ZMod p) := by
            rw [← hbj.2.2.2.2, yVal_zmod hp, hj,
              Nat.cast_sub (le_of_lt hiab), Nat.cast_sub (le_of_lt hxba),
              hyb_z, hya_z]
            calc
              (u : ZMod p) * ((u : ZMod p) * (xSeq hp hp4 hu ib : ZMod p) -
                  (u : ZMod p) * (xSeq hp hp4 hu ia : ZMod p))
                  = (u : ZMod p) ^ 2 * ((xSeq hp hp4 hu ib : ZMod p) -
                      (xSeq hp hp4 hu ia : ZMod p)) := by ring
              _ = (-1 : ZMod p) * ((xSeq hp hp4 hu ib : ZMod p) -
                    (xSeq hp hp4 hu ia : ZMod p)) := by rw [hsq_u]
              _ = (xSeq hp hp4 hu ia : ZMod p) - (xSeq hp hp4 hu ib : ZMod p) := by ring
          have hv := congrArg ZMod.val hmodz
          rwa [ZMod.val_natCast_of_lt hbj.2.1, ZMod.val_natCast_of_lt (by omega)] at hv
        calc
          ySeq hp hp4 hu i0 ≤ ySeq hp hp4 hu j := hmono.monotone (show i0 ≤ j from Nat.zero_le j.1)
          _ = xSeq hp hp4 hu ia - xSeq hp hp4 hu ib := hyj
          _ ≤ p.sqrt := by omega

/-- For the actual modular sequence `ySeq`, at least one of the `R + 1` differences is even
strictly less than `R`. -/
theorem exists_yDiff_lt_sqrt {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hu : p ∣ u ^ 2 + 1) :
    ∃ i : Fin (p.sqrt + 1), yDiff hp hp4 hu i < p.sqrt := by
  have h2R := two_le_sqrt_of_prime_mod_four hp hp4
  let i0 : Fin p.sqrt := ⟨0, lt_of_lt_of_le zero_lt_two h2R⟩
  have hy0le := ySeq_zero_le_sqrt hp hp4 hu
  rcases lt_or_eq_of_le hy0le with hlt0 | heq0
  · refine ⟨0, ?_⟩
    rwa [yDiff_zero_eq hp hp4 hu]
  · refine ⟨⟨p.sqrt, Nat.lt_succ_self _⟩, ?_⟩
    rw [yDiff_last_eq hp hp4 hu]
    let ilast : Fin p.sqrt := ⟨p.sqrt - 1, by omega⟩
    have hb0 := ySeq_mem_bounds_and_xSeq hp hp4 hu i0
    have hbl := ySeq_mem_bounds_and_xSeq hp hp4 hu ilast
    have hlt_p := sqrt_lt_prime_of_mod_four hp hp4
    have hx0_lt : xSeq hp hp4 hu i0 < p.sqrt := by
      have heq := xSeq_sq_add_ySeq_sq_eq_of_le hp hp4 hu hy0le
      rw [heq0] at heq
      have hne : xSeq hp hp4 hu i0 ≠ p.sqrt := by
        intro hxs
        rw [hxs] at heq
        have hdvd : 2 ∣ p := ⟨p.sqrt ^ 2, by linarith⟩
        have h5 := five_le_of_prime_mod_four_eq_one hp hp4
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
      omega
    obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu (by omega : 1 ≤ p.sqrt) le_rfl
    have hbj := ySeq_mem_bounds_and_xSeq hp hp4 hu j
    have hyj : ySeq hp hp4 hu j = p - xSeq hp hp4 hu i0 := by
      have hsq_u : (u : ZMod p) ^ 2 = -1 := zmod_sq_eq_neg_one_of_dvd hu
      have hy0_z : (ySeq hp hp4 hu i0 : ZMod p) =
          (u : ZMod p) * (xSeq hp hp4 hu i0 : ZMod p) := by
        rw [← hb0.2.2.2.2, yVal_zmod hp]
      have hmodz : (ySeq hp hp4 hu j : ZMod p) = ((p - xSeq hp hp4 hu i0 : ℕ) : ZMod p) := by
        rw [← hbj.2.2.2.2, yVal_zmod hp, hj, ← heq0, hy0_z,
          Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        calc
          (u : ZMod p) * ((u : ZMod p) * (xSeq hp hp4 hu i0 : ZMod p))
              = (u : ZMod p) ^ 2 * (xSeq hp hp4 hu i0 : ZMod p) := by ring
          _ = -1 * (xSeq hp hp4 hu i0 : ZMod p) := by rw [hsq_u]
          _ = -(xSeq hp hp4 hu i0 : ZMod p) := by ring
      have hv := congrArg ZMod.val hmodz
      rwa [ZMod.val_natCast_of_lt hbj.2.1, ZMod.val_natCast_of_lt (by omega)] at hv
    have hj_le : ySeq hp hp4 hu j ≤ ySeq hp hp4 hu ilast := by
      apply (ySeq_strictMono hp hp4 hu).monotone
      change j.1 ≤ p.sqrt - 1
      omega
    change p - ySeq hp hp4 hu ilast < p.sqrt
    rw [hyj] at hj_le
    omega

/-! ### Main Theorem: Fermat's Two Squares Theorem -/

/-- **Fermat's Two Squares Theorem** (`main.tex`, Theorem): every prime `p ≡ 1 (mod 4)` can be
uniquely expressed (up to swapping `a` and `b`) as `p = a ^ 2 + b ^ 2` with positive integers
`a, b`. -/
theorem fermat_two_squares {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + b ^ 2 ∧
      ∀ a' b' : ℕ, 0 < a' → 0 < b' → p = a' ^ 2 + b' ^ 2 →
        (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  obtain ⟨u, _, _, hu⟩ := exists_sq_add_one_dvd hp hp4
  exact (twoSquares_iff_ySeq_zero_le_and_lt_one hp hp4 hu).mpr
    ⟨ySeq_zero_le_sqrt hp hp4 hu, sqrt_lt_ySeq_one hp hp4 hu⟩

/-- Ordered uniqueness variant: there exists a unique ordered pair `(a, b) : ℕ × ℕ` with
`0 < a`, `a ≤ b`, and `p = a ^ 2 + b ^ 2`. -/
theorem fermat_two_squares_unique_ordered {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃! q : ℕ × ℕ, 0 < q.1 ∧ q.1 ≤ q.2 ∧ p = q.1 ^ 2 + q.2 ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, huniq⟩ := fermat_two_squares hp hp4
  have hne := (eq_sq_add_sq_bounds hp hp4 ha hb hab).2.2.2.2
  rcases le_or_gt a b with hle | hgt
  · refine ⟨(a, b), ⟨ha, hle, hab⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨ha', hle', hab'⟩
    have hb' : 0 < b' := lt_of_lt_of_le ha' hle'
    rcases huniq a' b' ha' hb' hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega
  · refine ⟨(b, a), ⟨hb, le_of_lt hgt, by linarith⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨ha', hle', hab'⟩
    have hb' : 0 < b' := lt_of_lt_of_le ha' hle'
    rcases huniq a' b' ha' hb' hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · rfl

/-- Unordered-pair (`Sym2 ℕ`) uniqueness variant of Fermat's two squares theorem. -/
theorem fermat_two_squares_unique_sym2 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃! s : Sym2 ℕ, (∀ x ∈ s, 0 < x) ∧
      Sym2.lift ⟨fun x y ↦ x ^ 2 + y ^ 2, fun _ _ ↦ add_comm _ _⟩ s = p := by
  obtain ⟨a, b, ha, hb, hab, huniq⟩ := fermat_two_squares hp hp4
  refine ⟨s(a, b), ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  · exact hab.symm
  · intro s ⟨hspos, hsum⟩
    induction s using Sym2.ind with
    | _ a' b' =>
      have ha' : 0 < a' := hspos a' (Sym2.mem_mk_left a' b')
      have hb' : 0 < b' := hspos b' (Sym2.mem_mk_right a' b')
      have hab' : p = a' ^ 2 + b' ^ 2 := hsum.symm
      rcases huniq a' b' ha' hb' hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap

end Papers.arxiv_2508_10234
