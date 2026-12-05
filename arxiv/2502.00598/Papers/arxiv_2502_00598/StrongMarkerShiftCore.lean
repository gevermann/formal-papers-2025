module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao and Tianhao Wang, "Strong marker
   sets and applications", arXiv:2502.00598 (v1), https://arxiv.org/abs/2502.00598. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.MarkerRegions
public import Papers.arxiv_2502_00598.StrongMarkerZn

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Parameters, Geometry, and Step Construction for Clopen Strong Markers

Parameter sequences, 1D block-selection packing, shifted-region geometry and ancestor counting,
and the locally constant inductive round/step construction for `Arxiv250200598.thm_main` in
`Papers/arxiv-2502.00598/StrongMarkerShift.lean`.

## Main declarations

- `Arxiv250200598.strongShiftDSeq`, `Arxiv250200598.strongShiftAncBound`,
  `Arxiv250200598.strongShiftSubdiv`, `Arxiv250200598.strongShiftNSeq`,
  `Arxiv250200598.strongShiftD1`: spacing, ancestor, subdivision, count, and region-size
  parameters together with budget inequalities.
- `Arxiv250200598.exists_strongShift_1dir_blocks`: lifting $(n - 1)$-dimensional subcells to
  $n$-dimensional packages avoiding forbidden and ancestor intervals.
- `Arxiv250200598.shiftRect`, `Arxiv250200598.fattenDropRect`,
  `Arxiv250200598.card_ancestor_hit_le`: shifted-rectangle utilities, fattened projections, and
  the $n \cdot 2^n$ ancestor-root counting lemma.
- `Arxiv250200598.buildStepCore`, `Arxiv250200598.buildStep`, `Arxiv250200598.stepPkg`,
  `Arxiv250200598.roundPkg`, `Arxiv250200598.isLocallyConstant_roundPkg`,
  `Arxiv250200598.stepPkg_eq_of_mem`, `Arxiv250200598.strongShiftPointProps`,
  `Arxiv250200598.strongShiftLineageProps`, `Arxiv250200598.strongShiftInv`:
  locally constant inductive step construction and invariant predicates.

## Source correspondence

- `main.tex`: Section 4 (`\label{thm:main}`).

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid Descriptive

section ParameterSequences

/-- Decreasing spacing sequence $d_i = (32 n)^{n - i} \cdot \mathrm{baseD}$. -/
def strongShiftDSeq (n baseD : ℕ) (i : Fin n) : ℕ := (32 * n) ^ (n - i.val) * baseD

/-- Strict lower bound $\mathrm{baseD} < d_i$ when $n \ge 1$ and $\mathrm{baseD} \ge 1$. -/
lemma baseD_lt_strongShiftDSeq {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD) (i : Fin n) :
    baseD < strongShiftDSeq n baseD i := by
  have := Nat.mul_le_mul_right baseD ((pow_one _).symm.trans_le
    (Nat.pow_le_pow_right (by omega : 1 ≤ 32 * n) (by omega : 1 ≤ n - i.val)))
  rw [strongShiftDSeq]; nlinarith

/-- Positivity $1 \le d_i$ when $n \ge 1$ and $\mathrm{baseD} \ge 1$. -/
lemma one_le_strongShiftDSeq {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD) (i : Fin n) :
    1 ≤ strongShiftDSeq n baseD i := (lt_of_le_of_lt hb (baseD_lt_strongShiftDSeq hn hb i)).le

/-- Ratio bound $32 n \cdot d_i \le d_j$ whenever $j < i$. -/
lemma thirtytwo_mul_n_strongShiftDSeq_le {n baseD : ℕ} {j i : Fin n} (hji : j < i) :
    32 * n * strongShiftDSeq n baseD i ≤ strongShiftDSeq n baseD j := by
  have h := Nat.pow_le_pow_right (by omega : 1 ≤ 32 * n) (by omega : n - i.val + 1 ≤ n - j.val)
  rw [pow_succ'] at h; rw [strongShiftDSeq, strongShiftDSeq]; nlinarith

/-- Antitonicity $d_i \le d_j$ for $j \le i$ in `Arxiv250200598.strongShiftDSeq`. -/
lemma strongShiftDSeq_anti {n baseD : ℕ} {j i : Fin n} (hji : j ≤ i) :
    strongShiftDSeq n baseD i ≤ strongShiftDSeq n baseD j := by
  rcases eq_or_lt_of_le hji with rfl | hlt
  · exact le_rfl
  · have := thirtytwo_mul_n_strongShiftDSeq_le (baseD := baseD) hlt
    nlinarith [Nat.pos_of_ne_zero (by omega : n ≠ 0)]

/-- Tail-sum inequality $15 \cdot (2 \sum_{s > j} d_s) < d_j$. -/
lemma fifteen_mul_two_sum_Ioi_strongShiftDSeq_lt {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD)
    (j : Fin n) :
    15 * (2 * ∑ s ∈ Finset.Ioi j, strongShiftDSeq n baseD s) < strongShiftDSeq n baseD j := by
  have hdpos := one_le_strongShiftDSeq hn hb j
  have hcard : (Finset.Ioi j).card ≤ n - 1 := by
    have hle := Finset.card_le_card (fun s hs ↦ Finset.mem_erase.mpr
      ⟨ne_of_gt (Finset.mem_Ioi.mp hs), Finset.mem_univ s⟩ :
      Finset.Ioi j ⊆ Finset.univ.erase j)
    rwa [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at hle
  have hsum : 32 * n * ∑ s ∈ Finset.Ioi j, strongShiftDSeq n baseD s ≤
      (n - 1) * strongShiftDSeq n baseD j := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun s hs ↦ thirtytwo_mul_n_strongShiftDSeq_le
      (Finset.mem_Ioi.mp hs)).trans (by simpa using Nat.mul_le_mul_right _ hcard)
  have := Nat.mul_lt_mul_of_pos_right (by omega : 30 * (n - 1) < 32 * n) hdpos
  exact Nat.lt_of_mul_lt_mul_left (by nlinarith)

/-- Prefix-tail bound $4 \sum_{s \in (0, i]} d_s < d_0$. -/
lemma four_mul_sum_Ioc_strongShiftDSeq_lt {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD)
    (i : Fin n) : 4 * ∑ s ∈ Finset.Ioc ⟨0, hn⟩ i, strongShiftDSeq n baseD s <
      strongShiftDSeq n baseD ⟨0, hn⟩ := by
  have := Finset.sum_le_sum_of_subset (f := strongShiftDSeq n baseD) (fun s hs ↦
    Finset.mem_Ioi.mpr (Finset.mem_Ioc.mp hs).1 : Finset.Ioc ⟨0, hn⟩ i ⊆ Finset.Ioi ⟨0, hn⟩)
  have := fifteen_mul_two_sum_Ioi_strongShiftDSeq_lt hn hb ⟨0, hn⟩; omega

/-- Ancestor-count bound $C_{\mathrm{anc}} = 12^n \cdot n$. -/
def strongShiftAncBound (n : ℕ) : ℕ := 12 ^ n * n

/-- Subdivision factor $K_{\mathrm{sub}} = 8 \cdot C_{\mathrm{anc}}$. -/
def strongShiftSubdiv (n : ℕ) : ℕ := 8 * strongShiftAncBound n

/-- Package-count bound sequence $N_i$ for the clopen strong-package construction. -/
def strongShiftNSeq (n : ℕ) : ℕ → ℕ
  | 0 => (strongShiftSubdiv n) ^ (n - 1)
  | k + 1 => (strongShiftSubdiv n) ^ (n - 1) *
      (2 * (6 ^ n + 1) * strongShiftNSeq n k + 1) ^ (n - 1) + 2 * strongShiftNSeq n k + 1

/-- Base term of `Arxiv250200598.strongShiftNSeq`. -/
lemma strongShiftNSeq_zero (n : ℕ) : strongShiftNSeq n 0 = (strongShiftSubdiv n) ^ (n - 1) := rfl

/-- Recurrence for `Arxiv250200598.strongShiftNSeq`. -/
lemma strongShiftNSeq_succ (n k : ℕ) :
    strongShiftNSeq n (k + 1) = (strongShiftSubdiv n) ^ (n - 1) *
      (2 * (6 ^ n + 1) * strongShiftNSeq n k + 1) ^ (n - 1) + 2 * strongShiftNSeq n k + 1 := rfl

/-- Lower bound $12 \le C_{\mathrm{anc}}$ for $n \ge 1$. -/
lemma one_le_strongShiftAncBound {n : ℕ} (hn : 1 ≤ n) : 12 ≤ strongShiftAncBound n := by
  have := (pow_one 12).symm.trans_le (Nat.pow_le_pow_right (by decide) hn)
  dsimp only [strongShiftAncBound]; nlinarith

/-- Lower bound $96 \le K_{\mathrm{sub}}$ for $n \ge 1$. -/
lemma ninetysix_le_strongShiftSubdiv {n : ℕ} (hn : 1 ≤ n) : 96 ≤ strongShiftSubdiv n := by
  have := one_le_strongShiftAncBound hn; dsimp only [strongShiftSubdiv]; omega

/-- Positivity $1 \le N_k$ for $n \ge 1$. -/
lemma one_le_strongShiftNSeq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ strongShiftNSeq n k := by
  have := ninetysix_le_strongShiftSubdiv hn
  cases k <;> [exact Nat.one_le_pow _ _ (by omega); exact Nat.le_add_left _ _]

/-- Monotonicity of `Arxiv250200598.strongShiftNSeq` in its step index. -/
lemma strongShiftNSeq_mono (n : ℕ) : Monotone (strongShiftNSeq n) :=
  monotone_nat_of_le_succ fun k ↦ by rw [strongShiftNSeq_succ]; omega

private lemma strongShiftAncBound_le_N_pred {n : ℕ} (hn : 2 ≤ n) :
    strongShiftAncBound n ≤ strongShiftNSeq n (n - 1) := by
  have := ninetysix_le_strongShiftSubdiv (by omega : 1 ≤ n)
  have h0 : strongShiftSubdiv n ≤ strongShiftNSeq n 0 :=
    (pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  exact (show strongShiftAncBound n ≤ strongShiftSubdiv n by
    dsimp only [strongShiftSubdiv]; omega).trans (h0.trans (strongShiftNSeq_mono n (Nat.zero_le _)))

/-- Region side-cardinality parameter $D_1 = 32 (6^n + 2) N_{n-1} d_0$. -/
def strongShiftD1 (n baseD : ℕ) (hn : 1 ≤ n) : ℕ :=
  32 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * strongShiftDSeq n baseD ⟨0, hn⟩

/-- Lower bound $256 d_0 \le D_1$ for `Arxiv250200598.strongShiftD1`. -/
lemma twofiveSix_mul_d0_le_strongShiftD1 {n baseD : ℕ} (hn : 1 ≤ n) :
    256 * strongShiftDSeq n baseD ⟨0, hn⟩ ≤ strongShiftD1 n baseD hn := by
  have hN := one_le_strongShiftNSeq hn (n - 1)
  have h6 : 6 ≤ 6 ^ n := (pow_one 6).symm.trans_le (Nat.pow_le_pow_right (by decide) hn)
  rw [strongShiftD1]; calc 256 * strongShiftDSeq n baseD ⟨0, hn⟩ = 32 * (6 + 2) * 1 * _ := by ring
    _ ≤ 32 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * _ := by gcongr

/-- Positivity $1 \le D_1$ when $n \ge 1$ and $\mathrm{baseD} \ge 1$. -/
lemma one_le_strongShiftD1 {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD) :
    1 ≤ strongShiftD1 n baseD hn := by
  have := one_le_strongShiftDSeq hn hb ⟨0, hn⟩
  have := twofiveSix_mul_d0_le_strongShiftD1 (baseD := baseD) hn; omega

/-- Comparison $d_0 \le \lfloor (D_1 + 1) / K_{\mathrm{sub}} \rfloor + 1$. -/
lemma d0_le_div_subdiv_add_one {n baseD : ℕ} (hn : 1 ≤ n) :
    strongShiftDSeq n baseD ⟨0, hn⟩ ≤ (strongShiftD1 n baseD hn + 1) / strongShiftSubdiv n + 1 := by
  by_cases hn2 : 2 ≤ n
  · have := strongShiftAncBound_le_N_pred hn2
    have hK : 1 ≤ strongShiftSubdiv n := by have := ninetysix_le_strongShiftSubdiv hn; omega
    set d0 := strongShiftDSeq n baseD ⟨0, hn⟩
    have hmul : d0 * strongShiftSubdiv n ≤ strongShiftD1 n baseD hn + 1 := by
      rw [strongShiftD1]; dsimp only [strongShiftSubdiv]; have := Nat.zero_le (6 ^ n)
      calc d0 * (8 * strongShiftAncBound n) ≤ d0 * (8 * strongShiftNSeq n (n - 1)) := by gcongr
        _ = 8 * strongShiftNSeq n (n - 1) * d0 := by ring
        _ ≤ 32 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * d0 := by
            have : 8 ≤ 32 * (6 ^ n + 2) := by nlinarith
            gcongr
        _ ≤ _ := Nat.le_add_right _ 1
    exact (Nat.le_div_iff_mul_le hK |>.mpr hmul).trans (Nat.le_add_right _ 1)
  · obtain rfl : n = 1 := by omega
    have := twofiveSix_mul_d0_le_strongShiftD1 (baseD := baseD) (by omega)
    rw [show strongShiftSubdiv 1 = 96 from by decide]; omega

/-- Widening bound ensuring package side cardinalities stay at most $\lfloor R_r / 2 \rfloor$. -/
lemma strongShift_widening_half {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD) (i : Fin n)
    {R_side c : ℕ} (hRD1 : strongShiftD1 n baseD hn ≤ R_side)
    (hc : c ≤ (strongShiftD1 n baseD hn + 1) / strongShiftSubdiv n + 1 +
      4 * ∑ s ∈ Finset.Ioc ⟨0, hn⟩ i, strongShiftDSeq n baseD s) : c ≤ R_side / 2 := by
  have := four_mul_sum_Ioc_strongShiftDSeq_lt hn hb i
  have := Nat.div_le_div_left (ninetysix_le_strongShiftSubdiv hn)
    (a := strongShiftD1 n baseD hn + 1) (by omega)
  have := twofiveSix_mul_d0_le_strongShiftD1 (baseD := baseD) hn
  have := one_le_strongShiftDSeq hn hb ⟨0, hn⟩; omega

private lemma nat_add_div_le {a b c : ℕ} (hc : 0 < c) : (a + b) / c ≤ a / c + b / c + 1 := by
  have := Nat.div_add_mod a c; have := Nat.div_add_mod b c
  have := Nat.mod_lt a hc; have := Nat.mod_lt b hc; rw [Nat.div_le_iff_le_mul_add_pred hc]
  have : c * (a / c + b / c + 1) = c * (a / c) + c * (b / c) + c := by ring
  omega

/-- Round-0 block budget inequality for `Arxiv250200598.buildStepCore`. -/
lemma strongShift_block_budget_zero {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD)
    {mJ sCard : ℕ} (hmJ : mJ ≤ (6 ^ n + 1) * strongShiftNSeq n 0 + 2)
    (hs : sCard ≤ strongShiftNSeq n 0) :
    2 * mJ + sCard ≤ strongShiftD1 n baseD hn / (3 * strongShiftDSeq n baseD ⟨0, hn⟩) := by
  set d0 := strongShiftDSeq n baseD ⟨0, hn⟩; have hd0 := one_le_strongShiftDSeq hn hb ⟨0, hn⟩
  have hN0 := strongShiftNSeq_mono n (Nat.zero_le (n - 1))
  have hN1 := one_le_strongShiftNSeq hn (n - 1)
  have h6 : 6 ≤ 6 ^ n := (pow_one 6).symm.trans_le (Nat.pow_le_pow_right (by decide) hn)
  have hB : 10 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) ≤
      strongShiftD1 n baseD hn / (3 * d0) := by
    rw [Nat.le_div_iff_mul_le (by omega), strongShiftD1]
    calc 10 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * (3 * d0)
        = 30 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * d0 := by ring
      _ ≤ 32 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * d0 := by gcongr; omega
  have h1 : 2 * mJ + sCard ≤ (2 * (6 ^ n + 1) + 1) * strongShiftNSeq n (n - 1) + 4 :=
    (by nlinarith : 2 * mJ + sCard ≤ (2 * (6 ^ n + 1) + 1) * strongShiftNSeq n 0 + 4).trans
      (by gcongr)
  exact h1.trans ((by nlinarith : (2 * (6 ^ n + 1) + 1) * strongShiftNSeq n (n - 1) + 4 ≤
    10 * (6 ^ n + 2) * strongShiftNSeq n (n - 1)).trans hB)

/-- Positive-round block budget inequality (including ancestor hit penalty) for
`Arxiv250200598.buildStepCore`. -/
lemma strongShift_block_budget_pos {n baseD : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ baseD)
    (i : Fin n) {mJ sCard : ℕ} (hmJ : mJ ≤ (6 ^ n + 1) * strongShiftNSeq n i.val + 2)
    (hs : sCard ≤ strongShiftNSeq n i.val) :
    let d := strongShiftDSeq n baseD; let D1 := strongShiftD1 n baseD (by omega)
    let B := D1 / (3 * d i); let L := (D1 + 1) / strongShiftSubdiv n + 1 + 5 * d ⟨0, by omega⟩
    2 * mJ + sCard + strongShiftAncBound n * (L / (3 * d i) + 2) ≤ B := by
  dsimp only; have hn1 : 1 ≤ n := by omega
  have hdi_pos := one_le_strongShiftDSeq hn1 hb i
  have hd0_pos := one_le_strongShiftDSeq hn1 hb ⟨0, hn1⟩
  have hdi_le_d0 := strongShiftDSeq_anti (baseD := baseD)
    (show (⟨0, hn1⟩ : Fin n) ≤ i from Fin.le_def.mpr (Nat.zero_le _))
  have hN_le := strongShiftNSeq_mono n (show i.val ≤ n - 1 by omega)
  have hN1 := one_le_strongShiftNSeq hn1 (n - 1)
  have h6 : 36 ≤ 6 ^ n := (by decide : 36 ≤ 6 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)
  have hC := strongShiftAncBound_le_N_pred hn; have hC1 := one_le_strongShiftAncBound hn1
  have hK : strongShiftSubdiv n = 8 * strongShiftAncBound n := rfl
  set D1 := strongShiftD1 n baseD hn1; set di := strongShiftDSeq n baseD i
  set d0 := strongShiftDSeq n baseD ⟨0, hn1⟩; set B := D1 / (3 * di)
  have hB_ge : 10 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) ≤ B := by
    rw [show B = D1 / (3 * di) from rfl, Nat.le_div_iff_mul_le (by omega)]
    dsimp only [D1]; rw [strongShiftD1]
    calc 10 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * (3 * di)
        ≤ 10 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * (3 * d0) := by gcongr
      _ = 30 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * d0 := by ring
      _ ≤ 32 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) * d0 := by gcongr; omega
  have hB_ge_d0 : 32 * 38 * strongShiftNSeq n (n - 1) * d0 ≤ B * (3 * di) + 3 * di := by
    have hmod := Nat.div_add_mod D1 (3 * di); have hlt := Nat.mod_lt D1 (by omega : 0 < 3 * di)
    have hle : 32 * 38 * strongShiftNSeq n (n - 1) * d0 ≤ D1 := by
      dsimp only [D1]; rw [strongShiftD1]; gcongr; omega
    rw [show D1 / (3 * di) = B from rfl] at hmod; nlinarith
  have hL_bound : ((D1 + 1) / strongShiftSubdiv n + 1 + 5 * d0) / (3 * di) + 2 ≤
      B / strongShiftSubdiv n + (5 * d0 + 2) / (3 * di) + 4 := by
    have := nat_add_div_le (a := D1) (b := 1) (c := strongShiftSubdiv n) (by omega)
    have := Nat.div_eq_of_lt (by omega : 1 < strongShiftSubdiv n)
    have hL_le : (D1 + 1) / strongShiftSubdiv n + 1 + 5 * d0 ≤
        D1 / strongShiftSubdiv n + (5 * d0 + 2) := by omega
    have := (Nat.div_le_div_right hL_le).trans (nat_add_div_le (c := 3 * di) (by omega))
    have : (D1 / strongShiftSubdiv n) / (3 * di) = B / strongShiftSubdiv n := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    omega
  have hterm1 : strongShiftAncBound n * (B / strongShiftSubdiv n) ≤ B / 8 := by
    rw [Nat.le_div_iff_mul_le (by omega), hK]
    have := Nat.mul_div_le B (8 * strongShiftAncBound n); linarith
  have hterm2 : strongShiftAncBound n * ((5 * d0 + 2) / (3 * di)) ≤ B / 16 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hq : strongShiftAncBound n * ((5 * d0 + 2) / (3 * di)) * (3 * di) ≤
        strongShiftAncBound n * (5 * d0 + 2) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have : strongShiftAncBound n * (5 * d0 + 2) ≤ 7 * strongShiftNSeq n (n - 1) * d0 := by nlinarith
    have : 16 * (7 * strongShiftNSeq n (n - 1) * d0) ≤
        32 * 38 * strongShiftNSeq n (n - 1) * d0 := by nlinarith
    nlinarith
  have hterm3 : (2 * mJ + sCard) + 4 * strongShiftAncBound n ≤ B / 2 := by
    have : 4 ≤ (6 ^ n + 2) * strongShiftNSeq n (n - 1) := by nlinarith
    have h3a : 2 * mJ + sCard + 4 * strongShiftAncBound n ≤
        4 * (6 ^ n + 2) * strongShiftNSeq n (n - 1) := by nlinarith
    have h3b : 2 * (4 * (6 ^ n + 2) * strongShiftNSeq n (n - 1)) ≤ B := by nlinarith
    omega
  have hmul := (Nat.mul_le_mul_left (strongShiftAncBound n) hL_bound).trans
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (strongShiftAncBound n) 4])
  omega

end ParameterSequences

section BlockSelectionAndPacking

private lemma exists_block_avoiding_inj {α : Type*} {B : ℕ} (𝒮 : Finset α)
    (bad : α → Finset (Fin B)) (hcard : ∀ s ∈ 𝒮, (bad s).card + 𝒮.card ≤ B) :
    ∃ pick : 𝒮 → Fin B, Function.Injective pick ∧ ∀ s : 𝒮, pick s ∉ bad s.1 := by
  classical
  induction 𝒮 using Finset.induction_on with
  | empty => exact ⟨fun s ↦ (Finset.notMem_empty s.1 s.2).elim,
      fun s ↦ (Finset.notMem_empty s.1 s.2).elim, fun s ↦ (Finset.notMem_empty s.1 s.2).elim⟩
  | @insert a 𝒮' ha ih =>
    obtain ⟨pick', hinj', hbad'⟩ := ih fun s hs ↦ by
      have := hcard s (Finset.mem_insert_of_mem hs)
      rw [Finset.card_insert_of_notMem ha] at this; omega
    let used : Finset (Fin B) := 𝒮'.attach.image pick'
    have hused : used.card ≤ 𝒮'.card := Finset.card_image_le.trans (by rw [Finset.card_attach])
    have ha_card := hcard a (Finset.mem_insert_self a 𝒮')
    rw [Finset.card_insert_of_notMem ha] at ha_card
    have hne : (Finset.univ \ (bad a ∪ used)).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have := (Finset.card_le_card h).trans (Finset.card_union_le (bad a) used)
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    let b := (Finset.univ \ (bad a ∪ used)).min' hne
    have hbm := Finset.mem_sdiff.mp (Finset.min'_mem _ hne)
    let pick : ({s : α // s ∈ insert a 𝒮'}) → Fin B := fun s ↦
      if hs : s.1 = a then b else pick' ⟨s.1, (Finset.mem_insert.mp s.2).resolve_left hs⟩
    refine ⟨pick, fun s₁ s₂ heq ↦ ?_, fun s ↦ ?_⟩
    · by_cases h1 : s₁.1 = a <;> by_cases h2 : s₂.1 = a
      · exact Subtype.ext (h1.trans h2.symm)
      · simp only [pick, dite_eq_left h1, dite_eq_right h2] at heq
        have hb_used : b ∈ used := heq ▸ Finset.mem_image_of_mem pick' (Finset.mem_attach _ _)
        exact False.elim (hbm.2 (Finset.mem_union_right _ hb_used))
      · simp only [pick, dite_eq_right h1, dite_eq_left h2] at heq
        have hb_used : b ∈ used := heq.symm ▸ Finset.mem_image_of_mem pick' (Finset.mem_attach _ _)
        exact False.elim (hbm.2 (Finset.mem_union_right _ hb_used))
      · simp only [pick, dite_eq_right h1, dite_eq_right h2] at heq
        exact Subtype.ext (congrArg (Subtype.val : 𝒮' → α) (hinj' heq))
    · by_cases hs : s.1 = a
      · simp only [pick, dite_eq_left hs]; rw [hs]; exact fun h ↦ hbm.2 (Finset.mem_union_left _ h)
      · simp only [pick, dite_eq_right hs]; exact hbad' _

private lemma card_hitBlocks_le {B d : ℕ} (hd : 1 ≤ d) (A : ℤ) (p : ℤ × ℤ)
    [DecidablePred fun b : Fin B ↦ ¬ Disjoint (Set.Icc p.1 p.2)
      (Set.Icc (A + 3 * (d : ℤ) * (b.val : ℤ))
        (A + 3 * (d : ℤ) * (b.val : ℤ) + 3 * (d : ℤ) - 1))] :
    ((Finset.univ : Finset (Fin B)).filter fun b : Fin B ↦
      ¬ Disjoint (Set.Icc p.1 p.2) (Set.Icc (A + 3 * (d : ℤ) * (b.val : ℤ))
        (A + 3 * (d : ℤ) * (b.val : ℤ) + 3 * (d : ℤ) - 1))).card ≤
      (p.2 - p.1 + 1).toNat / (3 * d) + 2 := by
  let hit : Finset (Fin B) := Finset.univ.filter fun b : Fin B ↦
    ¬ Disjoint (Set.Icc p.1 p.2) (Set.Icc (A + 3 * (d : ℤ) * (b.val : ℤ))
      (A + 3 * (d : ℤ) * (b.val : ℤ) + 3 * (d : ℤ) - 1))
  by_cases hne : hit.Nonempty
  · let b₀ := hit.min' hne; let q := (p.2 - p.1 + 1).toNat / (3 * d)
    obtain ⟨_, hx₀p, hx₀b⟩ :=
      Set.not_disjoint_iff.mp (Finset.mem_filter.mp (Finset.min'_mem hit hne)).2
    simp only [Set.mem_Icc] at hx₀p hx₀b
    have himg : hit.image Fin.val ⊆ Finset.Icc b₀.val (b₀.val + q + 1) := fun v hv ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv; have hb₀le := Finset.min'_le hit b hb
      obtain ⟨_, hxp, hxb⟩ := Set.not_disjoint_iff.mp (Finset.mem_filter.mp hb).2
      simp only [Set.mem_Icc] at hxp hxb
      have : ((b.val - b₀.val : ℕ) : ℤ) * (3 * (d : ℤ)) ≤ p.2 - p.1 + 3 * (d : ℤ) - 1 := by
        rw [Nat.cast_sub hb₀le]; nlinarith
      have : (b.val - b₀.val) * (3 * d) ≤ (p.2 - p.1 + 1).toNat + 3 * d := by zify; omega
      have := Nat.div_add_mod (p.2 - p.1 + 1).toNat (3 * d)
      have := Nat.mod_lt (p.2 - p.1 + 1).toNat (by omega : 0 < 3 * d)
      have hmul : (b.val - b₀.val) * (3 * d) < (q + 2) * (3 * d) := by dsimp only [q]; linarith
      have := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hmul); rw [Finset.mem_Icc]; omega
    calc hit.card = (hit.image Fin.val).card :=
          (Finset.card_image_of_injective hit Fin.val_injective).symm
      _ ≤ (Finset.Icc b₀.val (b₀.val + q + 1)).card := Finset.card_le_card himg
      _ = q + 2 := by rw [Nat.card_Icc, add_assoc, add_assoc, Nat.add_sub_cancel_left]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change hit.card ≤ _; rw [hne, Finset.card_empty]; exact Nat.zero_le _

private lemma card_hitBlocks_short_le {B d : ℕ} (hd : 1 ≤ d) (A : ℤ) {p : ℤ × ℤ}
    (hp : p.2 - p.1 ≤ (d : ℤ))
    [DecidablePred fun b : Fin B ↦ ¬ Disjoint (Set.Icc p.1 p.2)
      (Set.Icc (A + 3 * (d : ℤ) * (b.val : ℤ))
        (A + 3 * (d : ℤ) * (b.val : ℤ) + 3 * (d : ℤ) - 1))] :
    ((Finset.univ : Finset (Fin B)).filter fun b : Fin B ↦
      ¬ Disjoint (Set.Icc p.1 p.2) (Set.Icc (A + 3 * (d : ℤ) * (b.val : ℤ))
        (A + 3 * (d : ℤ) * (b.val : ℤ) + 3 * (d : ℤ) - 1))).card ≤ 2 := by
  have := card_hitBlocks_le (B := B) hd A p
  have := Nat.div_eq_of_lt (by omega : (p.2 - p.1 + 1).toNat < 3 * d); omega

/-- Lifting subcells $\mathcal{S}$ of $\sigma_i(R)$ to $(m+1)$-dimensional packages of
coordinate-$i$ cardinality `req`, pairwise $d$-separated and avoiding `J` and `anc s`. -/
theorem exists_strongShift_1dir_blocks {m d req B : ℕ} (hd : 1 ≤ d) (hreq : 1 ≤ req)
    (hreq_d : req ≤ d) (i : Fin (m + 1)) (R : GenIntRect (m + 1))
    (hB : 3 * d * B ≤ R.sideCard i) (𝒮 : Finset (GenIntRect m))
    (h𝒮_sub : ∀ s ∈ 𝒮, s.toSet ⊆ (R.dropCoord i).toSet) (J : Finset (ℤ × ℤ))
    (hJ : ∀ p ∈ J, p.2 - p.1 ≤ (d : ℤ)) (anc : GenIntRect m → Finset (ℤ × ℤ))
    (hbudget : ∀ s ∈ 𝒮, 2 * J.card + 𝒮.card +
      ∑ p ∈ anc s, ((p.2 - p.1 + 1).toNat / (3 * d) + 2) ≤ B) :
    ∃ Qlift : Finset (GenIntRect (m + 1)), Qlift.card = 𝒮.card ∧
      (∀ q ∈ Qlift, q.toSet ⊆ R.toSet ∧ q.sideCard i = req) ∧
      Qlift.image (GenIntRect.dropCoord i) = 𝒮 ∧
      (∀ q₁ ∈ Qlift, ∀ q₂ ∈ Qlift, q₁ ≠ q₂ →
        ∀ x ∈ q₁.toSet, ∀ y ∈ q₂.toSet, d ≤ (x i - y i).natAbs) ∧
      (∀ q ∈ Qlift, ∀ p ∈ J, ∀ x ∈ q.toSet, ∀ t ∈ Set.Icc p.1 p.2, d ≤ (x i - t).natAbs) ∧
      (∀ s : 𝒮, ∃ q ∈ Qlift, q.dropCoord i = s.1 ∧ ∀ p ∈ anc s.1,
        ∀ x ∈ q.toSet, ∀ t ∈ Set.Icc p.1 p.2, d ≤ (x i - t).natAbs) := by
  classical
  let bLow : Fin B → ℤ := fun b ↦ R.lower i + 3 * (d : ℤ) * (b.val : ℤ)
  let bHigh : Fin B → ℤ := fun b ↦ bLow b + 3 * (d : ℤ) - 1
  let hit : (ℤ × ℤ) → Finset (Fin B) := fun p ↦ Finset.univ.filter fun b : Fin B ↦
    ¬ Disjoint (Set.Icc p.1 p.2) (Set.Icc (bLow b) (bHigh b))
  let bad : GenIntRect m → Finset (Fin B) := fun s ↦ J.biUnion hit ∪ (anc s).biUnion hit
  have hbad_card : ∀ s ∈ 𝒮, (bad s).card + 𝒮.card ≤ B := fun s hs ↦ by
    have h1 : (J.biUnion hit).card ≤ 2 * J.card := Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun p hp ↦
        card_hitBlocks_short_le hd (R.lower i) (hJ p hp)).trans (by simp [Nat.mul_comm]))
    have h2 : ((anc s).biUnion hit).card ≤
        ∑ p ∈ anc s, ((p.2 - p.1 + 1).toNat / (3 * d) + 2) := Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun p _ ↦ card_hitBlocks_le hd (R.lower i) p)
    have := Finset.card_union_le (J.biUnion hit) ((anc s).biUnion hit)
    have := hbudget s hs; dsimp only [bad] at *; omega
  obtain ⟨pick, hpick_inj, hpick_avoid⟩ := exists_block_avoiding_inj 𝒮 bad hbad_card
  let lift : 𝒮 → GenIntRect (m + 1) := fun s ↦ GenIntRect.insertCoord i s.1
    (bLow (pick s) + (d : ℤ)) (bLow (pick s) + (d : ℤ) + (req : ℤ) - 1) (by omega)
  have hlift_inj : Function.Injective lift := fun s₁ s₂ h ↦ Subtype.ext <| by
    have := congrArg (GenIntRect.dropCoord i) h; simpa [lift] using this
  let Qlift := 𝒮.attach.image lift
  have hblock_bounds : ∀ b : Fin B, R.lower i ≤ bLow b ∧ bHigh b ≤ R.upper i := fun b ↦ by
    have := R.natCast_sideCard i
    have hB_int : 3 * (d : ℤ) * (B : ℤ) ≤ R.upper i - R.lower i + 1 := by
      have : ((3 * d * B : ℕ) : ℤ) ≤ (R.sideCard i : ℤ) := by exact_mod_cast hB
      push_cast at this; omega
    have : (b.val : ℤ) + 1 ≤ (B : ℤ) := by exact_mod_cast b.isLt
    dsimp only [bHigh, bLow]; constructor <;> nlinarith
  have hsep_outside : ∀ (b : Fin B) (t y : ℤ), t ∉ Set.Icc (bLow b) (bHigh b) →
      y ∈ Set.Icc (bLow b + (d : ℤ)) (bLow b + (d : ℤ) + (req : ℤ) - 1) →
      d ≤ (y - t).natAbs := fun b t y ht hy ↦ by
    simp only [Set.mem_Icc, not_and_or, not_le, bHigh, bLow] at ht hy
    have : (d : ℤ) ≤ |y - t| := by
      rcases ht with hlt | hgt <;> rw [le_abs] <;> [left; right] <;> omega
    exact_mod_cast (by simpa [Int.natCast_natAbs] using this : (d : ℤ) ≤ ((y - t).natAbs : ℤ))
  have hblock_disj : ∀ b₁ b₂ : Fin B, b₁ ≠ b₂ →
      Disjoint (Set.Icc (bLow b₁) (bHigh b₁)) (Set.Icc (bLow b₂) (bHigh b₂)) :=
    fun b₁ b₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Set.mem_Icc, bHigh, bLow] at hx₁ hx₂
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : (b₁.val : ℤ) + 1 ≤ (b₂.val : ℤ) := by omega
        nlinarith
      · have : (b₂.val : ℤ) + 1 ≤ (b₁.val : ℤ) := by omega
        nlinarith
  refine ⟨Qlift, (Finset.card_image_of_injective _ hlift_inj).trans Finset.card_attach,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨fun x hx ↦ ?_, by rw [GenIntRect.sideCard_insertCoord_self]; omega⟩
    obtain ⟨hdrop, hxi⟩ := GenIntRect.mem_insertCoord_toSet_iff.mp hx
    have hdropR := h𝒮_sub s.1 s.2 hdrop; have hbb := hblock_bounds (pick s)
    refine Fin.succAboveCases i ?_ (fun j ↦ hdropR j)
    dsimp only [bHigh, bLow] at hbb hxi; omega
  · ext r; simp only [Qlift, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun ⟨q, ⟨s, hs, hsq⟩, hqr⟩ ↦ ?_,
      fun hr ↦ ⟨lift ⟨r, hr⟩, ⟨r, hr, rfl⟩, by simp [lift]⟩⟩
    subst hsq; have hd_eq : GenIntRect.dropCoord i (lift ⟨s, hs⟩) = s := by simp [lift]
    rwa [← hqr, hd_eq]
  · intro q₁ hq₁ q₂ hq₂ hne x hx y hy
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hq₁; obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hq₂
    have hyI := (GenIntRect.mem_insertCoord_toSet_iff.mp hy).2
    have hnot : y i ∉ Set.Icc (bLow (pick s₁)) (bHigh (pick s₁)) :=
      Set.disjoint_left.mp (hblock_disj (pick s₂) (pick s₁) fun h ↦
        hne (congrArg lift (hpick_inj h.symm)))
        (by simp only [Set.mem_Icc, bHigh, bLow] at hyI ⊢; omega)
    exact hsep_outside (pick s₁) (y i) (x i) hnot (GenIntRect.mem_insertCoord_toSet_iff.mp hx).2
  · intro q hq p hp x hx t ht; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hq
    have hdisj : Disjoint (Set.Icc p.1 p.2) (Set.Icc (bLow (pick s)) (bHigh (pick s))) := by
      by_contra hnd; exact hpick_avoid s (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩))
    exact hsep_outside (pick s) t (x i) (Set.disjoint_left.mp hdisj ht)
      (GenIntRect.mem_insertCoord_toSet_iff.mp hx).2
  · intro s; refine ⟨lift s, Finset.mem_image_of_mem _ (Finset.mem_attach _ s),
      by simp [lift], fun p hp x hx t ht ↦ ?_⟩
    have hdisj : Disjoint (Set.Icc p.1 p.2) (Set.Icc (bLow (pick s)) (bHigh (pick s))) := by
      by_contra hnd; exact hpick_avoid s (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩))
    exact hsep_outside (pick s) t (x i) (Set.disjoint_left.mp hdisj ht)
      (GenIntRect.mem_insertCoord_toSet_iff.mp hx).2

end BlockSelectionAndPacking

section RegionGeometryAndCounting

/-- Translate a generalized integer rectangle $R$ by $g \in \mathbb{Z}^n$. -/
def shiftRect {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) : GenIntRect n where
  lower := fun k ↦ R.lower k + g k; upper := fun k ↦ R.upper k + g k
  le := fun k ↦ by have := R.le k; omega

/-- Lower endpoint of `Arxiv250200598.shiftRect`. -/
@[simp, grind =] lemma shiftRect_lower {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n)
    (k : Fin n) : (shiftRect g R).lower k = R.lower k + g k := rfl

/-- Upper endpoint of `Arxiv250200598.shiftRect`. -/
@[simp, grind =] lemma shiftRect_upper {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n)
    (k : Fin n) : (shiftRect g R).upper k = R.upper k + g k := rfl

/-- Fatten the $\sigma_i$-projection of $Q$ by radius $r \in \mathbb{N}$ in remaining
coordinates. -/
def fattenDropRect {m : ℕ} (i : Fin (m + 1)) (r : ℕ) (Q : GenIntRect (m + 1)) :
    GenIntRect m where
  lower := fun j ↦ (Q.dropCoord i).lower j - (r : ℤ)
  upper := fun j ↦ (Q.dropCoord i).upper j + (r : ℤ)
  le := fun j ↦ by have := (Q.dropCoord i).le j; omega

/-- Membership characterization for `Arxiv250200598.fattenDropRect`. -/
lemma mem_fattenDropRect_iff {m : ℕ} {i : Fin (m + 1)} {r : ℕ}
    {Q : GenIntRect (m + 1)} {z : Fin m → ℤ} :
    z ∈ (fattenDropRect i r Q).toSet ↔
      ∀ j : Fin m, Q.lower (i.succAbove j) - (r : ℤ) ≤ z j ∧
        z j ≤ Q.upper (i.succAbove j) + (r : ℤ) := Iff.rfl

end RegionGeometryAndCounting

section LocalGeometryAndAncestors

private lemma exists_open_agree_ball {n H : ℕ} (rad k : ℕ)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} (hreg : IsLocallyConstant reg)
    {Xp : Fin H → Set (addFreePart Bool (Fin n → ℤ))} (hXp : ∀ j, IsClopen (Xp j))
    {f : ℕ → addFreePart Bool (Fin n → ℤ) → Finset (GenIntRect n)}
    (hf : ∀ t < k, IsLocallyConstant (f t))
    {gLoc : addFreePart Bool (Fin n → ℤ) → Finset (GenIntRect n)}
    (hgLoc : IsLocallyConstant gLoc) (x₀ : addFreePart Bool (Fin n → ℤ)) :
    ∃ U : Set (addFreePart Bool (Fin n → ℤ)), IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ g ∈ supBallFinset n rad, reg (freeShift g x) = reg (freeShift g x₀) ∧
        (∀ j : Fin H, freeShift g x ∈ Xp j ↔ freeShift g x₀ ∈ Xp j) ∧
        (∀ t < k, f t (freeShift g x) = f t (freeShift g x₀)) ∧
        gLoc (freeShift g x) = gLoc (freeShift g x₀) := by
  classical
  have h1 : ∀ g : Fin n → ℤ, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U,
      reg (freeShift g x) = reg (freeShift g x₀) ∧
      (∀ j : Fin H, freeShift g x ∈ Xp j ↔ freeShift g x₀ ∈ Xp j) ∧
      (∀ t < k, f t (freeShift g x) = f t (freeShift g x₀)) ∧
      gLoc (freeShift g x) = gLoc (freeShift g x₀) := fun g ↦ by
    obtain ⟨U₁, hU₁o, hx₁, hU₁⟩ := (hreg.comp_continuous (continuous_freeShift g)).exists_open x₀
    obtain ⟨U₂, hU₂o, hx₂, hU₂⟩ := (hgLoc.comp_continuous (continuous_freeShift g)).exists_open x₀
    have hXp_ex : ∀ j : Fin H, ∃ U, IsOpen U ∧ x₀ ∈ U ∧
        ∀ x ∈ U, (freeShift g x ∈ Xp j ↔ freeShift g x₀ ∈ Xp j) := fun j ↦ by
      by_cases hx : freeShift g x₀ ∈ Xp j
      · exact ⟨_, (hXp j).isOpen.preimage (continuous_freeShift g), hx, fun _ h ↦ iff_of_true h hx⟩
      · exact ⟨_, (hXp j).isClosed.isOpen_compl.preimage (continuous_freeShift g), hx,
          fun _ (h : freeShift g _ ∉ Xp j) ↦ iff_of_false h hx⟩
    have hf_ex : ∀ t : Fin k, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U,
        f t.1 (freeShift g x) = f t.1 (freeShift g x₀) := fun t ↦
      ((hf t.1 t.2).comp_continuous (continuous_freeShift g)).exists_open x₀
    refine ⟨U₁ ∩ U₂ ∩ (⋂ j, (hXp_ex j).choose) ∩ (⋂ t, (hf_ex t).choose),
      ((hU₁o.inter hU₂o).inter (isOpen_iInter_of_finite fun j ↦ (hXp_ex j).choose_spec.1)).inter
        (isOpen_iInter_of_finite fun t ↦ (hf_ex t).choose_spec.1),
      ⟨⟨⟨hx₁, hx₂⟩, Set.mem_iInter.mpr fun j ↦ (hXp_ex j).choose_spec.2.1⟩,
        Set.mem_iInter.mpr fun t ↦ (hf_ex t).choose_spec.2.1⟩, fun x hx ↦
      ⟨hU₁ x hx.1.1.1, fun j ↦ (hXp_ex j).choose_spec.2.2 x (Set.mem_iInter.mp hx.1.2 j),
        fun t ht ↦ (hf_ex ⟨t, ht⟩).choose_spec.2.2 x (Set.mem_iInter.mp hx.2 ⟨t, ht⟩),
        hU₂ x hx.1.1.2⟩⟩
  let B := supBallFinset n rad
  exact ⟨⋂ g ∈ B, (h1 g).choose, B.finite_toSet.isOpen_biInter fun g _ ↦ (h1 g).choose_spec.1,
    Set.mem_iInter₂.mpr fun g _ ↦ (h1 g).choose_spec.2.1, fun x hx g hg ↦
    (h1 g).choose_spec.2.2 x (Set.mem_iInter₂.mp hx g hg)⟩

private noncomputable def descSet {m : ℕ} (pkg : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (ch : Fin (m + 1) → GenIntRect (m + 1) → GenIntRect (m + 1))
    (k₀ : Fin (m + 1)) (P₀ : GenIntRect (m + 1)) : ℕ → Finset (GenIntRect (m + 1))
  | 0 => by classical exact if k₀.val = 0 then {P₀} else ∅
  | k + 1 => by
    classical
    exact if k₀.val = k + 1 then {P₀} else if k₀.val ≤ k then
      if hk : k + 1 < m + 1 then
        let Qk := (Finset.univ.filter fun j : Fin (m + 1) ↦ j.val ≤ k).biUnion pkg
        descSet pkg ch k₀ P₀ k ∪ ((descSet pkg ch k₀ P₀ k).filter (· ∈ Qk)).image (ch ⟨k + 1, hk⟩)
      else descSet pkg ch k₀ P₀ k
    else ∅

private lemma descSet_le {m : ℕ} (pkg : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (ch : Fin (m + 1) → GenIntRect (m + 1) → GenIntRect (m + 1)) (k₀ : Fin (m + 1))
    (P₀ : GenIntRect (m + 1)) (k : ℕ) {q : GenIntRect (m + 1)}
    (hq : q ∈ descSet pkg ch k₀ P₀ k) : k₀.val ≤ k := by
  induction k with
  | zero => dsimp only [descSet] at hq; split_ifs at hq <;> simp_all
  | succ k _ => dsimp only [descSet] at hq; split_ifs at hq <;> first | omega | simp at hq

private lemma descSet_card {m : ℕ} (pkg : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (ch : Fin (m + 1) → GenIntRect (m + 1) → GenIntRect (m + 1)) (k₀ : Fin (m + 1))
    (P₀ : GenIntRect (m + 1)) (k : ℕ) : (descSet pkg ch k₀ P₀ k).card ≤ 2 ^ (k - k₀.val) := by
  classical
  induction k with
  | zero => dsimp only [descSet]; split_ifs <;> simp
  | succ k ih =>
    dsimp only [descSet]; split_ifs with h1 h2 h3
    · simp [Nat.one_le_pow]
    · set Qk := (Finset.univ.filter fun j : Fin (m + 1) ↦ j.val ≤ k).biUnion pkg
      have hsub := (Finset.card_union_le (descSet pkg ch k₀ P₀ k)
        (((descSet pkg ch k₀ P₀ k).filter (· ∈ Qk)).image (ch ⟨k + 1, h3⟩))).trans
        (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_filter_le _ _)) _)
      rw [show k + 1 - k₀.val = (k - k₀.val) + 1 by omega, pow_succ']; omega
    · exact ih.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · simp

private lemma descSet_mono {m : ℕ} (pkg : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (ch : Fin (m + 1) → GenIntRect (m + 1) → GenIntRect (m + 1)) (k₀ : Fin (m + 1))
    (P₀ : GenIntRect (m + 1)) {a b : ℕ} (hab : a ≤ b) :
    descSet pkg ch k₀ P₀ a ⊆ descSet pkg ch k₀ P₀ b := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | @step b _ ih =>
    refine ih.trans fun q hq ↦ ?_
    rw [descSet, ite_eq_right (by have := descSet_le pkg ch k₀ P₀ b hq; omega),
      ite_eq_left (descSet_le pkg ch k₀ P₀ b hq)]
    split_ifs <;> [exact Finset.mem_union_left _ hq; exact hq]

private lemma descSet_cov {m : ℕ} (i : Fin (m + 1))
    (pkg Rnew : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (ch : Fin (m + 1) → GenIntRect (m + 1) → GenIntRect (m + 1))
    (hcov : ∀ k : Fin (m + 1), k < i →
      pkg k ⊆ Rnew k ∪ ((Finset.univ.filter fun j ↦ j < k).biUnion pkg).image (ch k)) :
    ∀ k < i.val, ∀ j : Fin (m + 1), j.val ≤ k → ∀ q ∈ pkg j,
      ∃ k₀ : Fin (m + 1), k₀ ≤ j ∧ ∃ P₀ ∈ Rnew k₀, q ∈ descSet pkg ch k₀ P₀ k := by
  intro k; induction k with
  | zero =>
    intro hk j hj q hq; obtain rfl : j = ⟨0, hk.trans i.isLt⟩ := Fin.ext (Nat.le_zero.mp hj)
    rcases Finset.mem_union.mp (hcov ⟨0, hk.trans i.isLt⟩ (Fin.mk_lt_mk.mpr hk) hq) with h | h
    · exact ⟨⟨0, hk.trans i.isLt⟩, le_rfl, q, h, by simp [descSet]⟩
    · obtain ⟨p, hp, _⟩ := Finset.mem_image.mp h; obtain ⟨j', hj', _⟩ := Finset.mem_biUnion.mp hp
      exact absurd (Finset.mem_filter.mp hj').2 (Fin.not_lt_zero j')
  | succ k ih =>
    intro hk j hj q hq; rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · obtain ⟨k₀, hk₀j, P₀, hP₀, hqm⟩ := ih (by omega) j (by omega) q hq
      exact ⟨k₀, hk₀j, P₀, hP₀, descSet_mono pkg ch k₀ P₀ (Nat.le_succ k) hqm⟩
    · have hki : k + 1 < m + 1 := hk.trans i.isLt; obtain rfl : j = ⟨k + 1, hki⟩ := Fin.ext heq
      rcases Finset.mem_union.mp (hcov ⟨k + 1, hki⟩ (Fin.mk_lt_mk.mpr hk) hq) with hnew | himg
      · exact ⟨⟨k + 1, hki⟩, le_rfl, q, hnew, by rw [descSet, ite_eq_left rfl]; simp⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp himg
        obtain ⟨j', hj'f, hpj'⟩ := Finset.mem_biUnion.mp hp
        have hj'_lt : j' < ⟨k + 1, hki⟩ := (Finset.mem_filter.mp hj'f).2
        obtain ⟨k₀, hk₀j', P₀, hP₀, hp_mem⟩ :=
          ih (by omega) j' (by change j'.val < k + 1 at hj'_lt; omega) p hpj'
        refine ⟨k₀, hk₀j'.trans hj'_lt.le, P₀, hP₀, ?_⟩
        have hk₀_le : k₀.val ≤ k := by
          change j'.val < k + 1 at hj'_lt; exact (Fin.le_def.mp hk₀j').trans (by omega)
        rw [descSet, ite_eq_right (by omega), ite_eq_left hk₀_le, dite_eq_left hki]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
          ⟨hp_mem, Finset.mem_biUnion.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change j'.val < k + 1 at hj'_lt; omega⟩, hpj'⟩⟩, rfl⟩)

private lemma descSet_dist {m baseD : ℕ} (i : Fin (m + 1))
    (pkg Rnew : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (ch : Fin (m + 1) → GenIntRect (m + 1) → GenIntRect (m + 1))
    (hch_near : ∀ k : Fin (m + 1), k < i →
      ∀ p ∈ (Finset.univ.filter fun j ↦ j < k).biUnion pkg,
        ∀ u ∈ (ch k p).toSet, ∃ v ∈ p.toSet,
          intLInfDist u v ≤ 2 * strongShiftDSeq (m + 1) baseD k) :
    let d := strongShiftDSeq (m + 1) baseD
    ∀ k (hk : k < i.val), ∀ k₀ : Fin (m + 1), k₀.val ≤ k →
      ∀ P₀ ∈ Rnew k₀, ∀ q ∈ descSet pkg ch k₀ P₀ k, ∀ u ∈ q.toSet,
        ∃ v ∈ P₀.toSet,
          intLInfDist u v ≤ 2 * ∑ s ∈ Finset.Ioc k₀ ⟨k, hk.trans i.isLt⟩, d s := by
  intro d k; induction k with
  | zero =>
    intro hk k₀ hk₀ P₀ _ q hq u hu
    obtain rfl : k₀ = ⟨0, hk.trans i.isLt⟩ := Fin.ext (Nat.le_zero.mp hk₀)
    simp only [descSet, ↓reduceIte, Finset.mem_singleton] at hq; subst hq; exact ⟨u, hu, by simp⟩
  | succ k ih =>
    intro hk k₀ hk₀ P₀ hP₀ q hq u hu
    by_cases heq : k₀.val = k + 1
    · obtain rfl : k₀ = ⟨k + 1, hk.trans i.isLt⟩ := Fin.ext heq
      rw [descSet, ite_eq_left rfl, Finset.mem_singleton] at hq; subst hq; exact ⟨u, hu, by simp⟩
    · have hk₀_le : k₀.val ≤ k := by omega
      have hk_lt : k < i.val := by omega
      have hki_lt : k + 1 < m + 1 := hk.trans i.isLt
      rw [descSet, ite_eq_right heq, ite_eq_left hk₀_le, dite_eq_left hki_lt] at hq
      have hIoc_sub : Finset.Ioc k₀ ⟨k, hk_lt.trans i.isLt⟩ ⊆ Finset.Ioc k₀ ⟨k + 1, hki_lt⟩ :=
        fun s hs ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hs).1,
          (Finset.mem_Ioc.mp hs).2.trans (Fin.mk_le_mk.mpr (Nat.le_succ k))⟩
      rcases Finset.mem_union.mp hq with hprev | himg
      · obtain ⟨v, hv, hdist⟩ := ih hk_lt k₀ hk₀_le P₀ hP₀ q hprev u hu
        exact ⟨v, hv, hdist.trans (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset hIoc_sub))⟩
      · obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp himg
        obtain ⟨hp_desc, hp_Q⟩ := Finset.mem_filter.mp hp_filt
        have hp_prev : p ∈ (Finset.univ.filter
            fun j : Fin (m + 1) ↦ j < ⟨k + 1, hki_lt⟩).biUnion pkg := by
          obtain ⟨j', hj', hpj'⟩ := Finset.mem_biUnion.mp hp_Q
          exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.lt_def.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj').2)⟩, hpj'⟩
        obtain ⟨w, hw, huw⟩ := hch_near ⟨k + 1, hki_lt⟩ (Fin.mk_lt_mk.mpr hk) p hp_prev u hu
        obtain ⟨v, hv, hwv⟩ := ih hk_lt k₀ hk₀_le P₀ hP₀ p hp_desc w hw
        have hsum_add : ∑ s ∈ Finset.Ioc k₀ ⟨k, hk_lt.trans i.isLt⟩, d s + d ⟨k + 1, hki_lt⟩ ≤
            ∑ s ∈ Finset.Ioc k₀ ⟨k + 1, hki_lt⟩, d s := by
          have hnot : ⟨k + 1, hki_lt⟩ ∉ Finset.Ioc k₀ ⟨k, hk_lt.trans i.isLt⟩ := fun h ↦ by
            have := (Finset.mem_Ioc.mp h).2; simp [Fin.le_def] at this
          rw [add_comm, ← Finset.sum_insert hnot]
          refine Finset.sum_le_sum_of_subset fun s hs ↦ ?_
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact Finset.mem_Ioc.mpr ⟨Fin.lt_def.mpr (by change k₀.val < k + 1; omega), le_rfl⟩
          · exact hIoc_sub hs'
        have := intLInfDist_triangle u w v; have := Nat.mul_le_mul_left 2 hsum_add
        dsimp only [d] at *; exact ⟨v, hv, by omega⟩

/-- Ancestor-root counting lemma: under lineage invariants up to round $i$ ($0 < i$), at most
$(m+1) \cdot 2^{m+1}$ packages $q \in \bigcup_{j < i} \mathcal{P}_j$ (shifted by $g$) have
their $(3 d_i)$-fattened $\sigma_i$-projection containing $z \in \mathbb{Z}^m$. -/
lemma card_ancestor_hit_le {m baseD : ℕ} (hb : 1 ≤ baseD) (i : Fin (m + 1)) (hi : 0 < i.val)
    (pkg Rnew : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (ch : Fin (m + 1) → GenIntRect (m + 1) → GenIntRect (m + 1))
    (hcov : ∀ k : Fin (m + 1), k < i →
      pkg k ⊆ Rnew k ∪ ((Finset.univ.filter fun j ↦ j < k).biUnion pkg).image (ch k))
    (hRnew_sep : ∀ k : Fin (m + 1), k < i → ∀ P₁ ∈ Rnew k, ∀ P₂ ∈ Rnew k,
      P₁ ≠ P₂ → ∀ u ∈ P₁.toSet, ∀ v ∈ P₂.toSet,
        strongShiftDSeq (m + 1) baseD k ≤ (u k - v k).natAbs)
    (hch_near : ∀ k : Fin (m + 1), k < i →
      ∀ p ∈ (Finset.univ.filter fun j ↦ j < k).biUnion pkg,
        ∀ u ∈ (ch k p).toSet, ∃ v ∈ p.toSet,
          intLInfDist u v ≤ 2 * strongShiftDSeq (m + 1) baseD k)
    (g : Fin (m + 1) → ℤ) (z : Fin m → ℤ)
    [DecidablePred fun q : GenIntRect (m + 1) ↦
      z ∈ (fattenDropRect i (3 * strongShiftDSeq (m + 1) baseD i) (shiftRect g q)).toSet] :
    let d := strongShiftDSeq (m + 1) baseD
    let Qprev := (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion pkg
    (Qprev.filter fun q ↦ z ∈ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet).card ≤
      (m + 1) * 2 ^ (m + 1) := by
  classical
  intro d Qprev; have hdesc_cov := descSet_cov i pkg Rnew ch hcov
  have hdesc_dist := descSet_dist i pkg Rnew ch hch_near
  let hitRoot : Fin (m + 1) → Finset (GenIntRect (m + 1)) := fun k₀ ↦
    (Rnew k₀).filter fun P₀ ↦ ∃ q ∈ descSet pkg ch k₀ P₀ (i.val - 1),
      z ∈ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet
  have hhit_le_one : ∀ k₀ : Fin (m + 1), k₀ < i → (hitRoot k₀).card ≤ 1 := by
    intro k₀ hk₀i; rw [Finset.card_le_one]; intro P₀₁ h₁ P₀₂ h₂; by_contra hne
    obtain ⟨hP₁, q₁, hq₁, hz₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hP₂, q₂, hq₂, hz₂⟩ := Finset.mem_filter.mp h₂
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq (ne_of_lt hk₀i)
    have hm₁ := mem_fattenDropRect_iff.mp hz₁ j₀; have hm₂ := mem_fattenDropRect_iff.mp hz₂ j₀
    rw [hj₀] at hm₁ hm₂; simp only [shiftRect_lower, shiftRect_upper] at hm₁ hm₂
    let clamp : GenIntRect (m + 1) → Fin (m + 1) → ℤ := fun q ↦ Function.update q.lower k₀
      (min (q.upper k₀) (max (q.lower k₀) (z j₀ - g k₀)))
    have hclamp_mem : ∀ q, clamp q ∈ q.toSet := fun q r ↦ by
      by_cases hr : r = k₀
      · subst hr; simp only [clamp, Function.update_self]; have := q.le r; omega
      · simp only [clamp, Function.update_of_ne hr]; exact q.lower_mem_toSet r
    have hu_diff : (clamp q₁ k₀ - clamp q₂ k₀).natAbs ≤ 6 * d i := by
      simp only [clamp, Function.update_self]; have := q₁.le k₀; have := q₂.le k₀; omega
    have hk₀_le_pred : k₀.val ≤ i.val - 1 := by change k₀.val < i.val at hk₀i; omega
    obtain ⟨v₁, hv₁, hdv₁⟩ := hdesc_dist (i.val - 1) (by omega) k₀ hk₀_le_pred P₀₁ hP₁ q₁ hq₁ _
      (hclamp_mem q₁)
    obtain ⟨v₂, hv₂, hdv₂⟩ := hdesc_dist (i.val - 1) (by omega) k₀ hk₀_le_pred P₀₂ hP₂ q₂ hq₂ _
      (hclamp_mem q₂)
    have hsum_le : ∑ s ∈ Finset.Ioc k₀ ⟨i.val - 1, by omega⟩, d s ≤ ∑ s ∈ Finset.Ioi k₀, d s :=
      Finset.sum_le_sum_of_subset fun s hs ↦ Finset.mem_Ioi.mpr (Finset.mem_Ioc.mp hs).1
    dsimp only [d] at hdv₁ hdv₂ hsum_le
    have hv₁_k₀ : (v₁ k₀ - clamp q₁ k₀).natAbs ≤ 2 * ∑ s ∈ Finset.Ioi k₀, d s := by
      rw [← Int.natAbs_neg, neg_sub]
      exact (natAbs_le_intLInfNorm (clamp q₁ - v₁) k₀).trans
        (hdv₁.trans (Nat.mul_le_mul_left 2 hsum_le))
    have hv₂_k₀ : (clamp q₂ k₀ - v₂ k₀).natAbs ≤ 2 * ∑ s ∈ Finset.Ioi k₀, d s :=
      (natAbs_le_intLInfNorm (clamp q₂ - v₂) k₀).trans
        (hdv₂.trans (Nat.mul_le_mul_left 2 hsum_le))
    have hsep := hRnew_sep k₀ hk₀i P₀₁ hP₁ P₀₂ hP₂ hne v₁ hv₁ v₂ hv₂
    have hm_ge2 : 1 ≤ m := by change 0 < i.val at hi; have := i.isLt; omega
    have := (by nlinarith : 64 * d i ≤ 32 * (m + 1) * d i).trans
      (thirtytwo_mul_n_strongShiftDSeq_le (baseD := baseD) hk₀i)
    have := fifteen_mul_two_sum_Ioi_strongShiftDSeq_lt (by omega : 1 ≤ m + 1) hb k₀
    have h1 := Int.natAbs_add_le (v₁ k₀ - clamp q₁ k₀) (clamp q₁ k₀ - clamp q₂ k₀)
    have h2 := Int.natAbs_add_le (v₁ k₀ - clamp q₂ k₀) (clamp q₂ k₀ - v₂ k₀)
    rw [show (v₁ k₀ - clamp q₁ k₀) + (clamp q₁ k₀ - clamp q₂ k₀) = v₁ k₀ - clamp q₂ k₀ by ring]
      at h1
    rw [show (v₁ k₀ - clamp q₂ k₀) + (clamp q₂ k₀ - v₂ k₀) = v₁ k₀ - v₂ k₀ by ring] at h2
    dsimp only [d] at *; omega
  have hsub_tot : Qprev.filter (fun q ↦ z ∈ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet)
      ⊆ (Finset.univ.filter fun k₀ : Fin (m + 1) ↦ k₀ < i).biUnion fun k₀ ↦
          (hitRoot k₀).biUnion fun P₀ ↦ descSet pkg ch k₀ P₀ (i.val - 1) := by
    intro q hq; obtain ⟨hq_Q, hz⟩ := Finset.mem_filter.mp hq
    obtain ⟨j, hjf, hqj⟩ := Finset.mem_biUnion.mp hq_Q; have hji := (Finset.mem_filter.mp hjf).2
    obtain ⟨k₀, hk₀j, P₀, hP₀, hq_desc⟩ :=
      hdesc_cov (i.val - 1) (by omega) j (by change j.val < i.val at hji; omega) q hqj
    exact Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hk₀j.trans_lt hji⟩, Finset.mem_biUnion.mpr
      ⟨P₀, Finset.mem_filter.mpr ⟨hP₀, q, hq_desc, hz⟩, hq_desc⟩⟩
  calc (Qprev.filter fun q ↦ z ∈ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet).card
      ≤ ((Finset.univ.filter fun k₀ : Fin (m + 1) ↦ k₀ < i).biUnion fun k₀ ↦
          (hitRoot k₀).biUnion fun P₀ ↦ descSet pkg ch k₀ P₀ (i.val - 1)).card :=
        Finset.card_le_card hsub_tot
    _ ≤ ∑ k₀ ∈ Finset.univ.filter (fun k₀ : Fin (m + 1) ↦ k₀ < i), 2 ^ (m + 1) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k₀ hk₀ ↦ by
          refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun P₀ _ ↦
            (descSet_card pkg ch k₀ P₀ (i.val - 1)).trans (Nat.pow_le_pow_right (by decide)
              (show i.val - 1 - k₀.val ≤ m + 1 by have := i.isLt; omega))).trans ?_)
          have hcard1 := hhit_le_one k₀ (Finset.mem_filter.mp hk₀).2
          rw [Finset.sum_const, smul_eq_mul]
          simpa using Nat.mul_le_mul_right (2 ^ (m + 1)) hcard1)
    _ ≤ (m + 1) * 2 ^ (m + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right (2 ^ (m + 1)) ((Finset.card_filter_le _ _).trans (by simp))

end LocalGeometryAndAncestors

section InductiveStepDefinitions

/-- Avoiding-subrectangle map `Rp` used in `Arxiv250200598.buildStepCore`. -/
noncomputable def buildStepRp {m : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i) (i : Fin (m + 1)) (R p : GenIntRect (m + 1)) :
    GenIntRect (m + 1) := by
  classical
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  have hreq_d : req i ≤ strongShiftDSeq (m + 1) (Finset.univ.sup req) i :=
    (Finset.le_sup (Finset.mem_univ i)).trans (baseD_lt_strongShiftDSeq (by omega) hb i).le
  exact if hp : p.toSet ⊆ R.toSet ∧ p.sideCard i ≤ R.sideCard i / 2 ∧
      8 * strongShiftDSeq (m + 1) (Finset.univ.sup req) i ≤ R.sideCard i then
    (exists_avoiding_subrect (hreq i) hreq_d i R p hp.1 hp.2.1 hp.2.2).choose else R

/-- Specification of `Arxiv250200598.buildStepRp` under its domain hypotheses. -/
lemma buildStepRp_spec {m : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i) (i : Fin (m + 1)) (R p : GenIntRect (m + 1))
    (hp1 : p.toSet ⊆ R.toSet) (hp2 : p.sideCard i ≤ R.sideCard i / 2)
    (hp3 : 8 * strongShiftDSeq (m + 1) (Finset.univ.sup req) i ≤ R.sideCard i) :
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req) i
    let q := buildStepRp req hreq i R p
    q.toSet ⊆ R.toSet ∧ (∀ x ∈ q.toSet, ∃ y ∈ p.toSet, intLInfDist x y ≤ 2 * d) ∧
    (∀ k : Fin (m + 1), k ≠ i → q.lower k = max (R.lower k) (p.lower k - 2 * (d : ℤ)) ∧
      q.upper k = min (R.upper k) (p.upper k + 2 * (d : ℤ))) ∧
    req i ≤ q.sideCard i ∧ q.sideCard i ≤ d ∧
    (∀ k : Fin (m + 1), k ≠ i → q.sideCard k ≤ p.sideCard k + 4 * d) ∧
    (d : ℕ∞) ≤ setLInfDist q.toSet p.toSet := by
  classical
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  have hreq_d : req i ≤ strongShiftDSeq (m + 1) (Finset.univ.sup req) i :=
    (Finset.le_sup (Finset.mem_univ i)).trans (baseD_lt_strongShiftDSeq (by omega) hb i).le
  have h := (exists_avoiding_subrect (hreq i) hreq_d i R p hp1 hp2 hp3).choose_spec
  rw [show buildStepRp req hreq i R p =
      (exists_avoiding_subrect (hreq i) hreq_d i R p hp1 hp2 hp3).choose from by
    dsimp only [buildStepRp]; exact dite_eq_left ⟨hp1, hp2, hp3⟩]
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Grid-partition subcells `𝒮` (with `Pdiv` and `Pkeep`) used in `buildStepCore`. -/
noncomputable def buildStepSubcells {m : ℕ} (req : Fin (m + 1) → ℕ) (i : Fin (m + 1))
    (R : GenIntRect (m + 1)) (Sproj : Finset (GenIntRect m)) (nearby : Finset (Fin (m + 1) → ℤ))
    (nearPrev : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))) :
    Finset (GenIntRect m) × Finset (GenIntRect m) × Finset (GenIntRect m) := by
  classical
  let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
  have hK_pos : 1 ≤ strongShiftSubdiv (m + 1) := by
    have := ninetysix_le_strongShiftSubdiv (n := m + 1) (by omega); omega
  let ancRects : Finset (GenIntRect m) := Sproj ∪ nearby.biUnion fun g ↦
    (nearPrev g).image fun q ↦ fattenDropRect i (3 * d i) (shiftRect g q)
  let Pdiv := (exists_genIntRect_grid_partition (R.dropCoord i) ancRects.card
    fun t ↦ (ancRects.equivFin.symm t).1).choose
  let Pkeep := Pdiv.filter fun U ↦ ∀ T ∈ Sproj, Disjoint U.toSet T.toSet
  exact (Pdiv, Pkeep, Pkeep.biUnion fun U ↦
    (exists_subdivide_genIntRect_le (k := strongShiftSubdiv (m + 1)) hK_pos U).choose)

/-- Specification of `Arxiv250200598.buildStepSubcells`. -/
lemma buildStepSubcells_spec {m : ℕ} (req : Fin (m + 1) → ℕ) (i : Fin (m + 1))
    (R : GenIntRect (m + 1)) (Sproj : Finset (GenIntRect m)) (nearby : Finset (Fin (m + 1) → ℤ))
    (nearPrev : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))) :
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req); let K_sub := strongShiftSubdiv (m + 1)
    let res := buildStepSubcells req i R Sproj nearby nearPrev
    let ancRects := Sproj ∪ nearby.biUnion fun g ↦
      (nearPrev g).image fun q ↦ fattenDropRect i (3 * d i) (shiftRect g q)
    res.1.card ≤ (2 * ancRects.card + 1) ^ m ∧ (⋃ U ∈ res.1, U.toSet) = (R.dropCoord i).toSet ∧
    (∀ U ∈ res.1, ∀ T ∈ Sproj, U.toSet ⊆ T.toSet ∨ Disjoint U.toSet T.toSet) ∧
    (∀ U ∈ res.1, ∀ g ∈ nearby, ∀ q ∈ nearPrev g,
      U.toSet ⊆ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet ∨
      Disjoint U.toSet (fattenDropRect i (3 * d i) (shiftRect g q)).toSet) ∧
    (∀ U, U ∈ res.2.1 ↔ U ∈ res.1 ∧ ∀ T ∈ Sproj, Disjoint U.toSet T.toSet) ∧
    (∀ U ∈ res.2.1, ∀ y ∈ U.toSet, ∃ s ∈ res.2.2, y ∈ s.toSet) ∧
    (∀ s ∈ res.2.2, ∃ U ∈ res.2.1, s.toSet ⊆ U.toSet ∧
      ∀ r : Fin m, s.sideCard r ≤ R.sideCard (i.succAbove r) / K_sub + 1) ∧
    res.2.2.card ≤ res.2.1.card * K_sub ^ m := by
  classical
  dsimp only [buildStepSubcells]; set d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
  have hK_pos : 1 ≤ strongShiftSubdiv (m + 1) := by
    have := ninetysix_le_strongShiftSubdiv (n := m + 1) (by omega); omega
  set ancRects : Finset (GenIntRect m) := Sproj ∪ nearby.biUnion fun g ↦
    (nearPrev g).image fun q ↦ fattenDropRect i (3 * d i) (shiftRect g q)
  set eAnc := ancRects.equivFin.symm
  set hpart := (exists_genIntRect_grid_partition (R.dropCoord i) ancRects.card
    fun t ↦ (eAnc t).1).choose_spec
  set sub := fun U ↦
    (exists_subdivide_genIntRect_le (k := strongShiftSubdiv (m + 1)) hK_pos U).choose
  have hsub_spec : ∀ U, (sub U).card ≤ strongShiftSubdiv (m + 1) ^ m ∧
      (⋃ s ∈ sub U, s.toSet) = U.toSet ∧ ∀ s ∈ sub U, ∀ r : Fin m,
        s.sideCard r ≤ U.sideCard r / strongShiftSubdiv (m + 1) + 1 := fun U ↦
    let hs := (exists_subdivide_genIntRect_le (k := strongShiftSubdiv (m + 1)) hK_pos U).choose_spec
    ⟨hs.1, hs.2.2.1, fun s hsm r ↦ (hs.2.2.2 s hsm r).2⟩
  refine ⟨hpart.1, hpart.2.2.1, fun U hU T hT ↦ ?_, fun U hU g hg q hq ↦ ?_,
    fun U ↦ Finset.mem_filter, fun U hU y hy ↦ ?_, fun s hs ↦ ?_, ?_⟩
  · simpa [eAnc] using hpart.2.2.2 U hU (eAnc.symm ⟨T, Finset.mem_union_left _ hT⟩)
  · simpa [eAnc] using hpart.2.2.2 U hU (eAnc.symm ⟨_, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩)⟩)
  · rw [← (hsub_spec U).2.1] at hy; obtain ⟨s, hsu, hys⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨s, Finset.mem_biUnion.mpr ⟨U, hU, hsu⟩, hys⟩
  · obtain ⟨U, hUK, hsu⟩ := Finset.mem_biUnion.mp hs
    have hUR : U.toSet ⊆ (R.dropCoord i).toSet :=
      (Set.subset_biUnion_of_mem (Finset.mem_filter.mp hUK).1).trans hpart.2.2.1.subset
    have hU_le : ∀ r : Fin m, U.sideCard r ≤ R.sideCard (i.succAbove r) := fun r ↦ by
      have hb := (GenIntRect.subset_toSet_iff.mp hUR) r
      rw [GenIntRect.sideCard_def, GenIntRect.sideCard_def]; simp at hb ⊢; omega
    exact ⟨U, hUK, (Set.subset_biUnion_of_mem hsu).trans (hsub_spec U).2.1.subset, fun r ↦
      ((hsub_spec U).2.2 s hsu r).trans (Nat.add_le_add_right (Nat.div_le_div_right (hU_le r)) 1)⟩
  · exact Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun U _ ↦ (hsub_spec U).1).trans (by simp))

/-- Forbidden coordinate-$i$ intervals `J` used in `Arxiv250200598.buildStepCore`. -/
noncomputable def buildStepJ {m : ℕ} (d : ℕ) (R : GenIntRect (m + 1))
    (Rspecial : Finset (GenIntRect (m + 1))) (nearby : Finset (Fin (m + 1) → ℤ))
    (nearSame : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (i : Fin (m + 1)) : Finset (ℤ × ℤ) := by
  classical
  exact {(R.lower i, R.lower i + (d : ℤ) - 1), (R.upper i + 1 - (d : ℤ), R.upper i)} ∪
    Rspecial.image (fun q ↦ (q.lower i, q.upper i)) ∪
    nearby.biUnion fun g ↦ (nearSame g).image fun q ↦ (g i + q.lower i, g i + q.upper i)

/-- Membership characterization for `Arxiv250200598.buildStepJ`. -/
lemma mem_buildStepJ {m : ℕ} {d : ℕ} {R : GenIntRect (m + 1)}
    {Rspecial : Finset (GenIntRect (m + 1))} {nearby : Finset (Fin (m + 1) → ℤ)}
    {nearSame : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    {i : Fin (m + 1)} {p : ℤ × ℤ} :
    p ∈ buildStepJ d R Rspecial nearby nearSame i ↔
      p = (R.lower i, R.lower i + (d : ℤ) - 1) ∨ p = (R.upper i + 1 - (d : ℤ), R.upper i) ∨
      (∃ q ∈ Rspecial, p = (q.lower i, q.upper i)) ∨
      (∃ g ∈ nearby, ∃ q ∈ nearSame g, p = (g i + q.lower i, g i + q.upper i)) := by
  classical simp [buildStepJ, eq_comm]

/-- Cardinality upper bound for `Arxiv250200598.buildStepJ`. -/
lemma card_buildStepJ_le {m : ℕ} (d : ℕ) (R : GenIntRect (m + 1))
    (Rspecial : Finset (GenIntRect (m + 1))) (nearby : Finset (Fin (m + 1) → ℤ))
    (nearSame : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))) (i : Fin (m + 1)) :
    (buildStepJ d R Rspecial nearby nearSame i).card ≤
      2 + Rspecial.card + ∑ g ∈ nearby, (nearSame g).card := by
  classical
  rw [buildStepJ]
  have h1 : ({(R.lower i, R.lower i + (d : ℤ) - 1),
      (R.upper i + 1 - (d : ℤ), R.upper i)} : Finset (ℤ × ℤ)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have h3 : (nearby.biUnion fun g ↦ (nearSame g).image fun q ↦
      (g i + q.lower i, g i + q.upper i)).card ≤ ∑ g ∈ nearby, (nearSame g).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ ↦ Finset.card_image_le)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add h1 Finset.card_image_le)) h3)

/-- Ancestor-interval family `anc s` used in `Arxiv250200598.buildStepCore`. -/
noncomputable def buildStepAnc {m : ℕ} (d : ℕ) (i : Fin (m + 1))
    (nearby : Finset (Fin (m + 1) → ℤ))
    (nearPrev : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (s : GenIntRect m) : Finset (ℤ × ℤ) := by
  classical
  exact nearby.biUnion fun g ↦ ((nearPrev g).filter fun q ↦
    s.toSet ⊆ (fattenDropRect i (3 * d) (shiftRect g q)).toSet).image
    fun q ↦ (g i + q.lower i - 2 * (d : ℤ), g i + q.upper i + 2 * (d : ℤ))

/-- Membership characterization for `Arxiv250200598.buildStepAnc`. -/
lemma mem_buildStepAnc {m : ℕ} {d : ℕ} {i : Fin (m + 1)} {nearby : Finset (Fin (m + 1) → ℤ)}
    {nearPrev : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    {s : GenIntRect m} {p : ℤ × ℤ} :
    p ∈ buildStepAnc d i nearby nearPrev s ↔ ∃ g ∈ nearby, ∃ q ∈ nearPrev g,
      s.toSet ⊆ (fattenDropRect i (3 * d) (shiftRect g q)).toSet ∧
      p = (g i + q.lower i - 2 * (d : ℤ), g i + q.upper i + 2 * (d : ℤ)) := by
  classical simp [buildStepAnc, eq_comm, and_assoc]

/-- Pure combinatorial step constructing the round-$i$ package collection (and returning the new
and special subcollections) from finite local rectangle and neighbor data. -/
noncomputable def buildStepCore {m : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i) (i : Fin (m + 1)) (R : GenIntRect (m + 1))
    (Qprev : Finset (GenIntRect (m + 1))) (nearby : Finset (Fin (m + 1) → ℤ))
    (nearPrev nearSame : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))) :
    Finset (GenIntRect (m + 1)) × Finset (GenIntRect (m + 1)) ×
      (GenIntRect (m + 1) → GenIntRect (m + 1)) := by
  classical
  let baseD := Finset.univ.sup req
  have hb : 1 ≤ baseD := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  let d := strongShiftDSeq (m + 1) baseD
  have hdi_pos : 1 ≤ d i := one_le_strongShiftDSeq (by omega) hb i
  have hreq_d : req i ≤ d i :=
    (Finset.le_sup (Finset.mem_univ i)).trans (baseD_lt_strongShiftDSeq (by omega) hb i).le
  let B := strongShiftD1 (m + 1) baseD (by omega) / (3 * d i)
  let Rp := buildStepRp req hreq i R; let Rspecial := Qprev.image Rp
  let 𝒮 := (buildStepSubcells req i R (Rspecial.image (GenIntRect.dropCoord i))
    nearby nearPrev).2.2
  let J := buildStepJ (d i) R Rspecial nearby nearSame i
  let anc := buildStepAnc (d i) i nearby nearPrev
  exact if hvalid : (3 * d i * B ≤ R.sideCard i) ∧
      (∀ s ∈ 𝒮, s.toSet ⊆ (R.dropCoord i).toSet) ∧
      (∀ p ∈ J, p.2 - p.1 ≤ (d i : ℤ)) ∧ (∀ s ∈ 𝒮, 2 * J.card + 𝒮.card +
        ∑ p ∈ anc s, ((p.2 - p.1 + 1).toNat / (3 * d i) + 2) ≤ B) then
    let Rnew := (exists_strongShift_1dir_blocks hdi_pos (hreq i) hreq_d i R hvalid.1 𝒮
      hvalid.2.1 J hvalid.2.2.1 anc hvalid.2.2.2).choose
    (Rnew ∪ Rspecial, Rnew, Rp)
  else (∅, ∅, Rp)

/-- Specification of `Arxiv250200598.buildStepCore` when its validity condition holds. -/
lemma buildStepCore_spec {m : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i) (i : Fin (m + 1)) (R : GenIntRect (m + 1))
    (Qprev : Finset (GenIntRect (m + 1))) (nearby : Finset (Fin (m + 1) → ℤ))
    (nearPrev nearSame : (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))) :
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
    let B := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) / (3 * d i)
    let Rp := buildStepRp req hreq i R; let Rspecial := Qprev.image Rp
    let 𝒮 := (buildStepSubcells req i R (Rspecial.image (GenIntRect.dropCoord i))
      nearby nearPrev).2.2
    let J := buildStepJ (d i) R Rspecial nearby nearSame i
    let anc := buildStepAnc (d i) i nearby nearPrev
    (3 * d i * B ≤ R.sideCard i) → (∀ s ∈ 𝒮, s.toSet ⊆ (R.dropCoord i).toSet) →
    (∀ p ∈ J, p.2 - p.1 ≤ (d i : ℤ)) → (∀ s ∈ 𝒮, 2 * J.card + 𝒮.card +
      ∑ p ∈ anc s, ((p.2 - p.1 + 1).toNat / (3 * d i) + 2) ≤ B) →
    let res := buildStepCore req hreq i R Qprev nearby nearPrev nearSame
    res.1 = res.2.1 ∪ Rspecial ∧ res.2.2 = Rp ∧ res.2.1.card = 𝒮.card ∧
    (∀ q ∈ res.2.1, q.toSet ⊆ R.toSet ∧ q.sideCard i = req i) ∧
    res.2.1.image (GenIntRect.dropCoord i) = 𝒮 ∧
    (∀ q₁ ∈ res.2.1, ∀ q₂ ∈ res.2.1, q₁ ≠ q₂ →
      ∀ x ∈ q₁.toSet, ∀ y ∈ q₂.toSet, d i ≤ (x i - y i).natAbs) ∧
    (∀ q ∈ res.2.1, ∀ p ∈ J, ∀ x ∈ q.toSet, ∀ t ∈ Set.Icc p.1 p.2, d i ≤ (x i - t).natAbs) ∧
    (∀ s : 𝒮, ∃ q ∈ res.2.1, q.dropCoord i = s.1 ∧ ∀ p ∈ anc s.1,
      ∀ x ∈ q.toSet, ∀ t ∈ Set.Icc p.1 p.2, d i ≤ (x i - t).natAbs) := by
  classical
  intro d B Rp Rspecial 𝒮 J anc h1 h2 h3 h4
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  have hdi_pos : 1 ≤ d i := one_le_strongShiftDSeq (by omega) hb i
  have hreq_d : req i ≤ d i :=
    (Finset.le_sup (Finset.mem_univ i)).trans (baseD_lt_strongShiftDSeq (by omega) hb i).le
  have hvalid := And.intro h1 (And.intro h2 (And.intro h3 h4))
  set Rnew := (exists_strongShift_1dir_blocks hdi_pos (hreq i) hreq_d i R hvalid.1 𝒮 hvalid.2.1 J
    hvalid.2.2.1 anc hvalid.2.2.2).choose
  have hspec := (exists_strongShift_1dir_blocks hdi_pos (hreq i) hreq_d i R hvalid.1 𝒮
    hvalid.2.1 J hvalid.2.2.1 anc hvalid.2.2.2).choose_spec
  rw [show buildStepCore req hreq i R Qprev nearby nearPrev nearSame = (Rnew ∪ Rspecial, Rnew, Rp)
    from by dsimp only [buildStepCore]; exact dite_eq_left hvalid]
  exact ⟨rfl, rfl, hspec⟩

/-- Radius $D_1 + d_0$ for nearby marker-region lookups in `Arxiv250200598.buildStep`. -/
abbrev shiftBallRad (n : ℕ) (req : Fin n → ℕ) (hn : 1 ≤ n) : ℕ :=
  strongShiftD1 n (Finset.univ.sup req) hn + strongShiftDSeq n (Finset.univ.sup req) ⟨0, hn⟩

/-- Nearby nonzero basepoint displacements around `x` within `shiftBallRad`. -/
noncomputable def buildStepNearby {n : ℕ} (req : Fin n → ℕ) (hn : 1 ≤ n)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n)
    (x : addFreePart Bool (Fin n → ℤ)) : Finset (Fin n → ℤ) := by
  classical
  exact (supBallFinset n (shiftBallRad n req hn)).filter fun g ↦
    g ≠ 0 ∧ ∀ k, (reg (freeShift g x)).lower k = 0

/-- Membership characterization for `Arxiv250200598.buildStepNearby`. -/
lemma mem_buildStepNearby {n : ℕ} {req : Fin n → ℕ} {hn : 1 ≤ n}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    {x : addFreePart Bool (Fin n → ℤ)} {g : Fin n → ℤ} :
    g ∈ buildStepNearby req hn reg x ↔ g ∈ supBallFinset n (shiftBallRad n req hn) ∧
      g ≠ 0 ∧ ∀ k, (reg (freeShift g x)).lower k = 0 := by classical simp [buildStepNearby]

/-- Prior-round package lookup at nearby shifted basepoints around `x`. -/
noncomputable def buildStepNearPrev {m : ℕ} (req : Fin (m + 1) → ℕ)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)) (i : Fin (m + 1))
    (prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (x : addFreePart Bool (Fin (m + 1) → ℤ)) (g : Fin (m + 1) → ℤ) :
    Finset (GenIntRect (m + 1)) := by
  classical
  exact if g ∈ buildStepNearby req (by omega) reg x then
    (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion fun j ↦ prev j (freeShift g x)
  else ∅

/-- Membership characterization for `Arxiv250200598.buildStepNearPrev`. -/
lemma mem_buildStepNearPrev {m : ℕ} {req : Fin (m + 1) → ℕ}
    {reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)} {i : Fin (m + 1)}
    {prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} {g : Fin (m + 1) → ℤ} {q : GenIntRect (m + 1)} :
    q ∈ buildStepNearPrev req reg i prev x g ↔
      g ∈ buildStepNearby req (by omega) reg x ∧ ∃ j < i, q ∈ prev j (freeShift g x) := by
  classical by_cases hg : g ∈ buildStepNearby req (by omega) reg x <;> simp [buildStepNearPrev, hg]

/-- Same-round already-processed package lookup at nearby shifted basepoints around `x`. -/
noncomputable def buildStepNearSame {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ))) (h : ℕ)
    (samePrev : addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (x : addFreePart Bool (Fin (m + 1) → ℤ)) (g : Fin (m + 1) → ℤ) :
    Finset (GenIntRect (m + 1)) := by
  classical
  exact if g ∈ buildStepNearby req (by omega) reg x ∧
      ∃ j : Fin H, j.1 < h ∧ freeShift g x ∈ Xp j then samePrev (freeShift g x) else ∅

/-- Membership characterization for `Arxiv250200598.buildStepNearSame`. -/
lemma mem_buildStepNearSame {m H : ℕ} {req : Fin (m + 1) → ℕ}
    {reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)}
    {Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ))} {h : ℕ}
    {samePrev : addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} {g : Fin (m + 1) → ℤ} {q : GenIntRect (m + 1)} :
    q ∈ buildStepNearSame req reg Xp h samePrev x g ↔
      g ∈ buildStepNearby req (by omega) reg x ∧
      (∃ j : Fin H, j.1 < h ∧ freeShift g x ∈ Xp j) ∧ q ∈ samePrev (freeShift g x) := by
  classical
  by_cases hg : g ∈ buildStepNearby req (by omega) reg x ∧
      ∃ j : Fin H, j.1 < h ∧ freeShift g x ∈ Xp j
  · simp [buildStepNearSame, hg]
  · simp only [buildStepNearSame, hg, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
    exact fun h1 hj _ ↦ hg ⟨h1, hj⟩

/-- Pointwise inductive step updating the package collection at `x` in round `i` and step `h`. -/
noncomputable def buildStep {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ))) (i : Fin (m + 1)) (h : ℕ)
    (prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (samePrev : addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (x : addFreePart Bool (Fin (m + 1) → ℤ)) : Finset (GenIntRect (m + 1)) :=
  (buildStepCore req hreq i (reg x)
    ((Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion fun j ↦ prev j x)
    (buildStepNearby req (by omega) reg x) (buildStepNearPrev req reg i prev x)
    (buildStepNearSame req reg Xp h samePrev x)).1

/-- Accumulated package map after processing steps `0, ..., h` of round `i`. -/
noncomputable def stepPkg {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ))) (i : Fin (m + 1))
    (prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))) :
    ℕ → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))
  | 0, x => by
    classical exact if hx : ∃ hh : 0 < H, x ∈ Xp ⟨0, hh⟩ then
      buildStep req hreq reg Xp i 0 prev (fun _ ↦ ∅) x else ∅
  | h + 1, x => by
    classical exact if hx : ∃ hh : h + 1 < H, x ∈ Xp ⟨h + 1, hh⟩ then
      buildStep req hreq reg Xp i (h + 1) prev (stepPkg req hreq reg Xp i prev h) x
    else stepPkg req hreq reg Xp i prev h x

/-- Recursive round-$i$ package map iterating `Arxiv250200598.stepPkg` over all $H$ steps. -/
noncomputable def roundPkg {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ)))
    (i : ℕ) (x : addFreePart Bool (Fin (m + 1) → ℤ)) : Finset (GenIntRect (m + 1)) :=
  if hi : i < m + 1 then
    stepPkg req hreq reg Xp ⟨i, hi⟩
      (fun j y ↦ if _hj : j.val < i then roundPkg req hreq reg Xp j.val y else ∅) H x
  else ∅
termination_by i

private lemma isLocallyConstant_buildStep {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    {reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)} (hreg : IsLocallyConstant reg)
    {Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ))} (hXp : ∀ j, IsClopen (Xp j))
    (i : Fin (m + 1)) (h : ℕ)
    {prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    (hprev : ∀ j : Fin (m + 1), j < i → IsLocallyConstant (prev j))
    {samePrev : addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    (hsame : IsLocallyConstant samePrev) :
    IsLocallyConstant (buildStep req hreq reg Xp i h prev samePrev) := by
  classical
  let f : ℕ → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)) :=
    fun t x ↦ if ht : t < i.val then prev ⟨t, ht.trans i.isLt⟩ x else ∅
  have hf : ∀ t < i.val, IsLocallyConstant (f t) := fun t ht ↦ by
    rw [show f t = prev ⟨t, ht.trans i.isLt⟩ from funext fun x ↦ dite_eq_left ht]
    exact hprev ⟨t, ht.trans i.isLt⟩ (Fin.mk_lt_mk.mpr ht)
  rw [IsLocallyConstant.iff_exists_open]; intro x₀
  obtain ⟨U, hUo, hx₀U, hU⟩ :=
    exists_open_agree_ball (shiftBallRad (m + 1) req (by omega)) i.val hreg hXp hf hsame x₀
  refine ⟨U, hUo, hx₀U, fun x hx ↦ ?_⟩
  have h0 := hU x hx 0 (mem_supBallFinset_iff.mpr (by rw [intVecSupNorm_zero]; omega))
  rw [freeShift_zero, freeShift_zero] at h0
  have hQ_eq : (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion (fun j ↦ prev j x) =
      (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion (fun j ↦ prev j x₀) :=
    Finset.biUnion_congr rfl fun j hj ↦ by
      have hjlt : j.val < i.val := (Finset.mem_filter.mp hj).2
      have hfeq := h0.2.2.1 j.val hjlt; dsimp only [f] at hfeq
      rw [dite_eq_left hjlt, dite_eq_left hjlt] at hfeq; simpa using hfeq
  have hnear_eq : buildStepNearby req (by omega) reg x =
      buildStepNearby req (by omega) reg x₀ := by
    ext g; simp only [mem_buildStepNearby]
    exact and_congr_right fun hgB ↦ and_congr_right fun _ ↦ by rw [(hU x hx g hgB).1]
  have hnp_eq : buildStepNearPrev req reg i prev x = buildStepNearPrev req reg i prev x₀ := by
    funext g; ext q; simp only [mem_buildStepNearPrev, hnear_eq]
    refine and_congr_right fun hg ↦ exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
    have hfeq := (hU x hx g (mem_buildStepNearby.mp hg).1).2.2.1 j.val (Fin.lt_def.mp hj)
    dsimp only [f] at hfeq; rw [dite_eq_left (Fin.lt_def.mp hj), dite_eq_left (Fin.lt_def.mp hj)]
      at hfeq
    simpa using congrArg (q ∈ ·) hfeq
  have hns_eq : buildStepNearSame req reg Xp h samePrev x =
      buildStepNearSame req reg Xp h samePrev x₀ := by
    funext g; ext q; simp only [mem_buildStepNearSame, hnear_eq]
    refine and_congr_right fun hg ↦ ?_
    have hag := hU x hx g (mem_buildStepNearby.mp hg).1
    exact and_congr (exists_congr fun j ↦ and_congr_right fun _ ↦ hag.2.1 j) (by rw [hag.2.2.2])
  dsimp only [buildStep]; rw [h0.1, hQ_eq, hnear_eq, hnp_eq, hns_eq]

private lemma isLocallyConstant_stepPkg {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    {reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)} (hreg : IsLocallyConstant reg)
    {Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ))} (hXp : ∀ j, IsClopen (Xp j))
    (i : Fin (m + 1))
    {prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    (hprev : ∀ j : Fin (m + 1), j < i → IsLocallyConstant (prev j)) (h : ℕ) :
    IsLocallyConstant (stepPkg req hreq reg Xp i prev h) := by
  classical
  have hl_ite : ∀ {S : Set (addFreePart Bool (Fin (m + 1) → ℤ))}
      {f₁ f₂ : _ → Finset (GenIntRect (m + 1))}, IsClopen S → IsLocallyConstant f₁ →
      IsLocallyConstant f₂ → IsLocallyConstant fun x ↦ if x ∈ S then f₁ x else f₂ x := by
    intro S f₁ f₂ hS hf₁ hf₂; rw [IsLocallyConstant.iff_exists_open]; intro x₀
    obtain ⟨U₁, hU₁o, hx₁, hU₁⟩ := hf₁.exists_open x₀
    obtain ⟨U₂, hU₂o, hx₂, hU₂⟩ := hf₂.exists_open x₀
    by_cases hx₀ : x₀ ∈ S
    · exact ⟨U₁ ∩ S, hU₁o.inter hS.isOpen, ⟨hx₁, hx₀⟩,
        fun x hx ↦ by rw [ite_eq_left hx.2, ite_eq_left hx₀, hU₁ x hx.1]⟩
    · exact ⟨U₂ ∩ Sᶜ, hU₂o.inter hS.isClosed.isOpen_compl, ⟨hx₂, hx₀⟩,
        fun x hx ↦ by rw [ite_eq_right hx.2, ite_eq_right hx₀, hU₂ x hx.1]⟩
  induction h with
  | zero =>
    by_cases hh : 0 < H
    · rw [show stepPkg req hreq reg Xp i prev 0 = fun x ↦ if x ∈ Xp ⟨0, hh⟩ then
          buildStep req hreq reg Xp i 0 prev (fun _ ↦ ∅) x else ∅ from
        funext fun x ↦ by simp [stepPkg, hh]]
      exact hl_ite (hXp ⟨0, hh⟩)
        (isLocallyConstant_buildStep req hreq hreg hXp i 0 hprev (IsLocallyConstant.const _))
        (IsLocallyConstant.const _)
    · rw [show stepPkg req hreq reg Xp i prev 0 = fun _ ↦ ∅ from
        funext fun x ↦ by simp [stepPkg, hh]]; exact IsLocallyConstant.const _
  | succ h ih =>
    by_cases hh : h + 1 < H
    · rw [show stepPkg req hreq reg Xp i prev (h + 1) = fun x ↦ if x ∈ Xp ⟨h + 1, hh⟩ then
          buildStep req hreq reg Xp i (h + 1) prev (stepPkg req hreq reg Xp i prev h) x
        else stepPkg req hreq reg Xp i prev h x from funext fun x ↦ by simp [stepPkg, hh]]
      exact hl_ite (hXp ⟨h + 1, hh⟩)
        (isLocallyConstant_buildStep req hreq hreg hXp i (h + 1) hprev ih) ih
    · rw [show stepPkg req hreq reg Xp i prev (h + 1) = stepPkg req hreq reg Xp i prev h from
        funext fun x ↦ by simp [stepPkg, hh]]; exact ih

/-- The recursive round package map `Arxiv250200598.roundPkg` is locally constant for every
round `i`. -/
lemma isLocallyConstant_roundPkg {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    {reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)} (hreg : IsLocallyConstant reg)
    {Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ))} (hXp : ∀ j, IsClopen (Xp j))
    (i : ℕ) : IsLocallyConstant (roundPkg req hreq reg Xp i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < m + 1
    · rw [show roundPkg req hreq reg Xp i = stepPkg req hreq reg Xp ⟨i, hi⟩
          (fun j y ↦ if _hj : j.val < i then roundPkg req hreq reg Xp j.val y else ∅) H from
        funext fun x ↦ by rw [roundPkg]; exact dite_eq_left hi]
      refine isLocallyConstant_stepPkg req hreq hreg hXp ⟨i, hi⟩ (fun j hj ↦ ?_) H
      rw [show (fun y ↦ if _h : j.val < i then roundPkg req hreq reg Xp j.val y else ∅) =
          roundPkg req hreq reg Xp j.val from funext fun y ↦ dite_eq_left hj]
      exact ih j.val hj
    · rw [show roundPkg req hreq reg Xp i = fun _ ↦ ∅ from
        funext fun x ↦ by rw [roundPkg]; exact dite_eq_right hi]; exact IsLocallyConstant.const _

/-- Evaluation of `Arxiv250200598.stepPkg` on `x ∈ Xp k` at step `h ≥ k.val`. -/
lemma stepPkg_eq_of_mem {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ)))
    (hdisj : Pairwise fun h₁ h₂ ↦ Disjoint (Xp h₁) (Xp h₂)) (i : Fin (m + 1))
    (prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    {k : Fin H} {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx : x ∈ Xp k) :
    ∀ h : ℕ, k.val ≤ h → stepPkg req hreq reg Xp i prev h x =
      buildStep req hreq reg Xp i k.val prev
        (if _hk0 : k.val = 0 then (fun _ ↦ ∅) else stepPkg req hreq reg Xp i prev (k.val - 1))
        x := by
  intro h hk; induction h with
  | zero =>
    have hh : 0 < H := Nat.zero_lt_of_lt k.isLt
    obtain rfl : k = ⟨0, hh⟩ := Fin.ext (Nat.le_zero.mp hk)
    rw [stepPkg, dite_eq_left ⟨hh, hx⟩, dite_eq_left rfl]
  | succ h ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · have hx_not : ¬ ∃ hh : h + 1 < H, x ∈ Xp ⟨h + 1, hh⟩ := by
        rintro ⟨hh, hx'⟩; exact Set.disjoint_left.mp (hdisj (fun he ↦ by
          have := congrArg Fin.val he; simp at this; omega)) hx hx'
      rw [stepPkg, dite_eq_right hx_not]; exact ih (by omega)
    · have hhk : h + 1 < H := heq ▸ k.isLt
      rw [stepPkg, dite_eq_left ⟨hhk, (Fin.ext heq : k = ⟨h + 1, hhk⟩) ▸ hx⟩,
        dite_eq_right (by omega : k.val ≠ 0)]; simp only [heq, Nat.add_sub_cancel]

/-- Pointwise package invariants at basepoint `x` in round `i`. -/
structure strongShiftPointProps {m : ℕ} (req : Fin (m + 1) → ℕ)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (i : Fin (m + 1)) (x : addFreePart Bool (Fin (m + 1) → ℤ))
    (pkg_ix : Finset (GenIntRect (m + 1))) : Prop where
  /-- Every point of `(reg x).toSet` shares a direction-`i` coordinate line with some package. -/
  cover : ∀ z ∈ (reg x).toSet,
    ∃ P ∈ pkg_ix, ∃ a : ℤ, z + a • stdBasisVec (m + 1) i ∈ P.toSet
  /-- Every package stays inside `reg x` and has direction-`i` cardinality in `[req i, d i]`. -/
  subset : ∀ P ∈ pkg_ix, P.toSet ⊆ (reg x).toSet ∧ req i ≤ P.sideCard i ∧
    P.sideCard i ≤ strongShiftDSeq (m + 1) (Finset.univ.sup req) i
  /-- Distinct packages in `pkg_ix` are `d i`-separated. -/
  sep : ∀ P₁ ∈ pkg_ix, ∀ P₂ ∈ pkg_ix, P₁ ≠ P₂ →
    (strongShiftDSeq (m + 1) (Finset.univ.sup req) i : ℕ∞) ≤ setLInfDist P₁.toSet P₂.toSet
  /-- Packages in `pkg_ix` are `d i`-separated from all prior-round packages at `x`. -/
  prev_sep : ∀ P₁ ∈ (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion
      (fun t ↦ prev t x), ∀ P₂ ∈ pkg_ix,
    (strongShiftDSeq (m + 1) (Finset.univ.sup req) i : ℕ∞) ≤ setLInfDist P₂.toSet P₁.toSet
  /-- Side-cardinality widening bound and half-region-side bound. -/
  side : ∀ P ∈ pkg_ix, ∀ r, P.sideCard r ≤
      (strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) + 1) / strongShiftSubdiv (m + 1) +
        1 + 4 * ∑ s ∈ Finset.Ioc 0 i, strongShiftDSeq (m + 1) (Finset.univ.sup req) s ∧
      P.sideCard r ≤ (reg x).sideCard r / 2
  /-- Cumulative package count up to round `i` at `x` is bounded by `N i`. -/
  card : (pkg_ix ∪
    (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)).card ≤
      strongShiftNSeq (m + 1) i.val
  /-- Cross-basepoint `d i`-separation against prior-round packages at shifted basepoints. -/
  cross : ∀ y, (∀ r, (reg y).lower r = 0) → ∀ g, freeShift g x = y → g ≠ 0 →
    ∀ j < i, ∀ P ∈ pkg_ix, ∀ Q ∈ prev j y,
      (strongShiftDSeq (m + 1) (Finset.univ.sup req) i : ℕ∞) ≤
        setLInfDist P.toSet (shiftRect g Q).toSet

/-- Ancestor-lineage invariants at basepoint `x` in round `i`. -/
structure strongShiftLineageProps {m : ℕ} (req : Fin (m + 1) → ℕ)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (i : Fin (m + 1)) (x : addFreePart Bool (Fin (m + 1) → ℤ))
    (pkg_ix Rnew_x : Finset (GenIntRect (m + 1)))
    (ch_x : GenIntRect (m + 1) → GenIntRect (m + 1)) : Prop where
  /-- Every package in `pkg_ix` is either newly created in `Rnew_x` or a child `ch_x p`. -/
  mem : pkg_ix ⊆ Rnew_x ∪
    ((Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)).image ch_x
  /-- Distinct roots in `Rnew_x` are `d i`-separated along coordinate `i`. -/
  rnew_sep : ∀ P₁ ∈ Rnew_x, ∀ P₂ ∈ Rnew_x, P₁ ≠ P₂ →
    ∀ u ∈ P₁.toSet, ∀ v ∈ P₂.toSet,
      strongShiftDSeq (m + 1) (Finset.univ.sup req) i ≤ (u i - v i).natAbs
  /-- Every child `ch_x p` lies within `ℓ_∞`-distance `2 * d i` of its parent `p`. -/
  ch_near : ∀ p ∈ (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x),
    ∀ u ∈ (ch_x p).toSet, ∃ v ∈ p.toSet,
      intLInfDist u v ≤ 2 * strongShiftDSeq (m + 1) (Finset.univ.sup req) i
  /-- Newly created roots in `Rnew_x` avoid `(2 * d i)`-neighborhoods of shifted ancestors. -/
  anc_avoid : ∀ z, (∀ r, (reg z).lower r = 0) → ∀ g, freeShift g z = x → g ≠ 0 →
    ∀ p ∈ (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t z),
    ∀ Q ∈ Rnew_x, ∀ r ∈ (shiftRect g Q).toSet, ∀ w : Fin (m + 1) → ℤ,
      (∃ u ∈ p.toSet,
        intLInfDist w u ≤ 2 * strongShiftDSeq (m + 1) (Finset.univ.sup req) i) →
        strongShiftDSeq (m + 1) (Finset.univ.sup req) i ≤ intLInfDist r w

/-- Inductive invariant up to step $h$ in round $i$ (and previous rounds $< i$) for
`Arxiv250200598.exists_clopen_strong_packages_of_region`. -/
structure strongShiftInv {m H : ℕ} (req : Fin (m + 1) → ℕ)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ)))
    (pkg : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)))
    (i : Fin (m + 1)) (h : ℕ)
    (pkg_i : addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))) : Prop where
  /-- Pointwise, same-round cross-basepoint, and lineage invariants for all rounds `j < i`. -/
  prev_rounds : ∀ j < i, ∀ x, (∀ r, (reg x).lower r = 0) →
    strongShiftPointProps req reg pkg j x (pkg j x) ∧
    (∀ y, (∀ r, (reg y).lower r = 0) → ∀ g, freeShift g x = y → g ≠ 0 →
      ∀ P ∈ pkg j x, ∀ Q ∈ pkg j y,
        (strongShiftDSeq (m + 1) (Finset.univ.sup req) j : ℕ∞) ≤
          setLInfDist P.toSet (shiftRect g Q).toSet) ∧
    ∃ Rnew_x ch_x, strongShiftLineageProps req reg pkg j x (pkg j x) Rnew_x ch_x
  /-- Pointwise, processed-step cross-basepoint, and lineage invariants in round `i`. -/
  cur_round : ∀ h' : Fin H, h'.val < h → ∀ x ∈ Xp h',
    strongShiftPointProps req reg pkg i x (pkg_i x) ∧
    (∀ h₂ : Fin H, h₂.val < h → ∀ y ∈ Xp h₂, ∀ g, freeShift g x = y → g ≠ 0 →
      ∀ P ∈ pkg_i x, ∀ Q ∈ pkg_i y,
        (strongShiftDSeq (m + 1) (Finset.univ.sup req) i : ℕ∞) ≤
          setLInfDist P.toSet (shiftRect g Q).toSet) ∧
    ∃ Rnew_x ch_x, strongShiftLineageProps req reg pkg i x (pkg_i x) Rnew_x ch_x

end InductiveStepDefinitions

end Papers.arxiv_2502_00598
