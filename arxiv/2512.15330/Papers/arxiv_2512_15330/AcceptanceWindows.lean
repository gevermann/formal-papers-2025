module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Bagourd, Julian Jang-Jaccard, Vincent
   Lenders, Alain Mermoud, Torsten Hoefler, Cornelius Hempel, "Practical Challenges in Executing
   Shor's Algorithm on Existing Quantum Platforms", arXiv:2512.15330,
   https://arxiv.org/abs/2512.15330. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Real

/-!
# Continued-Fraction Acceptance Windows and Uniform Baselines

Formalizes the phase-register precision threshold, continued-fraction uniqueness condition,
acceptance windows $\mathcal{A}_N$, continuous uniform baseline $b = 1/r$, and discrete inclusive
histogram baselines from `arXiv:2512.15330` (§4.1 eq. `eq:t_choice`, §4.3, Appendix A.2
eqs. `eq:cf_cond`–`eq:AN`, and Appendix A.3 eqs. `eq:acc_bins`–`eq:excess`).

## Main definitions

* `Papers.arxiv_2512_15330.cfHalfWidth`: strict continued-fraction half-width
  `w_0 = L / (2 * r ^ 2)` (eq. `eq:w0`).
* `Papers.arxiv_2512_15330.cfWindow`, `Papers.arxiv_2512_15330.cfAcceptanceSet`: the per-peak
  window and union acceptance set `𝒜_N ⊆ ZMod L` (eq. `eq:AN`).
* `Papers.arxiv_2512_15330.cfContRegion`: continuous union of real acceptance intervals
  `(sL/r - w_0, sL/r + w_0)` for `s = 0, ..., r - 1` (Appendix A.3).
* `Papers.arxiv_2512_15330.uniformBaselineCont`: continuous uniform baseline `b = 1 / r`
  (eq. `eq:baseline`).
* `Papers.arxiv_2512_15330.discreteHalfWidth`,
  `Papers.arxiv_2512_15330.cyclicInclusiveWindow`,
  `Papers.arxiv_2512_15330.discreteAcceptanceSet`,
  `Papers.arxiv_2512_15330.discreteUniformBaseline`: discrete inclusive window baseline
  `r * (2 * ⌊L / (2 r^2)⌋ + 1) / L` used in the §4.3 experimental evaluations.

## Main results

* `Papers.arxiv_2512_15330.abs_div_sub_lt_iff_abs_sub_lt_cfHalfWidth`: equivalence
  `|y/L - s/r| < 1/(2r^2) ↔ |y - sL/r| < L/(2r^2)` (eq. `eq:y_window`).
* `Papers.arxiv_2512_15330.cf_recovers_rat_of_abs_sub_lt` and
  `Papers.arxiv_2512_15330.cf_recovers_order_of_coprime`: Legendre continued-fraction recovery
  guarantee (eq. `eq:cf_cond`).
* `Papers.arxiv_2512_15330.sq_le_two_pow_of_two_mul_ceil_logb_le` and
  `Papers.arxiv_2512_15330.nearestInt_mem_cfWindow_of_sq_lt`: under `t ≥ 2 ⌈log₂ N⌉`
  (eq. `eq:t_choice`), `L = 2 ^ t ≥ N ^ 2 > r ^ 2` and every nearest grid bin `round(sL/r)` lies
  strictly inside `cfWindow L r s` and `cfAcceptanceSet L r`.
* `Papers.arxiv_2512_15330.cfWindow_pairwiseDisjoint`: pairwise disjointness of the `r` strict
  acceptance windows for `r ≥ 2`.
* `Papers.arxiv_2512_15330.volume_cfContRegion_div_eq_inv`: exact Lebesgue uniform probability
  `volume.real (cfContRegion L r) / L = 1 / r` (eqs. `eq:acc_bins`–`eq:baseline`).
* `Papers.arxiv_2512_15330.card_discreteAcceptanceSet` and
  `Papers.arxiv_2512_15330.experimental_baselines`: exact bin counts and discrete uniform
  baselines for all four experiments in §4.3 (`N = 15, 21, 35 (a=4), 35 (a=8)`).
-/

public section

namespace Papers.arxiv_2512_15330

open Finset MeasureTheory
open scoped Real

/-! ### Strict Continued-Fraction Acceptance Windows (Appendix A.2) -/

/-- Strict continued-fraction acceptance half-width `w_0 = L / (2 * r ^ 2)` in integer `y`-bins
(Appendix A.2, eq. `eq:w0`, `main.tex:516`). -/
noncomputable def cfHalfWidth (L r : ℕ) : ℝ :=
  (L : ℝ) / (2 * (r : ℝ) ^ 2)

theorem cfHalfWidth_pos {L r : ℕ} (hL : 0 < L) (hr : 0 < r) : 0 < cfHalfWidth L r := by
  unfold cfHalfWidth
  positivity

/-- Equivalence between phase-space continued-fraction proximity `|y/L - s/r| < 1/(2r^2)` and
bin-space window membership `|y - sL/r| < L/(2r^2)` (Appendix A.2, eq. `eq:y_window`,
`main.tex:510-512`). -/
theorem abs_div_sub_lt_iff_abs_sub_lt_cfHalfWidth {L r : ℕ} (hL : 0 < L) (y s : ℝ) :
    |y / (L : ℝ) - s / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2) ↔
      |y - s * (L : ℝ) / (r : ℝ)| < cfHalfWidth L r := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  have hmul : (L : ℝ) * (y / (L : ℝ) - s / (r : ℝ)) = y - s * (L : ℝ) / (r : ℝ) := by
    field_simp [hLne]
  have heq : |y - s * (L : ℝ) / (r : ℝ)| = (L : ℝ) * |y / (L : ℝ) - s / (r : ℝ)| := by
    rw [← hmul, abs_mul, abs_of_pos hLpos]
  rw [heq, cfHalfWidth]
  constructor
  · intro h
    calc
      (L : ℝ) * |y / (L : ℝ) - s / (r : ℝ)| < (L : ℝ) * (1 / (2 * (r : ℝ) ^ 2)) :=
        mul_lt_mul_of_pos_left h hLpos
      _ = (L : ℝ) / (2 * (r : ℝ) ^ 2) := by ring
  · intro h
    have h' : (L : ℝ) * |y / (L : ℝ) - s / (r : ℝ)| < (L : ℝ) * (1 / (2 * (r : ℝ) ^ 2)) := by
      rwa [mul_one_div]
    exact lt_of_mul_lt_mul_left h' hLpos.le

/-- The `s`-th strict continued-fraction acceptance window in `ZMod L`
(Appendix A.2, eq. `eq:AN`, `main.tex:520`). -/
noncomputable def cfWindow (L r : ℕ) [NeZero L] (s : ℕ) : Finset (ZMod L) := by
  classical
  exact Finset.univ.filter fun y : ZMod L =>
    |(y.val : ℝ) - (s : ℝ) * (L : ℝ) / (r : ℝ)| < cfHalfWidth L r

theorem mem_cfWindow_iff {L r : ℕ} [NeZero L] {s : ℕ} {y : ZMod L} :
    y ∈ cfWindow L r s ↔ |(y.val : ℝ) - (s : ℝ) * (L : ℝ) / (r : ℝ)| < cfHalfWidth L r := by
  classical
  simp [cfWindow]

/-- The strict continued-fraction acceptance set `𝒜_N = ⋃_{s=0}^{r-1} cfWindow L r s`
(Appendix A.2, eq. `eq:AN`, `main.tex:520`). -/
noncomputable def cfAcceptanceSet (L r : ℕ) [NeZero L] : Finset (ZMod L) :=
  (Finset.range r).biUnion (cfWindow L r)

theorem mem_cfAcceptanceSet_iff {L r : ℕ} [NeZero L] {y : ZMod L} :
    y ∈ cfAcceptanceSet L r ↔ ∃ s < r, y ∈ cfWindow L r s := by
  simp [cfAcceptanceSet, Finset.mem_biUnion, Finset.mem_range]

/-- **Continued-fraction uniqueness guarantee** (Appendix A.2, eq. `eq:cf_cond`, `main.tex:506`):
if `|x - s/r| < 1/(2r^2)` with `r > 0`, then the rational `s/r` appears as a convergent of `x`. -/
theorem cf_recovers_rat_of_abs_sub_lt {x : ℝ} {s : ℤ} {r : ℕ} (hr : 0 < r)
    (h : |x - (s : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2)) :
    ∃ n : ℕ, ((s : ℚ) / (r : ℚ)) = x.convergent n := by
  set q : ℚ := (s : ℚ) / (r : ℚ)
  have hq_real : (q : ℝ) = (s : ℝ) / (r : ℝ) := by simp [q]
  have hden_le : q.den ≤ r := by
    have hq_eq : q = Rat.divInt s (r : ℤ) := by
      simp [q, Rat.divInt_eq_div]
    rw [hq_eq]
    have hdvd : (Rat.divInt s (r : ℤ)).den ∣ r := by
      exact_mod_cast Rat.den_dvd s (r : ℤ)
    exact Nat.le_of_dvd hr hdvd
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hden_leR : (q.den : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hden_le
  have hbound : 1 / (2 * (r : ℝ) ^ 2) ≤ 1 / (2 * (q.den : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  exact Real.exists_rat_eq_convergent (by rw [hq_real]; exact lt_of_lt_of_le h hbound)

/-- When `gcd(s, r) = 1` and `|x - s/r| < 1/(2r^2)`, continued fractions recover the exact order
`r` as the denominator of a convergent `x.convergent n` (Appendix A.2, `main.tex:506-508`). -/
theorem cf_recovers_order_of_coprime {x : ℝ} {s r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime s r)
    (h : |x - (s : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2)) :
    ∃ n : ℕ, x.convergent n = (s : ℚ) / (r : ℚ) ∧ (x.convergent n).den = r := by
  let q : ℚ := ⟨(s : ℤ), r, hr.ne', by simpa using hcop⟩
  have hq_eq : q = (s : ℚ) / (r : ℚ) := by
    rw [← Rat.num_div_den q]
    rfl
  have hq_real : (q : ℝ) = (s : ℝ) / (r : ℝ) := by
    rw [hq_eq]; push_cast; rfl
  have hq_lt : |x - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [hq_real]; exact h
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent hq_lt
  refine ⟨n, ?_, ?_⟩
  · rw [← hn, hq_eq]
  · rw [← hn]

/-- Bin-space corollary: any `y ∈ cfWindow L r s` with `gcd(s, r) = 1` recovers `r` via continued
fractions on `y / L` (Appendix A.2, eqs. `eq:cf_cond`–`eq:y_window`). -/
theorem cf_recovers_order_of_mem_cfWindow {L r s : ℕ} [NeZero L] (hr : 0 < r)
    (hcop : Nat.Coprime s r) {y : ZMod L} (hy : y ∈ cfWindow L r s) :
    ∃ n : ℕ, ((y.val : ℝ) / (L : ℝ)).convergent n = (s : ℚ) / (r : ℚ) ∧
      (((y.val : ℝ) / (L : ℝ)).convergent n).den = r := by
  have hL : 0 < L := NeZero.pos L
  have hlt := (abs_div_sub_lt_iff_abs_sub_lt_cfHalfWidth hL (y.val : ℝ) (s : ℝ)).mpr
    (mem_cfWindow_iff.mp hy)
  exact cf_recovers_order_of_coprime hr hcop hlt

/-! ### Precision Threshold `t ≥ 2 ⌈log₂ N⌉` (§4.1 eq. `eq:t_choice`) -/

/-- Phase-register size guarantee (§4.1 eq. `eq:t_choice`, `main.tex:231`):
if `N ≥ 2` and `t ≥ 2 * ⌈log₂ N⌉₊`, then `N ^ 2 ≤ 2 ^ t`. -/
theorem sq_le_two_pow_of_two_mul_ceil_logb_le {N t : ℕ} (hN : 2 ≤ N)
    (ht : 2 * ⌈Real.logb 2 (N : ℝ)⌉₊ ≤ t) :
    N ^ 2 ≤ 2 ^ t := by
  set m := ⌈Real.logb 2 (N : ℝ)⌉₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_le : Real.logb 2 (N : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ m := by
    calc
      (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
      _ = (2 : ℝ) ^ m := Real.rpow_natCast 2 m
  have hN_le_nat : N ≤ 2 ^ m := by exact_mod_cast hN_le
  calc
    N ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left hN_le_nat 2
    _ = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht

/-- When `1 ≤ r` and `r ^ 2 < L` (which holds whenever `N ≥ 2`, `r < N`, and `N ^ 2 ≤ L`),
for every `s < r` the nearest integer `y₀ = round(sL/r)` lies in `{0, ..., L - 1}` and strictly
inside the `s`-th continued-fraction acceptance window `cfWindow L r s`
(§4.1 eq. `eq:t_choice` & Appendix A.2 eq. `eq:AN`). -/
theorem nearestInt_mem_cfWindow_of_sq_lt {L r s : ℕ} [NeZero L] (hr : 1 ≤ r) (hL : r ^ 2 < L)
    (hs : s < r) :
    let y₀ : ℕ := (round ((s : ℝ) * (L : ℝ) / (r : ℝ))).toNat
    y₀ < L ∧ ((y₀ : ZMod L) ∈ cfWindow L r s) ∧ ((y₀ : ZMod L) ∈ cfAcceptanceSet L r) := by
  intro y₀
  set c : ℝ := (s : ℝ) * (L : ℝ) / (r : ℝ)
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hc_nonneg : 0 ≤ c := by positivity
  have hround_nonneg : 0 ≤ round c := by
    have h1 := (abs_le.mp (abs_sub_round c)).2
    have hgt : ((-1 : ℤ) : ℝ) < (round c : ℝ) := by push_cast; linarith
    have hgtZ : (-1 : ℤ) < round c := Int.cast_lt.mp hgt
    omega
  have hy₀_cast : (y₀ : ℝ) = (round c : ℝ) := by
    have h1 : ((round c).toNat : ℤ) = round c := Int.toNat_of_nonneg hround_nonneg
    exact_mod_cast h1
  have hdist : |(y₀ : ℝ) - c| ≤ 1 / 2 := by
    rw [hy₀_cast, abs_sub_comm]
    exact abs_sub_round c
  -- Since `s ≤ r - 1`, `c ≤ L - L / r < L - 1` (for `r ≥ 2`, or `c = 0` for `r = 1`).
  have hy₀_lt : y₀ < L := by
    by_cases hs0 : s = 0
    · have hy0 : y₀ = 0 := by
        simp [y₀, show (s : ℝ) * (L : ℝ) / (r : ℝ) = 0 by simp [hs0]]
      rw [hy0]; exact NeZero.pos L
    · have hr2 : 2 ≤ r := by omega
      have hsle : (s : ℝ) ≤ (r : ℝ) - 1 := by
        have : s + 1 ≤ r := hs
        exact_mod_cast (show (s : ℤ) ≤ (r : ℤ) - 1 by omega)
      have hLr_gt : (1 : ℝ) < (L : ℝ) / (r : ℝ) := by
        rw [one_lt_div hrpos]
        have hrL : r < L := by
          calc r ≤ r * r := Nat.le_mul_self r
            _ = r ^ 2 := (sq r).symm
            _ < L := hL
        exact_mod_cast hrL
      have hc_lt : c < (L : ℝ) - 1 := by
        calc
          c = (s : ℝ) * ((L : ℝ) / (r : ℝ)) := by simp [c, mul_div_assoc]
          _ ≤ ((r : ℝ) - 1) * ((L : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hsle (by positivity)
          _ = (L : ℝ) - (L : ℝ) / (r : ℝ) := by field_simp [hrpos.ne']
          _ < (L : ℝ) - 1 := by linarith
      have hy₀_ltR : (y₀ : ℝ) < (L : ℝ) := by
        have := (abs_le.mp hdist).2
        linarith
      exact_mod_cast hy₀_ltR
  have hhalf_lt : (1 : ℝ) / 2 < cfHalfWidth L r := by
    unfold cfHalfWidth
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hL_real : ((r : ℝ) ^ 2) < (L : ℝ) := by exact_mod_cast hL
    linarith
  have hmem_win : (y₀ : ZMod L) ∈ cfWindow L r s := by
    rw [mem_cfWindow_iff, ZMod.val_natCast_of_lt hy₀_lt]
    exact lt_of_le_of_lt hdist hhalf_lt
  exact ⟨hy₀_lt, hmem_win, mem_cfAcceptanceSet_iff.mpr ⟨s, hs, hmem_win⟩⟩

/-- For `r ≥ 2`, the `r` strict acceptance windows `cfWindow L r s` (`s < r`) are pairwise
disjoint (Appendix A.2–A.3, `main.tex:520, 529`). -/
theorem cfWindow_pairwiseDisjoint {L r : ℕ} [NeZero L] (hr : 2 ≤ r) :
    (Finset.range r : Set ℕ).PairwiseDisjoint (cfWindow L r) := by
  intro s₁ hs₁ s₂ hs₂ hne
  change Disjoint (cfWindow L r s₁) (cfWindow L r s₂)
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_cfWindow_iff] at hy₁ hy₂
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hsep :
      (L : ℝ) / (r : ℝ) ≤ |(s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)| := by
    have hdiff_ge : (1 : ℝ) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| := by
      have hneZ : (s₁ : ℤ) - (s₂ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have h1Z : (1 : ℤ) ≤ |(s₁ : ℤ) - (s₂ : ℤ)| := Int.one_le_abs hneZ
      exact_mod_cast h1Z
    have hLr_nonneg : 0 ≤ (L : ℝ) / (r : ℝ) := by positivity
    have hfactor :
        |(s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)| =
          |(s₁ : ℝ) - (s₂ : ℝ)| * ((L : ℝ) / (r : ℝ)) := by
      rw [show (s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ) =
          ((s₁ : ℝ) - (s₂ : ℝ)) * ((L : ℝ) / (r : ℝ)) by ring,
        abs_mul, abs_of_nonneg hLr_nonneg]
    rw [hfactor]
    nlinarith
  have htri : |(s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)| <
      2 * cfHalfWidth L r := by
    calc
      |(s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)|
          = |((y.val : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)) -
              ((y.val : ℝ) - (s₁ : ℝ) * (L : ℝ) / (r : ℝ))| := by ring_nf
      _ ≤ |(y.val : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)| +
            |(y.val : ℝ) - (s₁ : ℝ) * (L : ℝ) / (r : ℝ)| := abs_sub _ _
      _ < cfHalfWidth L r + cfHalfWidth L r := add_lt_add hy₂ hy₁
      _ = 2 * cfHalfWidth L r := by ring
  have h2w : 2 * cfHalfWidth L r = (L : ℝ) / ((r : ℝ) ^ 2) := by
    unfold cfHalfWidth
    ring
  have hle : (L : ℝ) / ((r : ℝ) ^ 2) ≤ (L : ℝ) / (r : ℝ) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg L) hrpos
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    nlinarith
  linarith

/-! ### Continuous Uniform Baseline `b = 1 / r` (Appendix A.3, eqs. `eq:acc_bins`–`eq:baseline`) -/

/-- Total continuous acceptance-window length `r * (2 * w_0)` (Appendix A.3, eq. `eq:acc_bins`,
`main.tex:529`). -/
noncomputable def totalWindowLength (L r : ℕ) : ℝ :=
  (r : ℝ) * (2 * cfHalfWidth L r)

/-- Continuous uniform baseline `b = 1 / r` (Appendix A.3, eq. `eq:baseline`, `main.tex:530`). -/
noncomputable def uniformBaselineCont (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹

/-- Semantic evaluation of `uniformBaselineCont r = (r : ℝ)⁻¹`. -/
theorem uniformBaselineCont_eq_inv (r : ℕ) : uniformBaselineCont r = (r : ℝ)⁻¹ := by
  rfl

/-- `r * (2 * w_0) = L / r` (Appendix A.3, eq. `eq:acc_bins`, `main.tex:529`). -/
theorem totalWindowLength_eq_div {L r : ℕ} (hr : 0 < r) :
    totalWindowLength L r = (L : ℝ) / (r : ℝ) := by
  unfold totalWindowLength cfHalfWidth
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp [hrne]

/-- Continuous uniform baseline identity `(r * 2 w_0) / L = 1 / r`
(Appendix A.3, eq. `eq:baseline`, `main.tex:530`). -/
theorem totalWindowLength_div_eq_uniformBaselineCont {L r : ℕ} (hL : 0 < L) (hr : 0 < r) :
    totalWindowLength L r / (L : ℝ) = uniformBaselineCont r := by
  rw [totalWindowLength_eq_div hr, uniformBaselineCont]
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp [hLne]

/-- Continuous real acceptance region `⋃_{s=0}^{r-1} (sL/r - w_0, sL/r + w_0) ⊆ ℝ`
(Appendix A.3, `main.tex:520, 527-531`). -/
noncomputable def cfContRegion (L r : ℕ) : Set ℝ :=
  ⋃ s ∈ Finset.range r,
    Set.Ioo ((s : ℝ) * (L : ℝ) / (r : ℝ) - cfHalfWidth L r)
      ((s : ℝ) * (L : ℝ) / (r : ℝ) + cfHalfWidth L r)

/-- Exact Lebesgue measure of the continuous acceptance region equals `L / r`
(Appendix A.3, eq. `eq:acc_bins`, `main.tex:529`). -/
theorem volume_cfContRegion {L r : ℕ} (hL : 0 < L) (hr : 0 < r) :
    volume (cfContRegion L r) = ENNReal.ofReal ((L : ℝ) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hwpos : 0 < cfHalfWidth L r := cfHalfWidth_pos hL hr
  have hdisj :
      (Finset.range r : Set ℕ).PairwiseDisjoint fun s =>
        Set.Ioo ((s : ℝ) * (L : ℝ) / (r : ℝ) - cfHalfWidth L r)
          ((s : ℝ) * (L : ℝ) / (r : ℝ) + cfHalfWidth L r) := by
    intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : |x - (s₁ : ℝ) * (L : ℝ) / (r : ℝ)| < cfHalfWidth L r :=
      abs_sub_lt_iff.mpr ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
    have h2 : |x - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)| < cfHalfWidth L r :=
      abs_sub_lt_iff.mpr ⟨by linarith [hx₂.2], by linarith [hx₂.1]⟩
    have hdiff_ge : (1 : ℝ) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| := by
      have hneZ : (s₁ : ℤ) - (s₂ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have h1Z : (1 : ℤ) ≤ |(s₁ : ℤ) - (s₂ : ℤ)| := Int.one_le_abs hneZ
      exact_mod_cast h1Z
    have hLr_nonneg : 0 ≤ (L : ℝ) / (r : ℝ) := by positivity
    have hsep :
      (L : ℝ) / (r : ℝ) ≤ |(s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)| := by
      rw [show (s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ) =
          ((s₁ : ℝ) - (s₂ : ℝ)) * ((L : ℝ) / (r : ℝ)) by ring,
        abs_mul, abs_of_nonneg hLr_nonneg]
      nlinarith
    have htri : |(s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)| <
        2 * cfHalfWidth L r := by
      calc
        |(s₁ : ℝ) * (L : ℝ) / (r : ℝ) - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)|
            = |(x - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)) - (x - (s₁ : ℝ) * (L : ℝ) / (r : ℝ))| := by
              ring_nf
        _ ≤ |x - (s₂ : ℝ) * (L : ℝ) / (r : ℝ)| + |x - (s₁ : ℝ) * (L : ℝ) / (r : ℝ)| :=
              abs_sub _ _
        _ < cfHalfWidth L r + cfHalfWidth L r := add_lt_add h2 h1
        _ = 2 * cfHalfWidth L r := by ring
    have h2w : 2 * cfHalfWidth L r ≤ (L : ℝ) / (r : ℝ) := by
      unfold cfHalfWidth
      rw [show 2 * ((L : ℝ) / (2 * (r : ℝ) ^ 2)) = (L : ℝ) / ((r : ℝ) ^ 2) by ring]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg L) hrpos
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    linarith
  rw [cfContRegion, measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)]
  have hterm : ∀ s ∈ Finset.range r,
      volume (Set.Ioo ((s : ℝ) * (L : ℝ) / (r : ℝ) - cfHalfWidth L r)
        ((s : ℝ) * (L : ℝ) / (r : ℝ) + cfHalfWidth L r)) =
        ENNReal.ofReal (2 * cfHalfWidth L r) := fun s _ => by
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
  congr 1
  exact totalWindowLength_eq_div hr

/-- Exact continuous uniform probability of `cfContRegion L r` over `[0, L)` equals `1 / r`
(Appendix A.3, eq. `eq:baseline`, `main.tex:530`). -/
theorem volume_cfContRegion_div_eq_inv {L r : ℕ} (hL : 0 < L) (hr : 0 < r) :
    volume.real (cfContRegion L r) / (L : ℝ) = uniformBaselineCont r := by
  rw [Measure.real, volume_cfContRegion hL hr, ENNReal.toReal_ofReal (by positivity),
    uniformBaselineCont]
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp [hLne]

/-! ### Discrete Inclusive Windows and Experimental Baselines (§4.3) -/

/-- Integer half-width `⌊L / (2 r^2)⌋` used for inclusive discrete histogram windows in §4.3
(`main.tex:310, 322, 332, 344, 354`). -/
def discreteHalfWidth (L r : ℕ) : ℕ :=
  L / (2 * r ^ 2)

/-- Inclusive cyclic window of radius `w` around `center` in `ZMod L`:
`{center + d | -w ≤ d ≤ w}`, containing `2 * w + 1` bins whenever `2 * w + 1 ≤ L`
(Section 4.3, `main.tex:310, 322`). -/
def cyclicInclusiveWindow (L : ℕ) (center : ZMod L) (w : ℕ) : Finset (ZMod L) :=
  (Finset.Icc (-(w : ℤ)) (w : ℤ)).image fun d : ℤ => center + (d : ZMod L)

/-- Each inclusive cyclic window has exactly `2 * w + 1` bins whenever `2 * w + 1 ≤ L`. -/
theorem card_cyclicInclusiveWindow {L : ℕ} (center : ZMod L) {w : ℕ}
    (hw : 2 * w + 1 ≤ L) :
    #(cyclicInclusiveWindow L center w) = 2 * w + 1 := by
  unfold cyclicInclusiveWindow
  rw [Finset.card_image_of_injOn]
  · rw [Int.card_Icc]
    omega
  · intro d₁ hd₁ d₂ hd₂ hEq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
    have hsub : ((d₁ - d₂ : ℤ) : ZMod L) = 0 := by
      push_cast
      have h' : (d₁ : ZMod L) = (d₂ : ZMod L) := add_left_cancel hEq
      exact sub_eq_zero.mpr h'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    obtain ⟨k, hk⟩ := hsub
    have hbound : |d₁ - d₂| ≤ (2 * w : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hLt : (2 * w : ℤ) < (L : ℤ) := by omega
    have hk0 : k = 0 := by
      by_contra hkne
      have habs : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      have hprod : (L : ℤ) ≤ |d₁ - d₂| := by
        rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg L)]
        nlinarith
      omega
    rw [hk0, mul_zero] at hk
    omega

/-- Union of `r` discrete inclusive cyclic windows centered at `centers : Fin r → ZMod L`
(Section 4.3, `main.tex:310`). -/
def discreteAcceptanceSet (L r : ℕ) (centers : Fin r → ZMod L) : Finset (ZMod L) :=
  Finset.univ.biUnion fun s : Fin r => cyclicInclusiveWindow L (centers s) (discreteHalfWidth L r)

/-- Discrete uniform baseline `b = r * (2 * ⌊L / (2 r^2)⌋ + 1) / L` for `r` disjoint inclusive
windows in `ZMod L` (Section 4.3, `main.tex:310, 322, 332, 344, 354`). -/
noncomputable def discreteUniformBaseline (L r : ℕ) : ℝ :=
  ((r * (2 * discreteHalfWidth L r + 1) : ℕ) : ℝ) / (L : ℝ)

/-- Exact cardinality of `r` pairwise-disjoint discrete inclusive windows is
`r * (2 * discreteHalfWidth L r + 1)`. -/
theorem card_discreteAcceptanceSet {L r : ℕ} {centers : Fin r → ZMod L}
    (hw : 2 * discreteHalfWidth L r + 1 ≤ L)
    (hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint
      fun s => cyclicInclusiveWindow L (centers s) (discreteHalfWidth L r)) :
    #(discreteAcceptanceSet L r centers) = r * (2 * discreteHalfWidth L r + 1) := by
  unfold discreteAcceptanceSet
  rw [Finset.card_biUnion (fun s₁ _ s₂ _ hne => hdisj (Set.mem_univ s₁) (Set.mem_univ s₂) hne)]
  simp only [card_cyclicInclusiveWindow _ hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Uniform probability of `r` pairwise-disjoint discrete inclusive windows over `ZMod L` equals
`discreteUniformBaseline L r`. -/
theorem discreteAcceptanceSet_uniform_prob {L r : ℕ} [NeZero L] {centers : Fin r → ZMod L}
    (hw : 2 * discreteHalfWidth L r + 1 ≤ L)
    (hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint
      fun s => cyclicInclusiveWindow L (centers s) (discreteHalfWidth L r)) :
    (#(discreteAcceptanceSet L r centers) : ℝ) / (Fintype.card (ZMod L) : ℝ) =
      discreteUniformBaseline L r := by
  rw [card_discreteAcceptanceSet hw hdisj, ZMod.card, discreteUniformBaseline]

/-- Exact verification of the four experimental window widths, accepted bin counts, and uniform
baselines reported in Section 4.3 (`main.tex:322, 332, 344, 354`):
* `N = 15 (t = 9, L = 512, r = 4)`: `2w₀ + 1 = 33`, `4 × 33 = 132`, `b = 132 / 512`.
* `N = 21 (t = 11, L = 2048, r = 6)`: `2w₀ + 1 = 57`, `6 × 57 = 342`, `b = 342 / 2048`.
* `N = 35, a = 4 (t = 10, L = 1024, r = 6)`: `2w₀ + 1 = 29`, `6 × 29 = 174`, `b = 174 / 1024`.
* `N = 35, a = 8 (t = 10, L = 1024, r = 4)`: `2w₀ + 1 = 65`, `4 × 65 = 260`, `b = 260 / 1024`. -/
theorem experimental_baselines :
    (2 * discreteHalfWidth 512 4 + 1 = 33 ∧ discreteUniformBaseline 512 4 = 132 / 512) ∧
    (2 * discreteHalfWidth 2048 6 + 1 = 57 ∧ discreteUniformBaseline 2048 6 = 342 / 2048) ∧
    (2 * discreteHalfWidth 1024 6 + 1 = 29 ∧ discreteUniformBaseline 1024 6 = 174 / 1024) ∧
    (2 * discreteHalfWidth 1024 4 + 1 = 65 ∧ discreteUniformBaseline 1024 4 = 260 / 1024) := by
  unfold discreteUniformBaseline discreteHalfWidth
  norm_num

/-- Formalization note comparing the continuous baseline `b = 1 / r` (Appendix A.3
eq. `eq:baseline`) against the discrete inclusive window baseline
`r * (2 * ⌊L / (2 r^2)⌋ + 1) / L` (§4.3) on the `N = 15` instance (`L = 512, r = 4`): inclusive
endpoints add one bin per peak, giving `132 / 512 = 33 / 128 > 1 / 4 = uniformBaselineCont 4`. -/
theorem discrete_vs_continuous_baseline_N15 :
    uniformBaselineCont 4 < discreteUniformBaseline 512 4 ∧
      discreteUniformBaseline 512 4 - uniformBaselineCont 4 = 1 / 128 := by
  unfold uniformBaselineCont discreteUniformBaseline discreteHalfWidth
  norm_num

end Papers.arxiv_2512_15330
