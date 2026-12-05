module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "A note on Ordered
   Ruzsa-Szemer\'edi graphs", arXiv:2502.02455 (v1), https://arxiv.org/abs/2502.02455. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2502_02455.TensorPowerBound

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 1.3 (`\label{main}`): Asymptotic Equivalence of `ORS` and `RS` Densities

Formalization of the vertex-deletion interpolation (`ors.tex` line 145) and Theorem 1.3
(`\label{main}`, `ors.tex` lines 115–117 and 143–146) together with the Abstract formulation
(`ors.tex` line 87) from Kevin Pratt, *"A note on Ordered Ruzsa-Szemerédi graphs"*
(`arXiv:2502.02455v1`), proved unconditionally under standard Lean axioms.

## Main declarations

- **Non-asymptotic vertex-deletion reduction and ceiling $k$-th root**:
  - `rs_ge_ors_pow_div_of_le_pow_sub`, `pow_sub_pred_pow_le`, `succ_pow_le_two_mul_pow`,
    `kthRootCeil`, `le_kthRootCeil_pow`, `kthRootCeil_pos`, `pred_kthRootCeil_pow_lt`,
    `kthRootCeil_pow_sub_le`, `le_kthRootCeil_of_pow_le`.
- **Automatic domain extraction**:
  - `pos_and_le_half_of_isBigO_ors`: any asymptotic bound
    `(fun n ↦ (n : ℝ) ^ c) =O[atTop] (fun n ↦ (ors n ⌊ε * n⌋₊ : ℝ))` forces `0 < ε ∧ ε ≤ 1 / 2`.
- **Theorem 1.3 (`\label{main}`, `ors.tex` 115–117 & 143–146) and Abstract (`ors.tex` 87)**:
  - `rs_asymptotic_lower_bound_ceil`: exact `k = ⌈1 / δ⌉₊` matching-size form
    `⌊(1 / 4) * ε ^ ⌈1 / δ⌉₊ * n⌋₊`.
  - `rs_asymptotic_lower_bound_explicit`: explicit `⌊(ε / 4) * ε ^ (1 / δ) * n⌋₊` form.
  - `rs_asymptotic_lower_bound_inv_nat`: when `δ = 1 / k` (`0 < k`), matching size is
    `⌊(1 / 4) * ε ^ (1 / δ) * n⌋₊` with absolute constant `1 / 4` independent of `ε, δ`.
  - `rs_asymptotic_lower_bound_theta`: existential `=Θ[atTop]` form matching `ors.tex` line 116.
  - `exists_rs_asymptotic_lower_bound`: Abstract statement (`ors.tex` line 87).
- **Intended-domain joint non-vacuity witness**:
  - `ors_quarter_isBigO_pow_zero`, `exists_intended_domain_main_theorem_witness`.

## Source correspondence

- Abstract (`ors.tex` line 87): `exists_rs_asymptotic_lower_bound`.
- Section 1 & Section 2, Theorem 1.3 (`\label{main}`, `ors.tex` lines 115–117 and 143–146):
  `rs_ge_ors_pow_div_of_le_pow_sub`, `kthRootCeil`, `kthRootCeil_pow_sub_le`,
  `rs_asymptotic_lower_bound_ceil`, `rs_asymptotic_lower_bound_explicit`,
  `rs_asymptotic_lower_bound_inv_nat`, `rs_asymptotic_lower_bound_theta`.
-/

public section

namespace Papers.arxiv_2502_02455

open Asymptotics Filter

/-! ### 1. Non-Asymptotic Vertex-Deletion Reduction and Integer $k$-th Root Ceiling -/

section VertexDeletionAndKthRoot

/-- Non-asymptotic tensor-power plus vertex-deletion reduction: if `N ≤ m ^ k`, `0 < r`,
`2 * r ≤ m`, `0 < k`, and `0 < r' ≤ r ^ k - (m ^ k - N)`, then
`((ors m r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs N r' : ℝ)`. -/
theorem rs_ge_ors_pow_div_of_le_pow_sub {N m r r' k : ℕ}
    (hNm : N ≤ m ^ k) (hr : 0 < r) (hm : 2 * r ≤ m) (hk : 0 < k)
    (hr' : 0 < r') (hsub : r' ≤ r ^ k - (m ^ k - N)) :
    ((ors m r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs N r' : ℝ) := by
  have h1 := rs_pow_ge_ors_pow_div hr hm hk
  have h2 : (rs (m ^ k) (r ^ k) : ℝ) ≤ (rs N r' : ℝ) := by
    exact_mod_cast rs_le_rs_of_le_sub hNm hr' hsub
  exact h1.trans h2

/-- Elementary finite-difference bound on natural powers: for all `m, k : ℕ`,
`m ^ k - (m - 1) ^ k ≤ k * m ^ (k - 1)`. -/
theorem pow_sub_pred_pow_le (m k : ℕ) :
    m ^ k - (m - 1) ^ k ≤ k * m ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · induction k with
    | zero => simp
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
        omega
      · have hle : (m - 1) ^ j ≤ m ^ j := Nat.pow_le_pow_left (Nat.sub_le m 1) j
        have hdecomp :
            m ^ (j + 1) - (m - 1) ^ (j + 1) = m * (m ^ j - (m - 1) ^ j) + (m - 1) ^ j := by
          rw [pow_succ', pow_succ', Nat.mul_sub]
          have h1 : (m - 1) * (m - 1) ^ j + (m - 1) ^ j = m * (m - 1) ^ j := by
            simpa [Nat.add_mul, Nat.sub_add_cancel hm] using
              (Nat.add_mul (m - 1) 1 ((m - 1) ^ j)).symm
          have h2 : m * (m - 1) ^ j ≤ m * m ^ j := Nat.mul_le_mul_left m hle
          omega
        have hmul : m * (m ^ j - (m - 1) ^ j) ≤ j * m ^ j := by
          calc
            m * (m ^ j - (m - 1) ^ j) ≤ m * (j * m ^ (j - 1)) := Nat.mul_le_mul_left m ih
            _ = j * (m * m ^ (j - 1)) := by ring
            _ = j * m ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj]
        rw [hdecomp, Nat.add_sub_cancel]
        calc
          m * (m ^ j - (m - 1) ^ j) + (m - 1) ^ j ≤ j * m ^ j + m ^ j :=
            Nat.add_le_add hmul hle
          _ = (j + 1) * m ^ j := by ring

/-- When `0 < k` and `2 * k ≤ r + 1`, we have `(r + 1) ^ k ≤ 2 * r ^ k`. -/
theorem succ_pow_le_two_mul_pow {r k : ℕ} (hk : 0 < k) (hr : 2 * k ≤ r + 1) :
    (r + 1) ^ k ≤ 2 * r ^ k := by
  have hdiff := pow_sub_pred_pow_le (r + 1) k
  simp only [Nat.add_sub_cancel] at hdiff
  have hle : r ^ k ≤ (r + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ r) k
  have hmul : 2 * ((r + 1) ^ k - r ^ k) ≤ (r + 1) ^ k := by
    calc
      2 * ((r + 1) ^ k - r ^ k) ≤ 2 * (k * (r + 1) ^ (k - 1)) :=
        Nat.mul_le_mul_left 2 hdiff
      _ = (2 * k) * (r + 1) ^ (k - 1) := by ring
      _ ≤ (r + 1) * (r + 1) ^ (k - 1) := Nat.mul_le_mul_right _ hr
      _ = (r + 1) ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  omega

/-- For any `k, N : ℕ`, there exists `m : ℕ` such that `N ≤ m ^ k ∨ k = 0`. -/
lemma exists_le_pow_or_eq_zero (k N : ℕ) : ∃ m : ℕ, N ≤ m ^ k ∨ k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨N, Or.inl (Nat.le_self_pow hk.ne' N)⟩

/-- The integer ceiling $k$-th root $\lceil N^{1/k} \rceil$, defined as the least natural number `m`
satisfying `N ≤ m ^ k ∨ k = 0`. -/
noncomputable def kthRootCeil (k N : ℕ) : ℕ :=
  Nat.find (exists_le_pow_or_eq_zero k N)

/-- For `0 < k`, `N ≤ (kthRootCeil k N) ^ k`. -/
theorem le_kthRootCeil_pow {k : ℕ} (hk : 0 < k) (N : ℕ) :
    N ≤ (kthRootCeil k N) ^ k :=
  (Nat.find_spec (exists_le_pow_or_eq_zero k N)).resolve_right hk.ne'

/-- For `0 < k` and `0 < N`, `0 < kthRootCeil k N`. -/
theorem kthRootCeil_pos {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    0 < kthRootCeil k N := by
  by_contra hnot
  have hzero : kthRootCeil k N = 0 := Nat.eq_zero_of_not_pos hnot
  have hle := le_kthRootCeil_pow hk N
  rw [hzero, zero_pow hk.ne'] at hle
  omega

/-- For `0 < k` and `0 < N`, `(kthRootCeil k N - 1) ^ k < N`. -/
theorem pred_kthRootCeil_pow_lt {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    (kthRootCeil k N - 1) ^ k < N := by
  have hpos : 0 < kthRootCeil k N := kthRootCeil_pos hk hN
  have hlt : kthRootCeil k N - 1 < kthRootCeil k N := Nat.sub_lt hpos Nat.one_pos
  have hmin := Nat.find_min (exists_le_pow_or_eq_zero k N) hlt
  push Not at hmin
  exact hmin.1

/-- For `0 < k`, the gap `(kthRootCeil k N) ^ k - N` is at most
`k * (kthRootCeil k N) ^ (k - 1)`. -/
theorem kthRootCeil_pow_sub_le {k : ℕ} (hk : 0 < k) (N : ℕ) :
    (kthRootCeil k N) ^ k - N ≤ k * (kthRootCeil k N) ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : kthRootCeil k 0 = 0 :=
      (Nat.find_eq_zero (exists_le_pow_or_eq_zero k 0)).mpr (Or.inl (Nat.zero_le _))
    rw [h0, zero_pow hk.ne']; simp
  · have hlt : (kthRootCeil k N - 1) ^ k < N := pred_kthRootCeil_pow_lt hk hN
    have hsub : (kthRootCeil k N) ^ k - N ≤ (kthRootCeil k N) ^ k - (kthRootCeil k N - 1) ^ k :=
      Nat.sub_le_sub_left (le_of_lt hlt) _
    exact hsub.trans (pow_sub_pred_pow_le (kthRootCeil k N) k)

/-- Monotonicity lower bound for `kthRootCeil`: if `0 < k` and `M ^ k ≤ N`, then
`M ≤ kthRootCeil k N`. -/
theorem le_kthRootCeil_of_pow_le {k M N : ℕ} (hk : 0 < k) (hMN : M ^ k ≤ N) :
    M ≤ kthRootCeil k N := by
  by_contra hlt
  have hpow : (kthRootCeil k N) ^ k < M ^ k :=
    Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) hk.ne'
  have hle := le_kthRootCeil_pow hk N
  omega

end VertexDeletionAndKthRoot

/-! ### 2. Main Theorem (`\label{main}`): Asymptotic Lower Bound on $\mathrm{RS}$ -/

section MainTheorem

/-- Automatic domain extraction: any asymptotic lower bound
`(fun n ↦ (n : ℝ) ^ c) =O[atTop] (fun n ↦ (ors n ⌊ε * n⌋₊ : ℝ))` forces `0 < ε ∧ ε ≤ 1 / 2`
(since `ors n ⌊ε * n⌋₊ = 0` for all sufficiently large `n` whenever `ε ≤ 0` or `ε > 1 / 2`). -/
theorem pos_and_le_half_of_isBigO_ors {ε c : ℝ}
    (hORS : (fun n : ℕ ↦ (n : ℝ) ^ c) =O[atTop]
      (fun n : ℕ ↦ (ors n ⌊ε * (n : ℝ)⌋₊ : ℝ))) :
    0 < ε ∧ ε ≤ 1 / 2 := by
  obtain ⟨C, _, hC_ev⟩ := hORS.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC_ev
  rcases hC_ev with ⟨N₀, hN₀⟩
  constructor
  · by_contra hle
    push Not at hle
    let n : ℕ := max N₀ 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
    have hfl : ⌊ε * (n : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr
        (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hle hn_pos.le) zero_lt_one)
    have hbound := hN₀ n (le_max_left _ _)
    rw [hfl, ors_zero_right, Nat.cast_zero, norm_zero, mul_zero,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos c).le] at hbound
    exact (Real.rpow_pos_of_pos hn_pos c).not_ge hbound
  · by_contra hgt
    push Not at hgt
    have hη : 0 < 2 * ε - 1 := by linarith
    let n : ℕ := max N₀ (max 1 (⌈2 / (2 * ε - 1)⌉₊ + 1))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans (le_max_right _ _)))
    have hn_big : 2 / (2 * ε - 1) < (n : ℝ) := by
      have h1 : ⌈2 / (2 * ε - 1)⌉₊ + 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
      have h2 : (⌈2 / (2 * ε - 1)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      have h3 : 2 / (2 * ε - 1) ≤ (⌈2 / (2 * ε - 1)⌉₊ : ℝ) := Nat.le_ceil _
      linarith
    have hmul : 2 < (2 * ε - 1) * (n : ℝ) := by
      have h := (div_lt_iff₀ hη).mp hn_big
      linarith
    have hfl_gt : ε * (n : ℝ) - 1 < (⌊ε * (n : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hlt_R : (n : ℝ) < (2 * ⌊ε * (n : ℝ)⌋₊ : ℝ) := by linarith
    have hlt_nat : n < 2 * ⌊ε * (n : ℝ)⌋₊ := by exact_mod_cast hlt_R
    have hbound := hN₀ n (le_max_left _ _)
    rw [ors_eq_zero_of_lt_two_mul hlt_nat, Nat.cast_zero, norm_zero, mul_zero,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos c).le] at hbound
    exact (Real.rpow_pos_of_pos hn_pos c).not_ge hbound

/-- Asymptotic lower bound on `rs` with ceiling exponent `k = ⌈1 / δ⌉₊`: for any `0 ≤ c` and
`0 < δ`, if `(fun n ↦ (n : ℝ) ^ c) =O[atTop] (fun n ↦ (ors n ⌊ε * n⌋₊ : ℝ))`, then
`(fun n ↦ (n : ℝ) ^ (c * (1 - δ))) =O[atTop]`
`(fun n ↦ (rs n ⌊(1 / 4) * ε ^ ⌈1 / δ⌉₊ * n⌋₊ : ℝ))`. -/
theorem rs_asymptotic_lower_bound_ceil {ε c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ)
    (hORS : (fun n : ℕ ↦ (n : ℝ) ^ c) =O[atTop]
      (fun n : ℕ ↦ (ors n ⌊ε * (n : ℝ)⌋₊ : ℝ))) :
    (fun n : ℕ ↦ (n : ℝ) ^ (c * (1 - δ))) =O[atTop]
      (fun n : ℕ ↦ (rs n ⌊(1 / 4 : ℝ) * ε ^ ⌈1 / δ⌉₊ * (n : ℝ)⌋₊ : ℝ)) := by
  obtain ⟨hε₀, hε₁⟩ := pos_and_le_half_of_isBigO_ors hORS
  obtain ⟨C, hC₀, hC_ev⟩ := hORS.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC_ev
  rcases hC_ev with ⟨M₀, hM₀⟩
  let k : ℕ := ⌈1 / δ⌉₊
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (one_div_pos.mpr hδ)
  have hk_ge : 1 / δ ≤ (k : ℝ) := Nat.le_ceil (1 / δ)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hexp_le : c * (1 - δ) ≤ c * ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hmul : 1 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hk_ge
    have h1 : 1 / (k : ℝ) ≤ δ := (div_le_iff₀ hkR_pos).mpr (by linarith)
    have h2 : 1 - δ ≤ ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one, sub_div, div_self hkR_pos.ne']
      linarith
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 hc
  let α : ℝ := (1 / 4 : ℝ) * ε ^ k
  have hα_pos : 0 < α := by positivity
  let M_min : ℕ := max (max M₀ 1) (max ⌈(2 * (k : ℝ)) / ε⌉₊ ⌈(4 * (k : ℝ)) / (ε ^ k)⌉₊)
  let N_min : ℕ := max (M_min ^ k) (max ⌈1 / α⌉₊ 1)
  refine IsBigO.of_bound (C ^ (k - 1) * (k : ℝ)) (eventually_atTop.mpr ⟨N_min, fun N hN ↦ ?_⟩)
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN))
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ge_α : ⌈1 / α⌉₊ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_ge_Mpow : M_min ^ k ≤ N := (le_max_left _ _).trans hN
  let m : ℕ := kthRootCeil k N
  have hm_ge : M_min ≤ m := le_kthRootCeil_of_pow_le hk_pos hN_ge_Mpow
  have hm_M₀ : M₀ ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm_ge
  have hm_2k : ⌈(2 * (k : ℝ)) / ε⌉₊ ≤ m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge
  have hm_4k : ⌈(4 * (k : ℝ)) / (ε ^ k)⌉₊ ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge
  let r : ℕ := ⌊ε * (m : ℝ)⌋₊
  let r' : ℕ := ⌊α * (N : ℝ)⌋₊
  have h2k_le_εm : 2 * (k : ℝ) ≤ ε * (m : ℝ) := by
    have h1 : (2 * (k : ℝ)) / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_2k)
    have h2 := (div_le_iff₀ hε₀).mp h1
    linarith
  have hr_pos : 0 < r := by
    have hkR_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    exact Nat.floor_pos.mpr (by linarith)
  have h2k_le_r1 : 2 * k ≤ r + 1 := by
    have hlt : 2 * (k : ℝ) < ((r + 1 : ℕ) : ℝ) := by
      push_cast
      exact h2k_le_εm.trans_lt (Nat.lt_floor_add_one (ε * (m : ℝ)))
    exact le_of_lt (by exact_mod_cast hlt)
  have h2r_le_m : 2 * r ≤ m := by
    have hle : (2 * r : ℝ) ≤ (m : ℝ) := by
      have hfl : (r : ℝ) ≤ ε * (m : ℝ) := Nat.floor_le (by positivity)
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    exact_mod_cast hle
  have hr'_pos : 0 < r' := by
    have h1 : 1 / α ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_ge_α)
    have h2 : 1 ≤ α * (N : ℝ) := by
      have hmul := (div_le_iff₀ hα_pos).mp h1
      linarith
    exact Nat.floor_pos.mpr h2
  have hNm : N ≤ m ^ k := le_kthRootCeil_pow hk_pos N
  have hsub : r' ≤ r ^ k - (m ^ k - N) := by
    have hr1_pow : (ε * (m : ℝ)) ^ k ≤ 2 * (r : ℝ) ^ k := by
      have hfl : ε * (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
        push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
      have hpow1 : (ε * (m : ℝ)) ^ k ≤ (((r + 1 : ℕ) : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hfl k
      have hpow2 : (((r + 1 : ℕ) : ℝ)) ^ k ≤ 2 * (r : ℝ) ^ k := by
        exact_mod_cast succ_pow_le_two_mul_pow hk_pos h2k_le_r1
      exact hpow1.trans hpow2
    have hgap_R : ((m ^ k - N : ℕ) : ℝ) ≤ (1 / 4) * ε ^ k * (m : ℝ) ^ k := by
      have hgap_nat : ((m ^ k - N : ℕ) : ℝ) ≤ (k : ℝ) * (m : ℝ) ^ (k - 1) := by
        exact_mod_cast kthRootCeil_pow_sub_le hk_pos N
      have h4k_le : (4 * (k : ℝ)) / (ε ^ k) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hm_4k)
      have hkm : (k : ℝ) ≤ (1 / 4) * ε ^ k * (m : ℝ) := by
        have hεk_pos : 0 < ε ^ k := pow_pos hε₀ k
        have hmul := (div_le_iff₀ hεk_pos).mp h4k_le
        linarith
      have hpow_eq : (m : ℝ) * (m : ℝ) ^ (k - 1) = (m : ℝ) ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk_pos]
      calc
        ((m ^ k - N : ℕ) : ℝ) ≤ (k : ℝ) * (m : ℝ) ^ (k - 1) := hgap_nat
        _ ≤ ((1 / 4) * ε ^ k * (m : ℝ)) * (m : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hkm (by positivity)
        _ = (1 / 4) * ε ^ k * ((m : ℝ) * (m : ℝ) ^ (k - 1)) := by ring
        _ = (1 / 4) * ε ^ k * (m : ℝ) ^ k := by rw [hpow_eq]
    have hr'_le_R : (r' : ℝ) + ((m ^ k - N : ℕ) : ℝ) ≤ (r : ℝ) ^ k := by
      have hr'_fl : (r' : ℝ) ≤ α * (N : ℝ) := Nat.floor_le (by positivity)
      have hN_m : (N : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast hNm
      have hα_N : α * (N : ℝ) ≤ (1 / 4) * ε ^ k * (m : ℝ) ^ k := by
        calc
          α * (N : ℝ) = ((1 / 4) * ε ^ k) * (N : ℝ) := rfl
          _ ≤ ((1 / 4) * ε ^ k) * (m : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hN_m (by positivity)
      have hhalf : (1 / 2) * ε ^ k * (m : ℝ) ^ k ≤ (r : ℝ) ^ k := by
        rw [mul_pow] at hr1_pow
        linarith
      linarith
    have hadd_le : r' + (m ^ k - N) ≤ r ^ k := by exact_mod_cast hr'_le_R
    omega
  have hrs_ge : ((ors m r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs N r' : ℝ) :=
    rs_ge_ors_pow_div_of_le_pow_sub hNm hr_pos h2r_le_m hk_pos hr'_pos hsub
  have hors_ge : (m : ℝ) ^ c ≤ C * (ors m r : ℝ) := by
    have h := hM₀ m hm_M₀
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  have hN_pow_le : (N : ℝ) ^ (c * (1 - δ)) ≤ ((m : ℝ) ^ c) ^ (k - 1) := by
    have h1 : (N : ℝ) ^ (c * (1 - δ)) ≤ (N : ℝ) ^ (c * ((k - 1 : ℕ) : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge_one hexp_le
    have h2 :
        (N : ℝ) ^ (c * ((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤
          (((m : ℝ) ^ k) : ℝ) ^ (c * ((k - 1 : ℕ) : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hNm) (by positivity)
    have h3 :
        (((m : ℝ) ^ k) : ℝ) ^ (c * ((k - 1 : ℕ) : ℝ) / (k : ℝ)) = ((m : ℝ) ^ c) ^ (k - 1) := by
      rw [← Real.rpow_natCast (m : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg m),
        ← Real.rpow_natCast ((m : ℝ) ^ c) (k - 1), ← Real.rpow_mul (Nat.cast_nonneg m)]
      congr 1
      field_simp [hkR_pos.ne']
    exact (h1.trans h2).trans_eq h3
  have hpow_ors : ((m : ℝ) ^ c) ^ (k - 1) ≤ C ^ (k - 1) * (ors m r : ℝ) ^ (k - 1) := by
    calc
      ((m : ℝ) ^ c) ^ (k - 1) ≤ (C * (ors m r : ℝ)) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) hors_ge (k - 1)
      _ = C ^ (k - 1) * (ors m r : ℝ) ^ (k - 1) := mul_pow C _ (k - 1)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hrs_mul : (ors m r : ℝ) ^ (k - 1) ≤ (k : ℝ) * (rs N r' : ℝ) := by
    have hmul := (div_le_iff₀ hkR_pos).mp hrs_ge
    linarith
  calc
    (N : ℝ) ^ (c * (1 - δ)) ≤ ((m : ℝ) ^ c) ^ (k - 1) := hN_pow_le
    _ ≤ C ^ (k - 1) * (ors m r : ℝ) ^ (k - 1) := hpow_ors
    _ ≤ C ^ (k - 1) * ((k : ℝ) * (rs N r' : ℝ)) :=
      mul_le_mul_of_nonneg_left hrs_mul (by positivity)
    _ = (C ^ (k - 1) * (k : ℝ)) * (rs N r' : ℝ) := by ring

/-- Asymptotic lower bound on `rs` with explicit matching size `⌊(ε / 4) * ε ^ (1 / δ) * n⌋₊`:
for any `0 ≤ c` and `0 < δ`, if `(fun n ↦ (n : ℝ) ^ c) =O[atTop] (fun n ↦ (ors n ⌊ε * n⌋₊ : ℝ))`,
then `(fun n ↦ (n : ℝ) ^ (c * (1 - δ))) =O[atTop]`
`(fun n ↦ (rs n ⌊(ε / 4) * ε ^ (1 / δ) * n⌋₊ : ℝ))`. -/
theorem rs_asymptotic_lower_bound_explicit {ε c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ)
    (hORS : (fun n : ℕ ↦ (n : ℝ) ^ c) =O[atTop]
      (fun n : ℕ ↦ (ors n ⌊ε * (n : ℝ)⌋₊ : ℝ))) :
    (fun n : ℕ ↦ (n : ℝ) ^ (c * (1 - δ))) =O[atTop]
      (fun n : ℕ ↦ (rs n ⌊(ε / 4) * ε ^ (1 / δ) * (n : ℝ)⌋₊ : ℝ)) := by
  obtain ⟨hε₀, hε₁⟩ := pos_and_le_half_of_isBigO_ors hORS
  have hceil := rs_asymptotic_lower_bound_ceil hc hδ hORS
  have hε_pow : (ε / 4) * ε ^ (1 / δ) ≤ (1 / 4) * ε ^ ⌈1 / δ⌉₊ := by
    have hk_le : (⌈1 / δ⌉₊ : ℝ) ≤ 1 / δ + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (le_of_lt (one_div_pos.mpr hδ)))
    have h1 : ε ^ (1 / δ + 1) ≤ ε ^ (⌈1 / δ⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε₀ (by linarith) hk_le
    rw [Real.rpow_add hε₀, Real.rpow_one, Real.rpow_natCast] at h1
    linarith
  let α : ℝ := (ε / 4) * ε ^ (1 / δ)
  have hα_pos : 0 < α := by positivity
  refine hceil.trans (IsBigO.of_bound 1 (eventually_atTop.mpr ⟨⌈1 / α⌉₊, fun n hn ↦ ?_⟩))
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : 1 / α ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : 1 ≤ α * (n : ℝ) := by
    have hmul := (div_le_iff₀ hα_pos).mp h1
    linarith
  have hr'_pos : 0 < ⌊α * (n : ℝ)⌋₊ := Nat.floor_pos.mpr h2
  have hr_le : ⌊α * (n : ℝ)⌋₊ ≤ ⌊(1 / 4 : ℝ) * ε ^ ⌈1 / δ⌉₊ * (n : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hε_pow (Nat.cast_nonneg n))
  exact_mod_cast rs_anti_right hr'_pos hr_le

/-- When `δ = 1 / k` (`0 < k`), the asymptotic lower bound on `rs` holds with matching size
`⌊(1 / 4) * ε ^ (1 / δ) * n⌋₊` and absolute constant `1 / 4` independent of both `ε` and `δ`. -/
theorem rs_asymptotic_lower_bound_inv_nat {ε c : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (hk : 0 < k)
    (hORS : (fun n : ℕ ↦ (n : ℝ) ^ c) =O[atTop]
      (fun n : ℕ ↦ (ors n ⌊ε * (n : ℝ)⌋₊ : ℝ))) :
    (fun n : ℕ ↦ (n : ℝ) ^ (c * (1 - 1 / (k : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ (rs n ⌊(1 / 4 : ℝ) * ε ^ (1 / (1 / (k : ℝ))) * (n : ℝ)⌋₊ : ℝ)) := by
  have hδ : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  have hceil := rs_asymptotic_lower_bound_ceil hc hδ hORS
  have hinv : 1 / (1 / (k : ℝ)) = (k : ℝ) := one_div_one_div (k : ℝ)
  have hnat : ⌈1 / (1 / (k : ℝ))⌉₊ = k := by rw [hinv, Nat.ceil_natCast]
  simpa [hinv, hnat, Real.rpow_natCast] using hceil

/-- Existential `=Θ[atTop]` asymptotic lower bound on `rs`: if
`(fun n ↦ (n : ℝ) ^ c) =O[atTop] (fun n ↦ (ors n ⌊ε * n⌋₊ : ℝ))` for `0 ≤ c`, then for any
`0 < δ`, there exists a matching-size sequence `r : ℕ → ℕ` with `r n = Θ(ε ^ (1 / δ) * n)` such
that `(fun n ↦ (n : ℝ) ^ (c * (1 - δ))) =O[atTop] (fun n ↦ (rs n (r n) : ℝ))`. -/
theorem rs_asymptotic_lower_bound_theta {ε c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ)
    (hORS : (fun n : ℕ ↦ (n : ℝ) ^ c) =O[atTop]
      (fun n : ℕ ↦ (ors n ⌊ε * (n : ℝ)⌋₊ : ℝ))) :
    ∃ r : ℕ → ℕ,
      ((fun n : ℕ ↦ (r n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ ε ^ (1 / δ) * (n : ℝ))) ∧
      ((fun n : ℕ ↦ (n : ℝ) ^ (c * (1 - δ))) =O[atTop] (fun n : ℕ ↦ (rs n (r n) : ℝ))) := by
  obtain ⟨hε₀, _⟩ := pos_and_le_half_of_isBigO_ors hORS
  let r : ℕ → ℕ := fun n ↦ ⌊(ε / 4) * ε ^ (1 / δ) * (n : ℝ)⌋₊
  refine ⟨r, ⟨?_, ?_⟩, rs_asymptotic_lower_bound_explicit hc hδ hORS⟩
  · refine IsBigO.of_bound (ε / 4) (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hfl : (r n : ℝ) ≤ (ε / 4) * ε ^ (1 / δ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    linarith
  · let α : ℝ := (ε / 4) * ε ^ (1 / δ)
    have hα : 0 < α := by positivity
    refine IsBigO.of_bound (8 / ε) (eventually_atTop.mpr ⟨⌈2 / α⌉₊, fun n hn ↦ ?_⟩)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h2 : 2 ≤ α * (n : ℝ) := by
      have h1 : 2 / α ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hmul := (div_le_iff₀ hα).mp h1
      linarith
    have hfl : α * (n : ℝ) - 1 ≤ (r n : ℝ) :=
      le_of_lt (Nat.sub_one_lt_floor (α * (n : ℝ)))
    have hhalf : (1 / 2) * (α * (n : ℝ)) ≤ (r n : ℝ) := by linarith
    have hEq : (8 / ε) * ((1 / 2) * (α * (n : ℝ))) = ε ^ (1 / δ) * (n : ℝ) := by
      dsimp [α]
      field_simp [hε₀.ne']
      ring
    calc
      ε ^ (1 / δ) * (n : ℝ) = (8 / ε) * ((1 / 2) * (α * (n : ℝ))) := hEq.symm
      _ ≤ (8 / ε) * (r n : ℝ) := mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- Existential linear-matching asymptotic transfer from `ors` to `rs`: if there exists `ε > 0`
with `ORS(n, ⌊ε n⌋₊) ≥ Ω(n ^ c)` (`0 ≤ c`), then for any fixed `δ > 0`, there exists `ε' > 0`
with `RS(n, ⌊ε' n⌋₊) ≥ Ω(n ^ (c * (1 - δ)))`. -/
theorem exists_rs_asymptotic_lower_bound {c : ℝ} (hc : 0 ≤ c)
    (hORS : ∃ ε : ℝ, 0 < ε ∧
      (fun n : ℕ ↦ (n : ℝ) ^ c) =O[atTop] (fun n : ℕ ↦ (ors n ⌊ε * (n : ℝ)⌋₊ : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε' : ℝ, 0 < ε' ∧
      (fun n : ℕ ↦ (n : ℝ) ^ (c * (1 - δ))) =O[atTop]
        (fun n : ℕ ↦ (rs n ⌊ε' * (n : ℝ)⌋₊ : ℝ)) := by
  rcases hORS with ⟨ε, hε₀, h⟩
  exact ⟨(1 / 4 : ℝ) * ε ^ ⌈1 / δ⌉₊, by positivity, rs_asymptotic_lower_bound_ceil hc hδ h⟩

/-! ### 3. Concrete Intended-Domain Joint Non-Vacuity Witness -/

/-- For `ε = 1 / 4` and `c = 0`, the hypothesis
`(fun n ↦ (n : ℝ) ^ 0) =O[atTop] (fun n ↦ (ors n ⌊(1 / 4) * n⌋₊ : ℝ))` holds unconditionally
under standard Lean axioms (since `1 ≤ ors n ⌊n / 4⌋₊` for all `n ≥ 4`). Whether any `c > 0`
satisfies this bound is an open problem (`ors.tex` line 100). -/
theorem ors_quarter_isBigO_pow_zero :
    (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (ors n ⌊(1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ)) := by
  refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  rw [Real.rpow_zero, norm_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hr_pos : 0 < ⌊(1 / 4 : ℝ) * (n : ℝ)⌋₊ := by
    refine Nat.floor_pos.mpr ?_
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2r_le : 2 * ⌊(1 / 4 : ℝ) * (n : ℝ)⌋₊ ≤ n := by
    have hfl : (⌊(1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hle : (2 * ⌊(1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact_mod_cast hle
  exact_mod_cast one_le_ors_of_two_mul_le hr_pos h2r_le

/-- Concrete intended-domain witness demonstrating that all hypotheses and conclusions of
`rs_asymptotic_lower_bound_ceil`, `rs_asymptotic_lower_bound_explicit`, and
`rs_asymptotic_lower_bound_theta` are jointly satisfied at `(ε, c, δ) = (1 / 4, 0, 1 / 2)`. -/
theorem exists_intended_domain_main_theorem_witness :
    ∃ ε c δ : ℝ,
      0 ≤ c ∧ 0 < δ ∧
      ((fun n : ℕ ↦ (n : ℝ) ^ c) =O[atTop]
        (fun n : ℕ ↦ (ors n ⌊ε * (n : ℝ)⌋₊ : ℝ))) ∧
      ((fun n : ℕ ↦ (n : ℝ) ^ (c * (1 - δ))) =O[atTop]
        (fun n : ℕ ↦ (rs n ⌊(1 / 4 : ℝ) * ε ^ ⌈1 / δ⌉₊ * (n : ℝ)⌋₊ : ℝ))) := by
  refine ⟨1 / 4, 0, 1 / 2, by norm_num, by norm_num, ors_quarter_isBigO_pow_zero, ?_⟩
  exact rs_asymptotic_lower_bound_ceil (by norm_num) (by norm_num) ors_quarter_isBigO_pow_zero

end MainTheorem

end Papers.arxiv_2502_02455
