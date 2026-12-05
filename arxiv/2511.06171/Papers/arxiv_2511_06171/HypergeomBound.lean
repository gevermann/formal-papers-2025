module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Yizhi Huang, Shivam
   Nadimpalli, Rocco A. Servedio, Tianqi Yang, "Halfspaces are hard to test with relative
   error", arXiv:2511.06171, https://arxiv.org/abs/2511.06171. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06171.Defs
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric and Binomial Window Bounds for Query Hardness

Formalization of Claim 13 (`claim:simple1`) and the Case-2 four-binomial ratio bound used in
Lemma 12 (`lemma:easy2`) of `arXiv:2511.06171` (`sections/Boolean-lower-bound.tex:1265-1670`).

## Main results

* `Papers.arxiv_2511_06171.hypergeom_point_mass_le`: Claim 13 (`claim:simple1`), proving the
  `O(n^{-0.05})` point-mass bound for hypergeometric distributions.
* `Papers.arxiv_2511_06171.case2_binomial_window_bound`: uniform `(1/2, 2)` stability of
  four-binomial products across a `± ⌊n^{0.35}⌋₊` window for Case 2 of Lemma 12.
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators ENNReal Topology

/-! ### Claim 13 (`claim:simple1`): Hypergeometric Point-Mass Bound -/

/-- Helper: `c ≤ (n : ℝ) ^ a` with `c > 0` and `a ≠ 0` implies `(n : ℝ) > 0`. -/
private theorem pos_of_rpow_ge {n : ℕ} {a c : ℝ} (hc : 0 < c) (ha : a ≠ 0)
    (h : c ≤ (n : ℝ) ^ a) : (0 : ℝ) < (n : ℝ) := by
  by_contra hnp
  have hn0 : n = 0 := by
    have : (n : ℝ) ≤ 0 := not_lt.1 hnp
    exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
  subst hn0
  rw [Nat.cast_zero, Real.zero_rpow ha] at h
  linarith

/-- One-sided case `k ≤ α₁ * m₀ / (α₀ + α₁)` of Claim 13 (`claim:simple1`). -/
private theorem hypergeom_point_mass_le_of_le {n m₀ m₁ α₀ α₁ k : ℕ}
    (hn10 : (10 : ℝ) ≤ (n : ℝ) ^ (0.05 : ℝ))
    (hsum : m₀ + m₁ = α₀ + α₁)
    (hα : α₀ + α₁ ≤ n)
    (hm₀ : (n : ℝ) ^ (0.2 : ℝ) ≤ (m₀ : ℝ))
    (hm₁ : (n : ℝ) ^ (0.2 : ℝ) ≤ (m₁ : ℝ))
    (hα₀ : (n : ℝ) ^ (0.9 : ℝ) / 3 ≤ (α₀ : ℝ))
    (hα₁ : (n : ℝ) ^ (0.9 : ℝ) / 3 ≤ (α₁ : ℝ))
    (hk : k ≤ α₁)
    (hkβ : (k : ℝ) ≤ (α₁ : ℝ) * (m₀ : ℝ) / ((α₀ + α₁ : ℕ) : ℝ)) :
    ((m₀.choose k : ℝ) * (m₁.choose (α₁ - k) : ℝ)) / (((α₀ + α₁).choose α₁ : ℕ) : ℝ) ≤
      20 / (n : ℝ) ^ (0.05 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := pos_of_rpow_ge (by norm_num) (by norm_num) hn10
  have hn05_pos : 0 < (n : ℝ) ^ (0.05 : ℝ) := by linarith
  have hn10_sq : (100 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
    have hsq : ((n : ℝ) ^ (0.05 : ℝ)) ^ 2 = (n : ℝ) ^ (0.1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    nlinarith only [hn10, hsq]
  have hα_pos : (0 : ℝ) < ((α₀ + α₁ : ℕ) : ℝ) := by
    have h09 : (0 : ℝ) < (n : ℝ) ^ (0.9 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    push_cast; linarith only [hα₀, hα₁, h09]
  have hα_le : ((α₀ + α₁ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hα
  -- If `k > m₀` or `α₁ - k > m₁`, the numerator is `0`.
  by_cases hkm0 : k ≤ m₀
  swap
  · rw [Nat.choose_eq_zero_of_lt (n := m₀) (by omega), Nat.cast_zero, zero_mul, zero_div]
    positivity
  by_cases hkm1 : α₁ - k ≤ m₁
  swap
  · rw [Nat.choose_eq_zero_of_lt (n := m₁) (by omega), Nat.cast_zero, mul_zero, zero_div]
    positivity
  -- Set `M = ⌊n^{0.05} / 10⌋₊` and `N Δ = C(m₀, k+Δ) * C(m₁, α₁-k-Δ)`.
  let M : ℕ := ⌊(n : ℝ) ^ (0.05 : ℝ) / 10⌋₊
  have hM_ge : 1 ≤ M := Nat.le_floor (by linarith)
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (0.05 : ℝ) / 10 := Nat.floor_le (by positivity)
  have hM_succ_gt : (n : ℝ) ^ (0.05 : ℝ) / 10 < ((M + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  let α : ℝ := ((α₀ + α₁ : ℕ) : ℝ)
  let β : ℝ := (α₁ : ℝ) * (m₀ : ℝ) / α
  let B₁ : ℝ := (m₀ : ℝ) * (α₀ : ℝ) / α
  let B₂ : ℝ := (α₁ : ℝ) * (m₁ : ℝ) / α
  let B₃ : ℝ := (α₁ : ℝ) * (m₀ : ℝ) / α
  let B₄ : ℝ := (m₁ : ℝ) * (α₀ : ℝ) / α
  have hα_eq : α = (α₀ : ℝ) + (α₁ : ℝ) := by dsimp [α]; push_cast; rfl
  have hsumR : (m₀ : ℝ) + (m₁ : ℝ) = α := by dsimp [α]; exact_mod_cast hsum
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hkβ' : (k : ℝ) ≤ β := hkβ
  have hB1_eq : (m₀ : ℝ) - β = B₁ := by
    dsimp [β, B₁]; field_simp [hα_ne]; rw [hα_eq]; ring
  have hB2_eq : (α₁ : ℝ) - β = B₂ := by
    dsimp [β, B₂]; field_simp [hα_ne]; rw [← hsumR]; ring
  have hB4_eq : (m₁ : ℝ) - (α₁ : ℝ) + β = B₄ := by
    dsimp [β, B₄]; field_simp [hα_ne]
    have hα0_sub : (α₀ : ℝ) = (m₀ : ℝ) + (m₁ : ℝ) - (α₁ : ℝ) := by
      linarith only [hsumR, hα_eq]
    rw [← hsumR, hα0_sub]; ring
  have hpow02 : (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) / 3) / (n : ℝ) =
      (n : ℝ) ^ (0.1 : ℝ) / 3 := by
    have h1 : (n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (0.9 : ℝ) = (n : ℝ) ^ (1.1 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (n : ℝ) ^ (1.1 : ℝ) / (n : ℝ) = (n : ℝ) ^ (0.1 : ℝ) := by
      rw [show (n : ℝ) ^ (1.1 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1.1 : ℝ) / (n : ℝ) ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_sub hn_pos]
      norm_num
    calc (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) / 3) / (n : ℝ)
        = ((n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (0.9 : ℝ) / (n : ℝ)) / 3 := by ring
      _ = (n : ℝ) ^ (0.1 : ℝ) / 3 := by rw [h1, h2]
  have hB_ge : ∀ B ∈ ({B₁, B₂, B₃, B₄} : Finset ℝ), (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B := by
    intro B hB
    have h1 : (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B₁ := by
      dsimp [B₁]
      calc (n : ℝ) ^ (0.1 : ℝ) / 3
          = (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) / 3) / (n : ℝ) := hpow02.symm
        _ ≤ (m₀ : ℝ) * (α₀ : ℝ) / α := by gcongr
    have h2 : (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B₂ := by
      dsimp [B₂]
      calc (n : ℝ) ^ (0.1 : ℝ) / 3
          = (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) / 3) / (n : ℝ) := hpow02.symm
        _ = ((n : ℝ) ^ (0.9 : ℝ) / 3) * (n : ℝ) ^ (0.2 : ℝ) / (n : ℝ) := by ring
        _ ≤ (α₁ : ℝ) * (m₁ : ℝ) / α := by gcongr
    have h3 : (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B₃ := by
      dsimp [B₃]
      calc (n : ℝ) ^ (0.1 : ℝ) / 3
          = (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) / 3) / (n : ℝ) := hpow02.symm
        _ = ((n : ℝ) ^ (0.9 : ℝ) / 3) * (n : ℝ) ^ (0.2 : ℝ) / (n : ℝ) := by ring
        _ ≤ (α₁ : ℝ) * (m₀ : ℝ) / α := by gcongr
    have h4 : (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B₄ := by
      dsimp [B₄]
      calc (n : ℝ) ^ (0.1 : ℝ) / 3
          = (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) / 3) / (n : ℝ) := hpow02.symm
        _ ≤ (m₁ : ℝ) * (α₀ : ℝ) / α := by gcongr
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
  have hB1 : (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B₁ := hB_ge B₁ (by simp)
  have hB2 : (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B₂ := hB_ge B₂ (by simp)
  have hB3 : (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B₃ := hB_ge B₃ (by simp)
  have hB4 : (n : ℝ) ^ (0.1 : ℝ) / 3 ≤ B₄ := hB_ge B₄ (by simp)
  let N : ℕ → ℝ := fun Δ => (m₀.choose (k + Δ) : ℝ) * (m₁.choose (α₁ - (k + Δ)) : ℝ)
  let x : ℝ := 3 * (M : ℝ) / (n : ℝ) ^ (0.1 : ℝ)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le : x ≤ 3 / (10 * (n : ℝ) ^ (0.05 : ℝ)) := by
    dsimp [x]
    have hsq : ((n : ℝ) ^ (0.05 : ℝ)) ^ 2 = (n : ℝ) ^ (0.1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← hsq]
    nlinarith only [hM_le, hn05_pos]
  have hx_small : x ≤ 1 / 4 := by
    have : 3 / (10 * (n : ℝ) ^ (0.05 : ℝ)) ≤ 3 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn10]
    linarith only [hx_le, this]
  -- Step ratio bound `N (Δ + 1) ≥ (1 - 4 x) * N Δ` for `Δ < M`.
  have hstep : ∀ Δ : ℕ, Δ < M → (1 - 4 * x) * N Δ ≤ N (Δ + 1) := by
    intro Δ hΔ
    have hΔ_le_M : (Δ + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hΔ
    have hM_lt_B : (M : ℝ) < (n : ℝ) ^ (0.1 : ℝ) / 3 := by
      have hsq : ((n : ℝ) ^ (0.05 : ℝ)) ^ 2 = (n : ℝ) ^ (0.1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      nlinarith only [hn10, hsq, hM_le]
    have hkΔ_m0 : k + Δ < m₀ := by
      have : (k : ℝ) + (Δ : ℝ) < (m₀ : ℝ) := by
        linarith only [hkβ', hB1_eq, hB1, hM_lt_B, hΔ_le_M]
      exact_mod_cast this
    have hkΔ_α1 : k + Δ < α₁ := by
      have : (k : ℝ) + (Δ : ℝ) < (α₁ : ℝ) := by
        linarith only [hkβ', hB2_eq, hB2, hM_lt_B, hΔ_le_M]
      exact_mod_cast this
    have hid1 : (m₀.choose (k + Δ + 1) : ℝ) * ((k + Δ + 1 : ℕ) : ℝ) =
        (m₀.choose (k + Δ) : ℝ) * ((m₀ - (k + Δ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m₀ (k + Δ)
    have hid2 : (m₁.choose (α₁ - (k + Δ)) : ℝ) * ((α₁ - (k + Δ) : ℕ) : ℝ) =
        (m₁.choose (α₁ - (k + Δ + 1)) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ) := by
      have h := Nat.choose_succ_right_eq m₁ (α₁ - (k + Δ + 1))
      have heq1 : α₁ - (k + Δ + 1) + 1 = α₁ - (k + Δ) := by omega
      rw [heq1] at h
      exact_mod_cast h
    have hprod : N (Δ + 1) * (((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ)) =
        N Δ * (((m₀ - (k + Δ) : ℕ) : ℝ) * ((α₁ - (k + Δ) : ℕ) : ℝ)) := by
      dsimp [N]
      calc (m₀.choose (k + (Δ + 1)) : ℝ) * (m₁.choose (α₁ - (k + (Δ + 1))) : ℝ) *
              (((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ))
          = ((m₀.choose (k + Δ + 1) : ℝ) * ((k + Δ + 1 : ℕ) : ℝ)) *
            ((m₁.choose (α₁ - (k + Δ + 1)) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ)) := by
            rw [show k + (Δ + 1) = k + Δ + 1 by omega]; ring
        _ = ((m₀.choose (k + Δ) : ℝ) * ((m₀ - (k + Δ) : ℕ) : ℝ)) *
            ((m₁.choose (α₁ - (k + Δ)) : ℝ) * ((α₁ - (k + Δ) : ℕ) : ℝ)) := by
            rw [hid1, ← hid2]
        _ = (m₀.choose (k + Δ) : ℝ) * (m₁.choose (α₁ - (k + Δ)) : ℝ) *
            (((m₀ - (k + Δ) : ℕ) : ℝ) * ((α₁ - (k + Δ) : ℕ) : ℝ)) := by ring
    have hcast1 : ((m₀ - (k + Δ) : ℕ) : ℝ) = (m₀ : ℝ) - (k : ℝ) - (Δ : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast2 : ((α₁ - (k + Δ) : ℕ) : ℝ) = (α₁ : ℝ) - (k : ℝ) - (Δ : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast3 : ((k + Δ + 1 : ℕ) : ℝ) = (k : ℝ) + (Δ : ℝ) + 1 := by push_cast; ring
    have hcast4 : ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ) =
      (m₁ : ℝ) - (α₁ : ℝ) + (k : ℝ) + (Δ : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hden_pos : 0 < ((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ) := by
      rw [hcast3, hcast4]
      have hm1k : (0 : ℝ) ≤ (m₁ : ℝ) - (α₁ : ℝ) + (k : ℝ) := by
        have : ((α₁ - k : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hkm1
        rw [Nat.cast_sub hk] at this; linarith
      positivity
    have hnum_ge : B₁ * (1 - x) * (B₂ * (1 - x)) ≤
        ((m₀ - (k + Δ) : ℕ) : ℝ) * ((α₁ - (k + Δ) : ℕ) : ℝ) := by
      rw [hcast1, hcast2]
      have hxB1 : (M : ℝ) ≤ B₁ * x := by
        dsimp [x]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (n : ℝ) ^ (0.1 : ℝ) ≤ 3 * B₁ := by linarith only [hB1]
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) M]
      have hxB2 : (M : ℝ) ≤ B₂ * x := by
        dsimp [x]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (n : ℝ) ^ (0.1 : ℝ) ≤ 3 * B₂ := by linarith only [hB2]
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) M]
      have h1 : B₁ * (1 - x) ≤ (m₀ : ℝ) - (k : ℝ) - (Δ : ℝ) := by
        linarith only [hkβ', hB1_eq, hxB1, hΔ_le_M]
      have h2 : B₂ * (1 - x) ≤ (α₁ : ℝ) - (k : ℝ) - (Δ : ℝ) := by
        linarith only [hkβ', hB2_eq, hxB2, hΔ_le_M]
      have h1_nn : 0 ≤ B₁ * (1 - x) := by nlinarith only [hB1, hn10_sq, hx_small]
      have h2_nn : 0 ≤ B₂ * (1 - x) := by nlinarith only [hB2, hn10_sq, hx_small]
      nlinarith only [h1, h2, h1_nn, h2_nn]
    have hden_le : ((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ) ≤
        B₃ * (1 + x) * (B₄ * (1 + x)) := by
      rw [hcast3, hcast4]
      have hxB3 : (M : ℝ) ≤ B₃ * x := by
        dsimp [x]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (n : ℝ) ^ (0.1 : ℝ) ≤ 3 * B₃ := by linarith only [hB3]
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) M]
      have hxB4 : (M : ℝ) ≤ B₄ * x := by
        dsimp [x]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (n : ℝ) ^ (0.1 : ℝ) ≤ 3 * B₄ := by linarith only [hB4]
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) M]
      have hB3_eq : β = B₃ := rfl
      have h3 : (k : ℝ) + (Δ : ℝ) + 1 ≤ B₃ * (1 + x) := by
        linarith only [hkβ', hB3_eq, hxB3, hΔ_le_M]
      have h4 : (m₁ : ℝ) - (α₁ : ℝ) + (k : ℝ) + (Δ : ℝ) + 1 ≤ B₄ * (1 + x) := by
        linarith only [hkβ', hB4_eq, hxB4, hΔ_le_M]
      have h3_nn : 0 ≤ (k : ℝ) + (Δ : ℝ) + 1 := by positivity
      have h4_nn : 0 ≤ (m₁ : ℝ) - (α₁ : ℝ) + (k : ℝ) + (Δ : ℝ) + 1 := by
        have : ((α₁ - k : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hkm1
        rw [Nat.cast_sub hk] at this
        linarith only [this, Nat.cast_nonneg (α := ℝ) Δ]
      nlinarith only [h3, h4, h3_nn, h4_nn]
    have hBB : B₁ * B₂ = B₃ * B₄ := by dsimp [B₁, B₂, B₃, B₄]; ring
    have hratio_poly : (1 - 4 * x) * (1 + x) ^ 2 ≤ (1 - x) ^ 2 := by
      nlinarith only [hx_nonneg, hx_small, sq_nonneg x]
    have hN_nn : 0 ≤ N Δ := by dsimp [N]; positivity
    have hB34_pos : 0 < B₃ * B₄ := by nlinarith only [hB3, hB4, hn10_sq]
    have hkey : (1 - 4 * x) * (((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ)) ≤
        ((m₀ - (k + Δ) : ℕ) : ℝ) * ((α₁ - (k + Δ) : ℕ) : ℝ) := by
      calc (1 - 4 * x) * (((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ))
          ≤ (1 - 4 * x) * (B₃ * (1 + x) * (B₄ * (1 + x))) :=
            mul_le_mul_of_nonneg_left hden_le (by linarith)
        _ = B₃ * B₄ * ((1 - 4 * x) * (1 + x) ^ 2) := by ring
        _ ≤ B₃ * B₄ * (1 - x) ^ 2 := by gcongr
        _ = B₁ * (1 - x) * (B₂ * (1 - x)) := by rw [← hBB]; ring
        _ ≤ ((m₀ - (k + Δ) : ℕ) : ℝ) * ((α₁ - (k + Δ) : ℕ) : ℝ) := hnum_ge
    have hmul_N : (1 - 4 * x) * N Δ * (((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ +
      1)) : ℕ) : ℝ)) ≤
        N (Δ + 1) * (((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ)) := by
      rw [hprod]
      calc (1 - 4 * x) * N Δ * (((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ + 1)) : ℕ) : ℝ))
          = N Δ * ((1 - 4 * x) * (((k + Δ + 1 : ℕ) : ℝ) * ((m₁ - (α₁ - (k + Δ +
            1)) : ℕ) : ℝ))) := by ring
        _ ≤ N Δ * (((m₀ - (k + Δ) : ℕ) : ℝ) * ((α₁ - (k + Δ) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hkey hN_nn
    exact le_of_mul_le_mul_right hmul_N hden_pos
  -- By induction, `N Δ ≥ (1/2) * N 0` for all `Δ ≤ M`.
  have hhalf : ∀ Δ : ℕ, Δ ≤ M → (1 / 2 : ℝ) * N 0 ≤ N Δ := by
    have hpow_ge : ∀ Δ : ℕ, Δ ≤ M → (1 - 4 * x) ^ Δ * N 0 ≤ N Δ := by
      intro Δ hΔ
      induction Δ with
      | zero => simp
      | succ Δ ih =>
          calc (1 - 4 * x) ^ (Δ + 1) * N 0
              = (1 - 4 * x) * ((1 - 4 * x) ^ Δ * N 0) := by ring
            _ ≤ (1 - 4 * x) * N Δ := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
            _ ≤ N (Δ + 1) := hstep Δ (by omega)
    intro Δ hΔ
    have hbern : (1 / 2 : ℝ) ≤ (1 - 4 * x) ^ Δ := by
      have h1 : 1 - (Δ : ℝ) * (4 * x) ≤ (1 - 4 * x) ^ Δ := by
        rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]
        exact one_add_mul_le_pow (by linarith only [hx_small]) Δ
      have h2 : (Δ : ℝ) * (4 * x) ≤ 1 / 2 := by
        have hΔM : (Δ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hΔ
        have hMx : (M : ℝ) * (4 * x) = 12 * (M : ℝ) ^ 2 / (n : ℝ) ^ (0.1 : ℝ) := by
          dsimp [x]; ring
        have hsq : ((n : ℝ) ^ (0.05 : ℝ)) ^ 2 = (n : ℝ) ^ (0.1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hM2 : 12 * (M : ℝ) ^ 2 / (n : ℝ) ^ (0.1 : ℝ) ≤ 12 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), ← hsq]
          nlinarith only [hM_le, hn05_pos]
        have : (Δ : ℝ) * (4 * x) ≤ (M : ℝ) * (4 * x) := by gcongr
        linarith only [this, hMx, hM2]
      linarith only [h1, h2]
    have hN0_nn : 0 ≤ N 0 := by dsimp [N]; positivity
    exact (mul_le_mul_of_nonneg_right hbern hN0_nn).trans (hpow_ge Δ hΔ)
  -- Sum over `Δ ∈ range (M + 1)` and compare with Vandermonde `∑_{j} C(m₀, j) C(m₁, α₁ - j) =
  -- C(m₀+m₁, α₁)`.
  have hvand : ∑ Δ ∈ range (M + 1), N Δ ≤ (((α₀ + α₁).choose α₁ : ℕ) : ℝ) := by
    have hnat : ∑ Δ ∈ range (M + 1), m₀.choose (k + Δ) * m₁.choose (α₁ - (k + Δ)) ≤
        (α₀ + α₁).choose α₁ := by
      rw [← hsum, Nat.add_choose_eq]
      -- Embed `Δ ↦ (k + Δ, α₁ - (k + Δ))` into `antidiagonal α₁`.
      have hsub : (range (M + 1)).image (fun Δ => (k + Δ, α₁ - (k + Δ))) ⊆
          antidiagonal α₁ := by
        intro p hp
        rcases mem_image.1 hp with ⟨Δ, hΔ, rfl⟩
        rw [mem_antidiagonal]
        have hΔM : Δ ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hΔ)
        have hkM : (k : ℝ) + (M : ℝ) ≤ (α₁ : ℝ) := by
          have hM_lt : (M : ℝ) < (n : ℝ) ^ (0.1 : ℝ) / 3 := by
            have hsq : ((n : ℝ) ^ (0.05 : ℝ)) ^ 2 = (n : ℝ) ^ (0.1 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            nlinarith only [hn10, hsq, hM_le]
          linarith only [hkβ', hB2_eq, hB2, hM_lt]
        have : k + Δ ≤ α₁ := by
          have hR : (k : ℝ) + (Δ : ℝ) ≤ (α₁ : ℝ) := by
            linarith only [hkM, (show (Δ : ℝ) ≤ (M : ℝ) by exact_mod_cast hΔM)]
          exact_mod_cast hR
        omega
      have hinj : Set.InjOn (fun Δ : ℕ => (k + Δ, α₁ - (k + Δ))) (range (M + 1)) := by
        intro a _ b _ heq
        have hfst : k + a = k + b := congrArg Prod.fst heq
        omega
      calc ∑ Δ ∈ range (M + 1), m₀.choose (k + Δ) * m₁.choose (α₁ - (k + Δ))
          = ∑ p ∈ (range (M + 1)).image (fun Δ => (k + Δ, α₁ - (k + Δ))),
              m₀.choose p.1 * m₁.choose p.2 :=
              (sum_image (f := fun p : ℕ × ℕ => m₀.choose p.1 * m₁.choose p.2) hinj).symm
        _ ≤ ∑ p ∈ antidiagonal α₁, m₀.choose p.1 * m₁.choose p.2 :=
            sum_le_sum_of_subset hsub
    dsimp only [N]
    exact_mod_cast hnat
  have hsum_ge : ((M + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * N 0) ≤ ∑ Δ ∈ range (M + 1), N Δ := by
    calc ((M + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * N 0)
        = ∑ _Δ ∈ range (M + 1), ((1 / 2 : ℝ) * N 0) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ Δ ∈ range (M + 1), N Δ :=
          sum_le_sum fun Δ hΔ => hhalf Δ (Nat.lt_succ_iff.1 (mem_range.1 hΔ))
  have hchoose_pos : (0 : ℝ) < (((α₀ + α₁).choose α₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show α₁ ≤ α₀ + α₁ by omega)
  rw [div_le_iff₀ hchoose_pos]
  have hN0_eq : N 0 = (m₀.choose k : ℝ) * (m₁.choose (α₁ - k) : ℝ) := by simp [N]
  rw [← hN0_eq]
  have h1 : ((n : ℝ) ^ (0.05 : ℝ) / 20) * N 0 ≤ (((α₀ + α₁).choose α₁ : ℕ) : ℝ) := by
    have hN0_nn : 0 ≤ N 0 := by dsimp [N]; positivity
    calc ((n : ℝ) ^ (0.05 : ℝ) / 20) * N 0
        = ((n : ℝ) ^ (0.05 : ℝ) / 10) * ((1 / 2 : ℝ) * N 0) := by ring
      _ ≤ ((M + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * N 0) := by gcongr
      _ ≤ ∑ Δ ∈ range (M + 1), N Δ := hsum_ge
      _ ≤ (((α₀ + α₁).choose α₁ : ℕ) : ℝ) := hvand
  calc N 0 = (20 / (n : ℝ) ^ (0.05 : ℝ)) * (((n : ℝ) ^ (0.05 : ℝ) / 20) * N 0) := by field_simp
    _ ≤ (20 / (n : ℝ) ^ (0.05 : ℝ)) * (((α₀ + α₁).choose α₁ : ℕ) : ℝ) := by gcongr

/-- **Claim 13 (`claim:simple1`)**: Hypergeometric point-mass bound
`C(m₀, k) C(m₁, α₁ - k) / C(α₀ + α₁, α₁) ≤
  20 / n^{0.05}` (`sections/Boolean-lower-bound.tex:1265-1267`). -/
theorem hypergeom_point_mass_le {n m₀ m₁ α₀ α₁ k : ℕ}
    (hn10 : (10 : ℝ) ≤ (n : ℝ) ^ (0.05 : ℝ))
    (hsum : m₀ + m₁ = α₀ + α₁)
    (hα : α₀ + α₁ ≤ n)
    (hm₀ : (n : ℝ) ^ (0.2 : ℝ) ≤ (m₀ : ℝ))
    (hm₁ : (n : ℝ) ^ (0.2 : ℝ) ≤ (m₁ : ℝ))
    (hα₀ : (n : ℝ) ^ (0.9 : ℝ) / 3 ≤ (α₀ : ℝ))
    (hα₁ : (n : ℝ) ^ (0.9 : ℝ) / 3 ≤ (α₁ : ℝ))
    (hk : k ≤ α₁) :
    ((m₀.choose k : ℝ) * (m₁.choose (α₁ - k) : ℝ)) / (((α₀ + α₁).choose α₁ : ℕ) : ℝ) ≤
      20 / (n : ℝ) ^ (0.05 : ℝ) := by
  by_cases hle : (k : ℝ) ≤ (α₁ : ℝ) * (m₀ : ℝ) / ((α₀ + α₁ : ℕ) : ℝ)
  · exact hypergeom_point_mass_le_of_le hn10 hsum hα hm₀ hm₁ hα₀ hα₁ hk hle
  · -- Symmetric case `k > α₁ * m₀ / α`: swap `(m₀, m₁, k) ↦ (m₁, m₀, α₁ - k)`.
    have hn_pos : (0 : ℝ) < (n : ℝ) := pos_of_rpow_ge (by norm_num) (by norm_num) hn10
    have h09 : (0 : ℝ) < (n : ℝ) ^ (0.9 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hα_pos : (0 : ℝ) < ((α₀ + α₁ : ℕ) : ℝ) := by
      push_cast; linarith only [hα₀, hα₁, h09]
    have hsumR : (m₀ : ℝ) + (m₁ : ℝ) = ((α₀ + α₁ : ℕ) : ℝ) := by exact_mod_cast hsum
    have hk' : ((α₁ - k : ℕ) : ℝ) ≤ (α₁ : ℝ) * (m₁ : ℝ) / ((α₀ + α₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]
      have hgt : (α₁ : ℝ) * (m₀ : ℝ) / ((α₀ + α₁ : ℕ) : ℝ) < (k : ℝ) := not_le.1 hle
      have heq : (α₁ : ℝ) - (α₁ : ℝ) * (m₀ : ℝ) / ((α₀ + α₁ : ℕ) : ℝ) =
          (α₁ : ℝ) * (m₁ : ℝ) / ((α₀ + α₁ : ℕ) : ℝ) := by
        have : (m₁ : ℝ) = ((α₀ + α₁ : ℕ) : ℝ) - (m₀ : ℝ) := by linarith only [hsumR]
        rw [this]; field_simp [hα_pos.ne']
      linarith only [hgt, heq]
    have hsym := hypergeom_point_mass_le_of_le hn10 (by omega : m₁ + m₀ = α₀ + α₁) hα
      hm₁ hm₀ hα₀ hα₁ (Nat.sub_le α₁ k) hk'
    have hsub : α₁ - (α₁ - k) = k := by omega
    rw [hsub, mul_comm] at hsym
    exact hsym

/-! ### Auxiliary Case-2 Binomial Ratio Lemma -/

/-- Exact ratio bound for Case 2 of Lemma 12: when `κ₀, |S₀|-κ₀, κ₁, |S₁|-κ₁, l₀, |T₀|-l₀,
l₁, |T₁|-l₁` match their expectations `E_i ≥ n^{0.9}/2` within `± n^{0.51}` and the 4 numerator
expectations equal the 4 denominator expectations, all `Z(Δ)` for `|Δ| ≤ ⌊n^{0.35}⌋₊` satisfy
`(1/2) Z(0) ≤ Z(Δ) ≤ 2 Z(0)`. -/
theorem case2_binomial_window_bound {n : ℕ}
    (hn : (n : ℝ) ^ (0.39 : ℝ) ≥ 128)
    (hn51 : (n : ℝ) ^ (0.35 : ℝ) + 1 ≤ (n : ℝ) ^ (0.51 : ℝ))
    (hn04 : (128 : ℝ) * (n : ℝ) ^ (0.35 : ℝ) ≤ (n : ℝ) ^ (0.39 : ℝ))
    (s0 s1 t0 t1 κ0 κ1 l0 l1 : ℕ)
    (hκ0 : κ0 ≤ s0) (hκ1 : κ1 ≤ s1) (hl0 : l0 ≤ t0) (hl1 : l1 ≤ t1)
    (Es0_0 Es0_1 Es1_0 Es1_1 Et0_0 Et0_1 Et1_0 Et1_1 : ℝ)
    (hE_ge : ∀ E ∈ ({Es0_0, Es0_1, Es1_0, Es1_1, Et0_0, Et0_1, Et1_0, Et1_1} : Finset ℝ),
      (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ E)
    (hprod_eq : Es0_0 * Es1_1 * Et0_1 * Et1_0 = Es0_1 * Es1_0 * Et0_0 * Et1_1)
    (hκ0_err : |(κ0 : ℝ) - Es0_1| ≤ (n : ℝ) ^ (0.51 : ℝ))
    (hs0_err : |((s0 - κ0 : ℕ) : ℝ) - Es0_0| ≤ (n : ℝ) ^ (0.51 : ℝ))
    (hκ1_err : |(κ1 : ℝ) - Es1_1| ≤ (n : ℝ) ^ (0.51 : ℝ))
    (hs1_err : |((s1 - κ1 : ℕ) : ℝ) - Es1_0| ≤ (n : ℝ) ^ (0.51 : ℝ))
    (hl0_err : |(l0 : ℝ) - Et0_1| ≤ (n : ℝ) ^ (0.51 : ℝ))
    (ht0_err : |((t0 - l0 : ℕ) : ℝ) - Et0_0| ≤ (n : ℝ) ^ (0.51 : ℝ))
    (hl1_err : |(l1 : ℝ) - Et1_1| ≤ (n : ℝ) ^ (0.51 : ℝ))
    (ht1_err : |((t1 - l1 : ℕ) : ℝ) - Et1_0| ≤ (n : ℝ) ^ (0.51 : ℝ)) :
    let M : ℕ := ⌊(n : ℝ) ^ (0.35 : ℝ)⌋₊
    let Z (Δ : ℤ) : ℝ :=
      if 0 ≤ (κ0 : ℤ) + Δ ∧ (κ0 : ℤ) + Δ ≤ s0 ∧
         0 ≤ (κ1 : ℤ) - Δ ∧ (κ1 : ℤ) - Δ ≤ s1 ∧
         0 ≤ (l0 : ℤ) - Δ ∧ (l0 : ℤ) - Δ ≤ t0 ∧
         0 ≤ (l1 : ℤ) + Δ ∧ (l1 : ℤ) + Δ ≤ t1 then
        (s0.choose ((κ0 : ℤ) + Δ).toNat : ℝ) * (s1.choose ((κ1 : ℤ) - Δ).toNat : ℝ) *
        (t0.choose ((l0 : ℤ) - Δ).toNat : ℝ) * (t1.choose ((l1 : ℤ) + Δ).toNat : ℝ)
      else 0
    ∀ Δ : ℤ, |Δ| ≤ (M : ℤ) → (1 / 2 : ℝ) * Z 0 ≤ Z Δ ∧ Z Δ ≤ 2 * Z 0 := by
  intro M Z
  have hn_pos : (0 : ℝ) < (n : ℝ) := pos_of_rpow_ge (by norm_num) (by norm_num) hn
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (0.35 : ℝ) := Nat.floor_le (by positivity)
  have hE1 : (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ Es0_0 := hE_ge _ (by simp)
  have hE2 : (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ Es0_1 := hE_ge _ (by simp)
  have hE3 : (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ Es1_0 := hE_ge _ (by simp)
  have hE4 : (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ Es1_1 := hE_ge _ (by simp)
  have hE5 : (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ Et0_0 := hE_ge _ (by simp)
  have hE6 : (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ Et0_1 := hE_ge _ (by simp)
  have hE7 : (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ Et1_0 := hE_ge _ (by simp)
  have hE8 : (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ Et1_1 := hE_ge _ (by simp)
  let ε : ℝ := 4 / (n : ℝ) ^ (0.39 : ℝ)
  have hε_nn : 0 ≤ ε := by positivity
  have hε_small : ε ≤ 1 / 32 := by
    dsimp [ε]; rw [div_le_iff₀ (by positivity)]; linarith only [hn]
  have h2n51 : ∀ E : ℝ, (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ E → 2 * (n : ℝ) ^ (0.51 : ℝ) ≤ E * ε := by
    intro E hE
    dsimp [ε]
    have hpow : (n : ℝ) ^ (0.9 : ℝ) / (n : ℝ) ^ (0.39 : ℝ) = (n : ℝ) ^ (0.51 : ℝ) := by
      rw [← Real.rpow_sub hn_pos]; norm_num
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have : 2 * (n : ℝ) ^ (0.51 : ℝ) * (n : ℝ) ^ (0.39 : ℝ) = 2 * (n : ℝ) ^ (0.9 : ℝ) := by
      rw [← hpow]; field_simp
    linarith only [hE, this]
  have h2n51_lt : 2 * (n : ℝ) ^ (0.51 : ℝ) < (n : ℝ) ^ (0.9 : ℝ) / 2 := by
    have h1 := h2n51 ((n : ℝ) ^ (0.9 : ℝ) / 2) le_rfl
    have hpos : 0 < (n : ℝ) ^ (0.9 : ℝ) / 2 := by positivity
    nlinarith only [h1, hpos, hε_small]
  -- Every `|Δ| ≤ M` satisfies the validity condition of `Z Δ`.
  have hvalid : ∀ Δ : ℤ, |Δ| ≤ (M : ℤ) →
      0 ≤ (κ0 : ℤ) + Δ ∧ (κ0 : ℤ) + Δ ≤ s0 ∧ 0 ≤ (κ1 : ℤ) - Δ ∧ (κ1 : ℤ) - Δ ≤ s1 ∧
      0 ≤ (l0 : ℤ) - Δ ∧ (l0 : ℤ) - Δ ≤ t0 ∧ 0 ≤ (l1 : ℤ) + Δ ∧ (l1 : ℤ) + Δ ≤ t1 := by
    intro Δ hΔ
    have hΔR : |(Δ : ℝ)| ≤ (n : ℝ) ^ (0.35 : ℝ) := by
      have : |(Δ : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hΔ
      exact this.trans hM_le
    have hΔlo : -((n : ℝ) ^ (0.35 : ℝ)) ≤ (Δ : ℝ) := (abs_le.1 hΔR).1
    have hΔhi : (Δ : ℝ) ≤ (n : ℝ) ^ (0.35 : ℝ) := (abs_le.1 hΔR).2
    have hcast (a b : ℕ) (hab : a ≤ b) : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
    have h1 : (0 : ℝ) ≤ (κ0 : ℝ) + (Δ : ℝ) := by
      linarith only [(abs_le.1 hκ0_err).1, hE2, h2n51_lt, hΔlo, hn51]
    have h2 : (κ0 : ℝ) + (Δ : ℝ) ≤ (s0 : ℝ) := by
      have := (abs_le.1 hs0_err).1; rw [hcast _ _ hκ0] at this
      linarith only [this, hE1, h2n51_lt, hΔhi, hn51]
    have h3 : (0 : ℝ) ≤ (κ1 : ℝ) - (Δ : ℝ) := by
      linarith only [(abs_le.1 hκ1_err).1, hE4, h2n51_lt, hΔhi, hn51]
    have h4 : (κ1 : ℝ) - (Δ : ℝ) ≤ (s1 : ℝ) := by
      have := (abs_le.1 hs1_err).1; rw [hcast _ _ hκ1] at this
      linarith only [this, hE3, h2n51_lt, hΔlo, hn51]
    have h5 : (0 : ℝ) ≤ (l0 : ℝ) - (Δ : ℝ) := by
      linarith only [(abs_le.1 hl0_err).1, hE6, h2n51_lt, hΔhi, hn51]
    have h6 : (l0 : ℝ) - (Δ : ℝ) ≤ (t0 : ℝ) := by
      have := (abs_le.1 ht0_err).1; rw [hcast _ _ hl0] at this
      linarith only [this, hE5, h2n51_lt, hΔlo, hn51]
    have h7 : (0 : ℝ) ≤ (l1 : ℝ) + (Δ : ℝ) := by
      linarith only [(abs_le.1 hl1_err).1, hE8, h2n51_lt, hΔlo, hn51]
    have h8 : (l1 : ℝ) + (Δ : ℝ) ≤ (t1 : ℝ) := by
      have := (abs_le.1 ht1_err).1; rw [hcast _ _ hl1] at this
      linarith only [this, hE7, h2n51_lt, hΔhi, hn51]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4,
      by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8⟩
  -- For any `Δ` with `-M ≤ Δ < M`, BOTH `Z(Δ+1) ≥ (1 - 16 ε) Z(Δ)` and `Z(Δ) ≥ (1 - 16 ε) Z(Δ+1)`.
  have hstep_both : ∀ Δ : ℤ, -(M : ℤ) ≤ Δ → Δ < (M : ℤ) →
      (1 - 16 * ε) * Z Δ ≤ Z (Δ + 1) ∧ (1 - 16 * ε) * Z (Δ + 1) ≤ Z Δ := by
    intro Δ hlo hhi
    have hv1 := hvalid Δ (abs_le.2 ⟨hlo, hhi.le⟩)
    have hv2 := hvalid (Δ + 1) (abs_le.2 ⟨by omega, by omega⟩)
    let a0 := ((κ0 : ℤ) + Δ).toNat
    let a1 := ((κ1 : ℤ) - (Δ + 1)).toNat
    let b0 := ((l0 : ℤ) - (Δ + 1)).toNat
    let b1 := ((l1 : ℤ) + Δ).toNat
    have ha0 : a0 + 1 = ((κ0 : ℤ) + (Δ + 1)).toNat := by omega
    have ha1 : a1 + 1 = ((κ1 : ℤ) - Δ).toNat := by omega
    have hb0 : b0 + 1 = ((l0 : ℤ) - Δ).toNat := by omega
    have hb1 : b1 + 1 = ((l1 : ℤ) + (Δ + 1)).toNat := by omega
    -- Product identity `Z(Δ+1) * D = Z(Δ) * U`.
    let U : ℝ := ((s0 - a0 : ℕ) : ℝ) * ((a1 + 1 : ℕ) : ℝ) * ((b0 + 1 : ℕ) : ℝ) * ((t1 - b1 : ℕ) : ℝ)
    let D : ℝ := ((a0 + 1 : ℕ) : ℝ) * ((s1 - a1 : ℕ) : ℝ) * ((t0 - b0 : ℕ) : ℝ) * ((b1 + 1 : ℕ) : ℝ)
    have hZ_eq : Z (Δ + 1) * D = Z Δ * U := by
      simp only [Z, hv1, hv2, and_self, ↓reduceIte]
      have h1 : (s0.choose (a0 + 1) : ℝ) * ((a0 + 1 : ℕ) : ℝ) =
        (s0.choose a0 : ℝ) * ((s0 - a0 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq s0 a0
      have h2 : (s1.choose (a1 + 1) : ℝ) * ((a1 + 1 : ℕ) : ℝ) =
        (s1.choose a1 : ℝ) * ((s1 - a1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq s1 a1
      have h3 : (t0.choose (b0 + 1) : ℝ) * ((b0 + 1 : ℕ) : ℝ) =
        (t0.choose b0 : ℝ) * ((t0 - b0 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq t0 b0
      have h4 : (t1.choose (b1 + 1) : ℝ) * ((b1 + 1 : ℕ) : ℝ) =
        (t1.choose b1 : ℝ) * ((t1 - b1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq t1 b1
      rw [← ha0, ← ha1, ← hb0, ← hb1]
      dsimp only [U, D]
      calc (s0.choose (a0 + 1) : ℝ) * (s1.choose a1 : ℝ) * (t0.choose b0 : ℝ) * (t1.choose (b1 +
        1) : ℝ) *
              (((a0 + 1 : ℕ) : ℝ) * ((s1 - a1 : ℕ) : ℝ) * ((t0 - b0 : ℕ) : ℝ) * ((b1 + 1 : ℕ) : ℝ))
          = ((s0.choose (a0 + 1) : ℝ) * ((a0 + 1 : ℕ) : ℝ)) *
            ((s1.choose a1 : ℝ) * ((s1 - a1 : ℕ) : ℝ)) *
            ((t0.choose b0 : ℝ) * ((t0 - b0 : ℕ) : ℝ)) *
            ((t1.choose (b1 + 1) : ℝ) * ((b1 + 1 : ℕ) : ℝ)) := by ring
        _ = ((s0.choose a0 : ℝ) * ((s0 - a0 : ℕ) : ℝ)) *
            ((s1.choose (a1 + 1) : ℝ) * ((a1 + 1 : ℕ) : ℝ)) *
            ((t0.choose (b0 + 1) : ℝ) * ((b0 + 1 : ℕ) : ℝ)) *
            ((t1.choose b1 : ℝ) * ((t1 - b1 : ℕ) : ℝ)) := by rw [h1, ← h2, ← h3, h4]
        _ = (s0.choose a0 : ℝ) * (s1.choose (a1 + 1) : ℝ) * (t0.choose (b0 +
          1) : ℝ) * (t1.choose b1 : ℝ) *
            (((s0 - a0 : ℕ) : ℝ) * ((a1 + 1 : ℕ) : ℝ) * ((b0 +
              1 : ℕ) : ℝ) * ((t1 - b1 : ℕ) : ℝ)) := by ring
    -- Every factor of `U` and `D` lies in `[E_i (1 - ε), E_i (1 + ε)]`.
    have hΔR : |(Δ : ℝ)| ≤ (n : ℝ) ^ (0.35 : ℝ) := by
      have : |(Δ : ℝ)| ≤ (M : ℝ) := by exact_mod_cast abs_le.2 ⟨hlo, hhi.le⟩
      exact this.trans hM_le
    have hΔ1R : |((Δ + 1 : ℤ) : ℝ)| ≤ (n : ℝ) ^ (0.35 : ℝ) := by
      have : |((Δ + 1 : ℤ) : ℝ)| ≤ (M : ℝ) := by exact_mod_cast abs_le.2 ⟨by omega, by omega⟩
      exact this.trans hM_le
    have hfac : ∀ (val E : ℝ), (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ E →
        |val - E| ≤ 2 * (n : ℝ) ^ (0.51 : ℝ) → E * (1 - ε) ≤ val ∧ val ≤ E * (1 + ε) := by
      intro val E hE hve
      have h := h2n51 E hE
      constructor <;> linarith only [h, (abs_le.1 hve).1, (abs_le.1 hve).2]
    have h_u1 : Es0_0 * (1 - ε) ≤ ((s0 - a0 : ℕ) : ℝ) ∧ ((s0 - a0 : ℕ) : ℝ) ≤ Es0_0 * (1 + ε) := by
      refine hfac _ _ hE1 ?_
      have heq : ((s0 - a0 : ℕ) : ℝ) = ((s0 - κ0 : ℕ) : ℝ) - (Δ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hκ0]
        have ha : (a0 : ℝ) = (κ0 : ℝ) + (Δ : ℝ) := by
          have : (a0 : ℤ) = (κ0 : ℤ) + Δ := Int.toNat_of_nonneg hv1.1
          exact_mod_cast this
        linarith only [ha]
      rw [heq]
      have := abs_sub_le (((s0 - κ0 : ℕ) : ℝ) - (Δ : ℝ)) ((s0 - κ0 : ℕ) : ℝ) Es0_0
      have h1 : |(((s0 - κ0 : ℕ) : ℝ) - (Δ : ℝ)) - ((s0 - κ0 : ℕ) : ℝ)| = |(Δ : ℝ)| := by
        rw [show (((s0 - κ0 : ℕ) : ℝ) - (Δ : ℝ)) - ((s0 - κ0 : ℕ) : ℝ) = -(Δ : ℝ) by ring, abs_neg]
      linarith only [this, h1, hΔR, hs0_err, hn51]
    have h_u2 : Es1_1 * (1 - ε) ≤ ((a1 + 1 : ℕ) : ℝ) ∧ ((a1 + 1 : ℕ) : ℝ) ≤ Es1_1 * (1 + ε) := by
      refine hfac _ _ hE4 ?_
      have heq : ((a1 + 1 : ℕ) : ℝ) = (κ1 : ℝ) - (Δ : ℝ) := by
        rw [ha1]; exact_mod_cast Int.toNat_of_nonneg hv1.2.2.1
      rw [heq]
      have := abs_sub_le ((κ1 : ℝ) - (Δ : ℝ)) (κ1 : ℝ) Es1_1
      have h1 : |((κ1 : ℝ) - (Δ : ℝ)) - (κ1 : ℝ)| = |(Δ : ℝ)| := by
        rw [show ((κ1 : ℝ) - (Δ : ℝ)) - (κ1 : ℝ) = -(Δ : ℝ) by ring, abs_neg]
      linarith only [this, h1, hΔR, hκ1_err, hn51]
    have h_u3 : Et0_1 * (1 - ε) ≤ ((b0 + 1 : ℕ) : ℝ) ∧ ((b0 + 1 : ℕ) : ℝ) ≤ Et0_1 * (1 + ε) := by
      refine hfac _ _ hE6 ?_
      have heq : ((b0 + 1 : ℕ) : ℝ) = (l0 : ℝ) - (Δ : ℝ) := by
        rw [hb0]; exact_mod_cast Int.toNat_of_nonneg hv1.2.2.2.2.1
      rw [heq]
      have := abs_sub_le ((l0 : ℝ) - (Δ : ℝ)) (l0 : ℝ) Et0_1
      have h1 : |((l0 : ℝ) - (Δ : ℝ)) - (l0 : ℝ)| = |(Δ : ℝ)| := by
        rw [show ((l0 : ℝ) - (Δ : ℝ)) - (l0 : ℝ) = -(Δ : ℝ) by ring, abs_neg]
      linarith only [this, h1, hΔR, hl0_err, hn51]
    have h_u4 : Et1_0 * (1 - ε) ≤ ((t1 - b1 : ℕ) : ℝ) ∧ ((t1 - b1 : ℕ) : ℝ) ≤ Et1_0 * (1 + ε) := by
      refine hfac _ _ hE7 ?_
      have heq : ((t1 - b1 : ℕ) : ℝ) = ((t1 - l1 : ℕ) : ℝ) - (Δ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hl1]
        have hb : (b1 : ℝ) = (l1 : ℝ) + (Δ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hv1.2.2.2.2.2.2.1
        linarith only [hb]
      rw [heq]
      have := abs_sub_le (((t1 - l1 : ℕ) : ℝ) - (Δ : ℝ)) ((t1 - l1 : ℕ) : ℝ) Et1_0
      have h1 : |(((t1 - l1 : ℕ) : ℝ) - (Δ : ℝ)) - ((t1 - l1 : ℕ) : ℝ)| = |(Δ : ℝ)| := by
        rw [show (((t1 - l1 : ℕ) : ℝ) - (Δ : ℝ)) - ((t1 - l1 : ℕ) : ℝ) = -(Δ : ℝ) by ring, abs_neg]
      linarith only [this, h1, hΔR, ht1_err, hn51]
    have h_d1 : Es0_1 * (1 - ε) ≤ ((a0 + 1 : ℕ) : ℝ) ∧ ((a0 + 1 : ℕ) : ℝ) ≤ Es0_1 * (1 + ε) := by
      refine hfac _ _ hE2 ?_
      have heq : ((a0 + 1 : ℕ) : ℝ) = (κ0 : ℝ) + ((Δ + 1 : ℤ) : ℝ) := by
        rw [ha0]; exact_mod_cast Int.toNat_of_nonneg hv2.1
      rw [heq]
      have := abs_sub_le ((κ0 : ℝ) + ((Δ + 1 : ℤ) : ℝ)) (κ0 : ℝ) Es0_1
      have h1 : |((κ0 : ℝ) + ((Δ + 1 : ℤ) : ℝ)) - (κ0 : ℝ)| = |((Δ + 1 : ℤ) : ℝ)| := by
        rw [show ((κ0 : ℝ) + ((Δ + 1 : ℤ) : ℝ)) - (κ0 : ℝ) = ((Δ + 1 : ℤ) : ℝ) by ring]
      linarith only [this, h1, hΔ1R, hκ0_err, hn51]
    have h_d2 : Es1_0 * (1 - ε) ≤ ((s1 - a1 : ℕ) : ℝ) ∧ ((s1 - a1 : ℕ) : ℝ) ≤ Es1_0 * (1 + ε) := by
      refine hfac _ _ hE3 ?_
      have heq : ((s1 - a1 : ℕ) : ℝ) = ((s1 - κ1 : ℕ) : ℝ) + ((Δ + 1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hκ1]
        have ha : (a1 : ℝ) = (κ1 : ℝ) - ((Δ + 1 : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hv2.2.2.1
        linarith only [ha]
      rw [heq]
      have := abs_sub_le (((s1 - κ1 : ℕ) : ℝ) + ((Δ + 1 : ℤ) : ℝ)) ((s1 - κ1 : ℕ) : ℝ) Es1_0
      have h1 : |(((s1 - κ1 : ℕ) : ℝ) + ((Δ + 1 : ℤ) : ℝ)) - ((s1 - κ1 : ℕ) : ℝ)| =
        |((Δ + 1 : ℤ) : ℝ)| := by
        rw [show (((s1 - κ1 : ℕ) : ℝ) + ((Δ + 1 : ℤ) : ℝ)) - ((s1 - κ1 : ℕ) : ℝ) =
          ((Δ + 1 : ℤ) : ℝ) by ring]
      linarith only [this, h1, hΔ1R, hs1_err, hn51]
    have h_d3 : Et0_0 * (1 - ε) ≤ ((t0 - b0 : ℕ) : ℝ) ∧ ((t0 - b0 : ℕ) : ℝ) ≤ Et0_0 * (1 + ε) := by
      refine hfac _ _ hE5 ?_
      have heq : ((t0 - b0 : ℕ) : ℝ) = ((t0 - l0 : ℕ) : ℝ) + ((Δ + 1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hl0]
        have hb : (b0 : ℝ) = (l0 : ℝ) - ((Δ + 1 : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hv2.2.2.2.2.1
        linarith only [hb]
      rw [heq]
      have := abs_sub_le (((t0 - l0 : ℕ) : ℝ) + ((Δ + 1 : ℤ) : ℝ)) ((t0 - l0 : ℕ) : ℝ) Et0_0
      have h1 : |(((t0 - l0 : ℕ) : ℝ) + ((Δ + 1 : ℤ) : ℝ)) - ((t0 - l0 : ℕ) : ℝ)| =
        |((Δ + 1 : ℤ) : ℝ)| := by
        rw [show (((t0 - l0 : ℕ) : ℝ) + ((Δ + 1 : ℤ) : ℝ)) - ((t0 - l0 : ℕ) : ℝ) =
          ((Δ + 1 : ℤ) : ℝ) by ring]
      linarith only [this, h1, hΔ1R, ht0_err, hn51]
    have h_d4 : Et1_1 * (1 - ε) ≤ ((b1 + 1 : ℕ) : ℝ) ∧ ((b1 + 1 : ℕ) : ℝ) ≤ Et1_1 * (1 + ε) := by
      refine hfac _ _ hE8 ?_
      have heq : ((b1 + 1 : ℕ) : ℝ) = (l1 : ℝ) + ((Δ + 1 : ℤ) : ℝ) := by
        rw [hb1]; exact_mod_cast Int.toNat_of_nonneg hv2.2.2.2.2.2.2.1
      rw [heq]
      have := abs_sub_le ((l1 : ℝ) + ((Δ + 1 : ℤ) : ℝ)) (l1 : ℝ) Et1_1
      have h1 : |((l1 : ℝ) + ((Δ + 1 : ℤ) : ℝ)) - (l1 : ℝ)| = |((Δ + 1 : ℤ) : ℝ)| := by
        rw [show ((l1 : ℝ) + ((Δ + 1 : ℤ) : ℝ)) - (l1 : ℝ) = ((Δ + 1 : ℤ) : ℝ) by ring]
      linarith only [this, h1, hΔ1R, hl1_err, hn51]
    -- Multiply the 4 bounds for `U` and `D`.
    let EP : ℝ := Es0_1 * Es1_0 * Et0_0 * Et1_1
    have h09 : (0 : ℝ) < (n : ℝ) ^ (0.9 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hE1_pos : 0 < Es0_0 := by linarith only [hE1, h09]
    have hE2_pos : 0 < Es0_1 := by linarith only [hE2, h09]
    have hE3_pos : 0 < Es1_0 := by linarith only [hE3, h09]
    have hE4_pos : 0 < Es1_1 := by linarith only [hE4, h09]
    have hE5_pos : 0 < Et0_0 := by linarith only [hE5, h09]
    have hE6_pos : 0 < Et0_1 := by linarith only [hE6, h09]
    have hE7_pos : 0 < Et1_0 := by linarith only [hE7, h09]
    have hE8_pos : 0 < Et1_1 := by linarith only [hE8, h09]
    have h1mε_pos : 0 < 1 - ε := by linarith only [hε_small]
    have h1pε_pos : 0 < 1 + ε := by linarith only [hε_nn]
    have hEP_pos : 0 < EP := by positivity
    have hU_lo : EP * (1 - ε) ^ 4 ≤ U := by
      dsimp [U, EP]; rw [← hprod_eq]
      have h12 : (Es0_0 * (1 - ε)) * (Es1_1 * (1 - ε)) ≤ ((s0 - a0 : ℕ) : ℝ) * ((a1 + 1 : ℕ) : ℝ) :=
        mul_le_mul h_u1.1 h_u2.1 (by positivity) (by positivity)
      have h34 : (Et0_1 * (1 - ε)) * (Et1_0 * (1 - ε)) ≤ ((b0 + 1 : ℕ) : ℝ) * ((t1 - b1 : ℕ) : ℝ) :=
        mul_le_mul h_u3.1 h_u4.1 (by positivity) (by positivity)
      have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith only [h1234, show (Es0_0 * (1 - ε)) * (Es1_1 * (1 - ε)) *
        ((Et0_1 * (1 - ε)) * (Et1_0 * (1 - ε))) =
        Es0_0 * Es1_1 * Et0_1 * Et1_0 * (1 - ε) ^ 4 by ring]
    have hU_hi : U ≤ EP * (1 + ε) ^ 4 := by
      dsimp [U, EP]; rw [← hprod_eq]
      have h12 : ((s0 - a0 : ℕ) : ℝ) * ((a1 + 1 : ℕ) : ℝ) ≤ (Es0_0 * (1 + ε)) * (Es1_1 * (1 + ε)) :=
        mul_le_mul h_u1.2 h_u2.2 (by positivity) (by positivity)
      have h34 : ((b0 + 1 : ℕ) : ℝ) * ((t1 - b1 : ℕ) : ℝ) ≤ (Et0_1 * (1 + ε)) * (Et1_0 * (1 + ε)) :=
        mul_le_mul h_u3.2 h_u4.2 (by positivity) (by positivity)
      have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith only [h1234, show (Es0_0 * (1 + ε)) * (Es1_1 * (1 + ε)) *
        ((Et0_1 * (1 + ε)) * (Et1_0 * (1 + ε))) =
        Es0_0 * Es1_1 * Et0_1 * Et1_0 * (1 + ε) ^ 4 by ring]
    have hD_lo : EP * (1 - ε) ^ 4 ≤ D := by
      dsimp [D, EP]
      have h12 : (Es0_1 * (1 - ε)) * (Es1_0 * (1 - ε)) ≤ ((a0 + 1 : ℕ) : ℝ) * ((s1 - a1 : ℕ) : ℝ) :=
        mul_le_mul h_d1.1 h_d2.1 (by positivity) (by positivity)
      have h34 : (Et0_0 * (1 - ε)) * (Et1_1 * (1 - ε)) ≤ ((t0 - b0 : ℕ) : ℝ) * ((b1 + 1 : ℕ) : ℝ) :=
        mul_le_mul h_d3.1 h_d4.1 (by positivity) (by positivity)
      have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith only [h1234, show (Es0_1 * (1 - ε)) * (Es1_0 * (1 - ε)) *
        ((Et0_0 * (1 - ε)) * (Et1_1 * (1 - ε))) =
        Es0_1 * Es1_0 * Et0_0 * Et1_1 * (1 - ε) ^ 4 by ring]
    have hD_hi : D ≤ EP * (1 + ε) ^ 4 := by
      dsimp [D, EP]
      have h12 : ((a0 + 1 : ℕ) : ℝ) * ((s1 - a1 : ℕ) : ℝ) ≤ (Es0_1 * (1 + ε)) * (Es1_0 * (1 + ε)) :=
        mul_le_mul h_d1.2 h_d2.2 (by positivity) (by positivity)
      have h34 : ((t0 - b0 : ℕ) : ℝ) * ((b1 + 1 : ℕ) : ℝ) ≤ (Et0_0 * (1 + ε)) * (Et1_1 * (1 + ε)) :=
        mul_le_mul h_d3.2 h_d4.2 (by positivity) (by positivity)
      have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith only [h1234, show (Es0_1 * (1 + ε)) * (Es1_0 * (1 + ε)) *
        ((Et0_0 * (1 + ε)) * (Et1_1 * (1 + ε))) =
        Es0_1 * Es1_0 * Et0_0 * Et1_1 * (1 + ε) ^ 4 by ring]
    have hpoly : (1 - 16 * ε) * (1 + ε) ^ 4 ≤ (1 - ε) ^ 4 := by
      have h2 : (1 - 2 * ε) * (1 + ε) ≤ 1 - ε := by nlinarith only [hε_nn]
      have h2_nn : 0 ≤ 1 - 2 * ε := by linarith only [hε_small]
      have hpow4 : (1 - 2 * ε) ^ 4 * (1 + ε) ^ 4 ≤ (1 - ε) ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 4
      have hbern4 : 1 - 8 * ε ≤ (1 - 2 * ε) ^ 4 := by
        have hb := one_add_mul_le_pow (a := -(2 * ε)) (by linarith only [hε_small]) 4
        have hr1 : (1 : ℝ) + ((4 : ℕ) : ℝ) * -(2 * ε) = 1 - 8 * ε := by push_cast; ring
        have hr2 : (1 + -(2 * ε)) ^ 4 = (1 - 2 * ε) ^ 4 := by ring
        linarith only [hb, hr1, hr2]
      have h16 : 1 - 16 * ε ≤ 1 - 8 * ε := by linarith only [hε_nn]
      have h4_pos : 0 ≤ (1 + ε) ^ 4 := by positivity
      nlinarith only [hpow4, hbern4, h16, h4_pos]
    have hD_pos : 0 < D := by
      have : 0 < EP * (1 - ε) ^ 4 := by positivity
      linarith only [hD_lo, this]
    have hU_pos : 0 < U := by
      have : 0 < EP * (1 - ε) ^ 4 := by positivity
      linarith only [hU_lo, this]
    have hZ_nn : 0 ≤ Z Δ := by dsimp [Z]; split_ifs; positivity
    have hZ1_nn : 0 ≤ Z (Δ + 1) := by dsimp [Z]; split_ifs; positivity
    have h1m16_nn : 0 ≤ 1 - 16 * ε := by linarith only [hε_small]
    constructor
    · have hkey : (1 - 16 * ε) * D ≤ U := by
        calc (1 - 16 * ε) * D ≤ (1 - 16 * ε) * (EP * (1 + ε) ^ 4) :=
              mul_le_mul_of_nonneg_left hD_hi h1m16_nn
          _ = EP * ((1 - 16 * ε) * (1 + ε) ^ 4) := by ring
          _ ≤ EP * (1 - ε) ^ 4 := by gcongr
          _ ≤ U := hU_lo
      have hmul : (1 - 16 * ε) * Z Δ * D ≤ Z (Δ + 1) * D := by
        rw [hZ_eq]; calc (1 - 16 * ε) * Z Δ * D = Z Δ * ((1 - 16 * ε) * D) := by ring
          _ ≤ Z Δ * U := mul_le_mul_of_nonneg_left hkey hZ_nn
      exact le_of_mul_le_mul_right hmul hD_pos
    · have hkey : (1 - 16 * ε) * U ≤ D := by
        calc (1 - 16 * ε) * U ≤ (1 - 16 * ε) * (EP * (1 + ε) ^ 4) :=
              mul_le_mul_of_nonneg_left hU_hi h1m16_nn
          _ = EP * ((1 - 16 * ε) * (1 + ε) ^ 4) := by ring
          _ ≤ EP * (1 - ε) ^ 4 := by gcongr
          _ ≤ D := hD_lo
      have hmul : (1 - 16 * ε) * Z (Δ + 1) * U ≤ Z Δ * U := by
        rw [← hZ_eq]; calc (1 - 16 * ε) * Z (Δ + 1) * U = Z (Δ + 1) * ((1 - 16 * ε) * U) := by ring
          _ ≤ Z (Δ + 1) * D := mul_le_mul_of_nonneg_left hkey hZ1_nn
      exact le_of_mul_le_mul_right hmul hU_pos
  -- Induction for `0 ≤ d ≤ M` in both directions.
  have h1m16_nn : 0 ≤ 1 - 16 * ε := by linarith only [hε_small]
  have hpos_ind : ∀ d : ℕ, d ≤ M →
    (1 - 16 * ε) ^ d * Z 0 ≤ Z (d : ℤ) ∧ (1 - 16 * ε) ^ d * Z (d : ℤ) ≤ Z 0 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
        have hst := hstep_both (d : ℤ) (by omega) (by omega)
        have hrew : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by omega
        rw [hrew]
        constructor
        · calc (1 - 16 * ε) ^ (d + 1) * Z 0 = (1 - 16 * ε) * ((1 - 16 * ε) ^ d * Z 0) := by ring
            _ ≤ (1 - 16 * ε) * Z (d : ℤ) :=
              mul_le_mul_of_nonneg_left (ih (by omega)).1 h1m16_nn
            _ ≤ Z ((d : ℤ) + 1) := hst.1
        · calc (1 - 16 * ε) ^ (d + 1) * Z ((d : ℤ) + 1)
              = (1 - 16 * ε) ^ d * ((1 - 16 * ε) * Z ((d : ℤ) + 1)) := by ring
            _ ≤ (1 - 16 * ε) ^ d * Z (d : ℤ) :=
              mul_le_mul_of_nonneg_left hst.2 (pow_nonneg h1m16_nn _)
            _ ≤ Z 0 := (ih (by omega)).2
  have hneg_ind : ∀ d : ℕ, d ≤ M →
    (1 - 16 * ε) ^ d * Z 0 ≤ Z (-(d : ℤ)) ∧ (1 - 16 * ε) ^ d * Z (-(d : ℤ)) ≤ Z 0 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
        have hst := hstep_both (-((d + 1 : ℕ) : ℤ)) (by omega) (by omega)
        have hrew : -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) := by omega
        rw [hrew] at hst
        constructor
        · calc (1 - 16 * ε) ^ (d + 1) * Z 0 = (1 - 16 * ε) * ((1 - 16 * ε) ^ d * Z 0) := by ring
            _ ≤ (1 - 16 * ε) * Z (-(d : ℤ)) :=
              mul_le_mul_of_nonneg_left (ih (by omega)).1 h1m16_nn
            _ ≤ Z (-((d + 1 : ℕ) : ℤ)) := hst.2
        · calc (1 - 16 * ε) ^ (d + 1) * Z (-((d + 1 : ℕ) : ℤ))
              = (1 - 16 * ε) ^ d * ((1 - 16 * ε) * Z (-((d + 1 : ℕ) : ℤ))) := by ring
            _ ≤ (1 - 16 * ε) ^ d * Z (-(d : ℤ)) :=
              mul_le_mul_of_nonneg_left hst.1 (pow_nonneg h1m16_nn _)
            _ ≤ Z 0 := (ih (by omega)).2
  have hbern_M : ∀ d : ℕ, d ≤ M → (1 / 2 : ℝ) ≤ (1 - 16 * ε) ^ d := by
    intro d hd
    have h1 : 1 - (d : ℝ) * (16 * ε) ≤ (1 - 16 * ε) ^ d := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]
      exact one_add_mul_le_pow (by linarith only [hε_small]) d
    have h2 : (d : ℝ) * (16 * ε) ≤ 1 / 2 := by
      have hdM : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd
      have hMx : (M : ℝ) * (16 * ε) ≤ (n : ℝ) ^ (0.35 : ℝ) * (64 / (n : ℝ) ^ (0.39 : ℝ)) := by
        dsimp [ε]; have : (M : ℝ) * (16 * (4 / (n : ℝ) ^ (0.39 : ℝ))) =
          (M : ℝ) * (64 / (n : ℝ) ^ (0.39 : ℝ)) := by ring
        rw [this]; gcongr
      have hle2 : (n : ℝ) ^ (0.35 : ℝ) * (64 / (n : ℝ) ^ (0.39 : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith only [hn04]
      have hstep : (d : ℝ) * (16 * ε) ≤ (M : ℝ) * (16 * ε) := by gcongr
      linarith only [hstep, hMx, hle2]
    linarith only [h1, h2]
  intro Δ hΔ
  have hZ0_nn : 0 ≤ Z 0 := by dsimp [Z]; split_ifs <;> positivity
  have hZΔ_nn : 0 ≤ Z Δ := by dsimp [Z]; split_ifs <;> positivity
  rcases le_total 0 Δ with hnn | hnp
  · lift Δ to ℕ using hnn
    have hd : Δ ≤ M := by exact_mod_cast hΔ
    have h := hpos_ind Δ hd
    have hb := hbern_M Δ hd
    exact ⟨(mul_le_mul_of_nonneg_right hb hZ0_nn).trans h.1,
      by linarith only [(mul_le_mul_of_nonneg_right hb hZΔ_nn).trans h.2]⟩
  · have hnn : 0 ≤ -Δ := by omega
    lift (-Δ) to ℕ using hnn with d hd_eq
    have hΔ_eq : Δ = -(d : ℤ) := by omega
    rw [hΔ_eq] at hΔ hZΔ_nn ⊢
    have hd : d ≤ M := by rw [abs_neg] at hΔ; exact_mod_cast hΔ
    have h := hneg_ind d hd
    have hb := hbern_M d hd
    exact ⟨(mul_le_mul_of_nonneg_right hb hZ0_nn).trans h.1,
      by linarith only [(mul_le_mul_of_nonneg_right hb hZΔ_nn).trans h.2]⟩


end Papers.arxiv_2511_06171
