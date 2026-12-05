module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14403.Defs

import Papers.arxiv_2512_14403.Parallelepiped
import Papers.arxiv_2512_14403.Preliminary
import Papers.arxiv_2512_14403.SmallDim
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 1.2 for Even Dimension $d \ge 6$

This module proves Theorem 1.2 of *On exponential Freiman dimension*
(`arXiv:2512.14403`) for all even dimensions $d = 2m \ge 6$ and all $0 \le k < 2m$.

## Main declarations

* `Papers.arxiv_2512_14403.mainIneq_even`: Theorem 1.2 for even $d = 2m \ge 6$ and $k < 2m$.

## Source correspondence

From `A+A_cubes_arxiv.tex`:
* Section 4 (Proof of Theorem `\ref{lem:mainineq}` when $d \ge 6$ is even): `mainIneq_even`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2512_14403

private theorem expFreimanConst_le_strongCoeff_even_of_le {m k s : ℕ}
    (hm : 3 ≤ m) (hkm : k ≤ m) (hsk : s ≤ k) :
    expFreimanConst (2 * m) ≤ strongCoeff (2 * m) k s := by
  rw [expFreimanConst_two_mul hm, strongCoeff_def]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hd0_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ (2 * m - k) - (2 : ℝ) ^ (m + 1) := by
    have hmul : (2 : ℝ) ^ k * ((2 : ℝ) ^ k + (2 : ℝ) ^ (2 * m - k) - (2 : ℝ) ^ (m + 1)) =
        ((2 : ℝ) ^ k - (2 : ℝ) ^ m) ^ 2 := by
      have hpow2m : (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * m - k) = ((2 : ℝ) ^ m) ^ 2 := by
        rw [← pow_add, show k + (2 * m - k) = 2 * m by omega, mul_comm 2 m, pow_mul]
      have hpowm1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
      rw [mul_sub, mul_add, hpow2m, hpowm1]
      ring
    have hsq : 0 ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k + (2 : ℝ) ^ (2 * m - k) - (2 : ℝ) ^ (m + 1)) := by
      rw [hmul]
      exact sq_nonneg _
    exact (mul_nonneg_iff_of_pos_left h2k_pos).mp hsq
  have hds_diff :
      (2 : ℝ) ^ (k - s) + ((2 : ℝ) ^ (2 * m - k) - 1) * (2 : ℝ) ^ s -
        ((2 : ℝ) ^ k + (2 : ℝ) ^ (2 * m - k) - 1) =
      ((2 : ℝ) ^ s - 1) * ((2 : ℝ) ^ (2 * m - k) - 1 - (2 : ℝ) ^ (k - s)) := by
    have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - s) * (2 : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsk]
    rw [hsplit]
    ring
  have hds_nonneg :
      0 ≤ ((2 : ℝ) ^ s - 1) * ((2 : ℝ) ^ (2 * m - k) - 1 - (2 : ℝ) ^ (k - s)) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · norm_num
    · have hs1 : (0 : ℝ) ≤ (2 : ℝ) ^ s - 1 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
        linarith
      have hpow1 : (2 : ℝ) ^ (k - s + 1) ≤ (2 : ℝ) ^ (2 * m - k) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - s) := one_le_pow₀ (by norm_num)
      have hpow_succ : (2 : ℝ) ^ (k - s + 1) = 2 * (2 : ℝ) ^ (k - s) := by rw [pow_succ']
      have hfac : 0 ≤ (2 : ℝ) ^ (2 * m - k) - 1 - (2 : ℝ) ^ (k - s) := by linarith
      exact mul_nonneg hs1 hfac
  linarith

private theorem expFreimanConst_le_strongCoeff_even_ne {m k s : ℕ}
    (hm : 3 ≤ m) (hmk : m + 1 ≤ k) (hk : k ≤ 2 * m - 2) (hsk : s ≤ k) (hne : s ≠ k - m) :
    expFreimanConst (2 * m) ≤ strongCoeff (2 * m) k s := by
  rw [expFreimanConst_two_mul hm, strongCoeff_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow1 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (k - s) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m - k) := one_le_pow₀ (by norm_num)
    have hterm : 0 ≤ ((2 : ℝ) ^ (2 * m - k) - 1) * (2 : ℝ) ^ s :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  · by_cases hs1 : s = k - m + 1
    · subst hs1
      have hks : k - (k - m + 1) = m - 1 := by omega
      have hexp : 2 * m - k + (k - m + 1) = m + 1 := by omega
      have hprod : (2 : ℝ) ^ (2 * m - k) * (2 : ℝ) ^ (k - m + 1) = (2 : ℝ) ^ (m + 1) := by
        rw [← pow_add, hexp]
      have hle : (2 : ℝ) ^ (k - m + 1) ≤ (2 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hks]
      linarith
    · have hs2 : k - m + 2 ≤ s := by omega
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m - k) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * m - k) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_m2 : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (2 * m - k + s) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hprod : (2 : ℝ) ^ (2 * m - k) * (2 : ℝ) ^ s = (2 : ℝ) ^ (2 * m - k + s) :=
        (pow_add (2 : ℝ) (2 * m - k) s).symm
      have hm2_eq : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
      have hb_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
      have hm1_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
      have hmul4 :
          4 * (2 : ℝ) ^ (m + 1) ≤ 4 * (((2 : ℝ) ^ (2 * m - k) - 1) * (2 : ℝ) ^ s) := by
        have hdiff :
            4 * (((2 : ℝ) ^ (2 * m - k) - 1) * (2 : ℝ) ^ s) -
              3 * ((2 : ℝ) ^ (2 * m - k) * (2 : ℝ) ^ s) =
            ((2 : ℝ) ^ (2 * m - k) - 4) * (2 : ℝ) ^ s := by ring
        have hrem : 0 ≤ ((2 : ℝ) ^ (2 * m - k) - 4) * (2 : ℝ) ^ s :=
          mul_nonneg (by linarith) hb_nonneg
        linarith
      have hks_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (k - s) := by positivity
      linarith

private theorem nonneg_of_strict_discrete_concave {g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (ha : 0 ≤ g a) (hb : 0 ≤ g b)
    (hconc : ∀ i, a ≤ i → i + 2 ≤ b → g i + g (i + 2) < 2 * g (i + 1))
    {j : ℕ} (hja : a ≤ j) (hjb : j ≤ b) : 0 ≤ g j := by
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.Icc a b) g hne
  have hj₀_bounds : a ≤ j₀ ∧ j₀ ≤ b := Finset.mem_Icc.mp hj₀
  have hj₀_nonneg : 0 ≤ g j₀ := by
    by_cases h1 : j₀ = a
    · exact h1 ▸ ha
    · by_cases h2 : j₀ = b
      · exact h2 ▸ hb
      · have hlt := hconc (j₀ - 1) (by omega) (by omega)
        have heq : j₀ - 1 + 1 = j₀ := by omega
        have hle1 : g j₀ ≤ g (j₀ - 1) :=
          hmin (j₀ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hle2 : g j₀ ≤ g (j₀ - 1 + 2) :=
          hmin (j₀ - 1 + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [heq] at hlt
        linarith
  exact hj₀_nonneg.trans (hmin j (Finset.mem_Icc.mpr ⟨hja, hjb⟩))

private noncomputable def evenGapFn (m t : ℕ) : ℝ :=
  ((t + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) - (2 : ℝ) ^ t + 1) -
    ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (t + 1) - 1)

private theorem evenGapFn_conc (m t : ℕ) :
    evenGapFn m t + evenGapFn m (t + 2) < 2 * evenGapFn m (t + 1) := by
  simp only [evenGapFn]
  have hp1 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ']
  have hp2 : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by rw [pow_succ', pow_succ']; ring
  have hp3 : (2 : ℝ) ^ (t + 3) = 8 * (2 : ℝ) ^ t := by
    rw [pow_succ', pow_succ', pow_succ']; ring
  have hcast :
      2 * (((t + 1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) - (2 : ℝ) ^ (t + 1) + 1) -
          ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (t + 1 + 1) - 1)) -
        (((t + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) - (2 : ℝ) ^ t + 1) -
          ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (t + 1) - 1)) -
        (((t + 2 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) - (2 : ℝ) ^ (t + 2) + 1) -
          ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (t + 2 + 1) - 1)) =
      ((t : ℝ) + 2 * (m : ℝ) + 7) * (2 : ℝ) ^ t := by
    push_cast
    rw [hp1, hp2, hp3]
    ring
  have hpos : 0 < ((t : ℝ) + 2 * (m : ℝ) + 7) * (2 : ℝ) ^ t := by positivity
  linarith

private theorem nat_add_one_le_two_pow_pred {m : ℕ} (hm : 3 ≤ m) :
    m + 1 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
    omega

private theorem evenGapFn_zero {m : ℕ} (hm : 3 ≤ m) : 0 ≤ evenGapFn m 0 := by
  have hnat : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (nat_add_one_le_two_pow_pred hm)
  have hpow : ((2 ^ (m - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m - 1) := by norm_cast
  have h0 : evenGapFn m 0 = (2 : ℝ) ^ (m - 1) - ((m + 1 : ℕ) : ℝ) := by
    simp only [evenGapFn]
    norm_num
  linarith

private theorem evenGapFn_sub_four {m : ℕ} (hm : 4 ≤ m) : 0 ≤ evenGapFn m (m - 4) := by
  by_cases hm4 : m = 4
  · subst hm4
    norm_num [evenGapFn]
  · have hm5 : 5 ≤ m := by omega
    have hm1 : (2 : ℝ) ^ (m - 1) = 8 * (2 : ℝ) ^ (m - 4) := by
      rw [show m - 1 = (m - 4) + 3 by omega, pow_add]; norm_num; ring
    have hm3 : (2 : ℝ) ^ (m - 4 + 1) = 2 * (2 : ℝ) ^ (m - 4) := by rw [pow_succ']
    have hcast1 : ((m - 4 + 1 : ℕ) : ℝ) = (m : ℝ) - 3 := by
      have : m - 4 + 1 = m - 3 := by omega
      rw [this, Nat.cast_sub (by omega)]
      norm_num
    have hcast2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have heq : evenGapFn m (m - 4) =
        (5 * (m : ℝ) - 23) * (2 : ℝ) ^ (m - 4) + (2 * (m : ℝ) - 2) := by
      simp only [evenGapFn]
      rw [hm1, hm3, hcast1, hcast2]
      ring
    have hm_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    have hprod : 0 ≤ (5 * (m : ℝ) - 23) * (2 : ℝ) ^ (m - 4) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

private theorem evenGapFn_sub_three {m : ℕ} (hm : 8 ≤ m) : 0 ≤ evenGapFn m (m - 3) := by
  have hm1 : (2 : ℝ) ^ (m - 1) = 4 * (2 : ℝ) ^ (m - 3) := by
    rw [show m - 1 = (m - 3) + 2 by omega, pow_add]; norm_num; ring
  have hm2 : (2 : ℝ) ^ (m - 3 + 1) = 2 * (2 : ℝ) ^ (m - 3) := by rw [pow_succ']
  have hcast1 : ((m - 3 + 1 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    have : m - 3 + 1 = m - 2 := by omega
    rw [this, Nat.cast_sub (by omega)]
    norm_num
  have hcast2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have heq : evenGapFn m (m - 3) =
      ((m : ℝ) - 8) * (2 : ℝ) ^ (m - 3) + (2 * (m : ℝ) - 1) := by
    simp only [evenGapFn]
    rw [hm1, hm2, hcast1, hcast2]
    ring
  have hm_real : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hprod : 0 ≤ ((m : ℝ) - 8) * (2 : ℝ) ^ (m - 3) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

private theorem evenGapFn_nonneg {m k : ℕ} (hm : 3 ≤ m) (hmk : m + 1 ≤ k) (hk : k ≤ 2 * m - 2)
    (hnot : ¬ (k = 2 * m - 2 ∧ (m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7))) :
    0 ≤ evenGapFn m (k - m - 1) := by
  by_cases hm3 : m = 3
  · subst hm3
    have hk4 : k - 3 - 1 = 0 := by omega
    rw [hk4]
    exact evenGapFn_zero hm
  · by_cases hm8 : 8 ≤ m
    · exact nonneg_of_strict_discrete_concave (a := 0) (b := m - 3) (by omega)
        (evenGapFn_zero hm) (evenGapFn_sub_three hm8)
        (fun i _ _ ↦ evenGapFn_conc m i) (by omega) (by omega)
    · have hm4 : 4 ≤ m := by omega
      have hk3 : k ≤ 2 * m - 3 := by omega
      exact nonneg_of_strict_discrete_concave (a := 0) (b := m - 4) (by omega)
        (evenGapFn_zero hm) (evenGapFn_sub_four hm4)
        (fun i _ _ ↦ evenGapFn_conc m i) (by omega) (by omega)

private theorem one_step_slice_nonneg {m k : ℕ} (hm : 3 ≤ m) (hmk : m + 1 ≤ k)
    (hk : k ≤ 2 * m - 2) (hnot : ¬ (k = 2 * m - 2 ∧ (m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7)))
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    0 ≤ (strongCoeff (2 * m) k (k - m - 1) - expFreimanConst (2 * m)) *
        sliceSum k (2 * m - k) x (k - m - 1) +
      (strongCoeff (2 * m) k (k - m) - expFreimanConst (2 * m)) *
        sliceSum k (2 * m - k) x (k - m) := by
  let s₀ := k - m - 1
  let s₁ := k - m
  let r := 2 * m - k
  have hs₀1 : s₀ + 1 = s₁ := by dsimp [s₀, s₁]; omega
  have hks₀ : k - s₀ = m + 1 := by dsimp [s₀]; omega
  have hred := redistribution_mul (r := r) h s₀
  rw [hs₀1, hks₀] at hred
  have hgap : 0 ≤ evenGapFn m s₀ := evenGapFn_nonneg hm hmk hk hnot
  have hd1 : strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m) =
      (2 : ℝ) ^ (m - 1) - (2 : ℝ) ^ s₀ + 1 := by
    rw [expFreimanConst_two_mul hm, strongCoeff_def]
    have hks : k - s₀ = m + 1 := by dsimp [s₀]; omega
    have hprod : (2 : ℝ) ^ (2 * m - k) * (2 : ℝ) ^ s₀ = (2 : ℝ) ^ (m - 1) := by
      rw [← pow_add, show 2 * m - k + s₀ = m - 1 by dsimp [s₀]; omega]
    rw [hks]
    linarith
  have hd0 : expFreimanConst (2 * m) - strongCoeff (2 * m) k s₁ =
      (2 : ℝ) ^ (s₀ + 1) - 1 := by
    rw [expFreimanConst_two_mul hm, strongCoeff_def]
    have hks : k - s₁ = m := by dsimp [s₁]; omega
    have hprod : (2 : ℝ) ^ (2 * m - k) * (2 : ℝ) ^ s₁ = (2 : ℝ) ^ m := by
      rw [← pow_add, show 2 * m - k + s₁ = m by dsimp [s₁]; omega]
    have hm1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
    rw [hks, hs₀1]
    linarith
  have hcoeff_ineq :
      ((m + 1 : ℕ) : ℝ) * (expFreimanConst (2 * m) - strongCoeff (2 * m) k s₁) ≤
        ((k - m : ℕ) : ℝ) * (strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m)) := by
    rw [hd1, hd0]
    have hkm_eq : ((k - m : ℕ) : ℝ) = ((s₀ + 1 : ℕ) : ℝ) := by
      rw [show k - m = s₀ + 1 by dsimp [s₀]; omega]
    rw [hkm_eq]
    have hsub_eq :
        ((s₀ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) - (2 : ℝ) ^ s₀ + 1) -
          ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (s₀ + 1) - 1) = evenGapFn m s₀ := rfl
    linarith
  have hA_nonneg : 0 ≤ strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m) :=
    sub_nonneg.mpr (expFreimanConst_le_strongCoeff_even_ne hm hmk hk (by dsimp [s₀]; omega)
      (by dsimp [s₀]; omega))
  have hx1_nonneg : 0 ≤ sliceSum k r x s₁ := sliceSum_nonneg h.x_nonneg s₁
  have hstep1 :
      (strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m)) *
          (((s₁ : ℕ) : ℝ) * sliceSum k r x s₁) ≤
        (strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m)) *
          (((m + 1 : ℕ) : ℝ) * sliceSum k r x s₀) :=
    mul_le_mul_of_nonneg_left hred hA_nonneg
  have hstep2 :
      ((m + 1 : ℕ) : ℝ) * (expFreimanConst (2 * m) - strongCoeff (2 * m) k s₁) *
          sliceSum k r x s₁ ≤
        ((s₁ : ℕ) : ℝ) * (strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m)) *
          sliceSum k r x s₁ :=
    mul_le_mul_of_nonneg_right hcoeff_ineq hx1_nonneg
  have hmul :
      0 ≤ ((m + 1 : ℕ) : ℝ) *
        ((strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m)) * sliceSum k r x s₀ +
          (strongCoeff (2 * m) k s₁ - expFreimanConst (2 * m)) * sliceSum k r x s₁) := by
    linarith
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  exact (mul_nonneg_iff_of_pos_left hm1_pos).mp hmul

private theorem two_step_coeff_ineq {m : ℕ} (hm4 : 4 ≤ m) (hm7 : m ≤ 7) :
    ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 2) - 1) ≤
      ((m - 3 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * (35 * (2 : ℝ) ^ (m - 4) + 1) +
        ((m - 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (3 * (2 : ℝ) ^ (m - 3) + 1) := by
  interval_cases m <;> norm_num

private theorem two_step_slice_nonneg {m : ℕ} (hm4 : 4 ≤ m) (hm7 : m ≤ 7)
    {x : (Fin (2 * m - 2) → Fin 2) → ℝ} {y : (Fin (2 * m - 2) → Fin 3) → ℝ}
    (h : ValidCubeSeq (2 * m - 2) x y) :
    0 ≤ (strongCoeff (2 * m) (2 * m - 2) (m - 4) - expFreimanConst (2 * m)) *
        sliceSum (2 * m - 2) (2 * m - (2 * m - 2)) x (m - 4) +
      (strongCoeff (2 * m) (2 * m - 2) (m - 3) - expFreimanConst (2 * m)) *
        sliceSum (2 * m - 2) (2 * m - (2 * m - 2)) x (m - 3) +
      (strongCoeff (2 * m) (2 * m - 2) (m - 2) - expFreimanConst (2 * m)) *
        sliceSum (2 * m - 2) (2 * m - (2 * m - 2)) x (m - 2) := by
  have hm : 3 ≤ m := by omega
  let k := 2 * m - 2
  let r := 2 * m - k
  let s₂ := m - 4
  let s₁ := m - 3
  let s₀ := m - 2
  have hred2 := redistribution_mul (r := r) h s₂
  have hred1 := redistribution_mul (r := r) h s₁
  have hs₂1 : s₂ + 1 = s₁ := by dsimp [s₂, s₁]; omega
  have hs₁0 : s₁ + 1 = s₀ := by dsimp [s₁, s₀]; omega
  have hks₂ : k - s₂ = m + 2 := by dsimp [k, s₂]; omega
  have hks₁ : k - s₁ = m + 1 := by dsimp [k, s₁]; omega
  rw [hs₂1, hks₂] at hred2
  rw [hs₁0, hks₁] at hred1
  have hr2 : 2 * m - k = 2 := by dsimp [k]; omega
  have hd2 : strongCoeff (2 * m) k s₂ - expFreimanConst (2 * m) =
      35 * (2 : ℝ) ^ (m - 4) + 1 := by
    rw [expFreimanConst_two_mul hm, strongCoeff_def, hr2]
    have hks : k - s₂ = m + 2 := hks₂
    have hp1 : (2 : ℝ) ^ (m + 2) = 64 * (2 : ℝ) ^ (m - 4) := by
      rw [show m + 2 = (m - 4) + 6 by omega, pow_add]; norm_num; ring
    have hp2 : (2 : ℝ) ^ (m + 1) = 32 * (2 : ℝ) ^ (m - 4) := by
      rw [show m + 1 = (m - 4) + 5 by omega, pow_add]; norm_num; ring
    rw [hks, hp1, hp2]
    change 64 * (2 : ℝ) ^ (m - 4) + ((2 : ℝ) ^ 2 - 1) * (2 : ℝ) ^ (m - 4) -
      (32 * (2 : ℝ) ^ (m - 4) - 1) = 35 * (2 : ℝ) ^ (m - 4) + 1
    ring
  have hd1 : strongCoeff (2 * m) k s₁ - expFreimanConst (2 * m) =
      3 * (2 : ℝ) ^ (m - 3) + 1 := by
    rw [expFreimanConst_two_mul hm, strongCoeff_def, hr2]
    have hks : k - s₁ = m + 1 := hks₁
    rw [hks]
    change (2 : ℝ) ^ (m + 1) + ((2 : ℝ) ^ 2 - 1) * (2 : ℝ) ^ (m - 3) -
      ((2 : ℝ) ^ (m + 1) - 1) = 3 * (2 : ℝ) ^ (m - 3) + 1
    ring
  have hd0 : expFreimanConst (2 * m) - strongCoeff (2 * m) k s₀ =
      (2 : ℝ) ^ (m - 2) - 1 := by
    rw [expFreimanConst_two_mul hm, strongCoeff_def, hr2]
    have hks : k - s₀ = m := by dsimp [k, s₀]; omega
    have hp1 : (2 : ℝ) ^ (m + 1) = 8 * (2 : ℝ) ^ (m - 2) := by
      rw [show m + 1 = (m - 2) + 3 by omega, pow_add]; norm_num; ring
    have hp2 : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
      rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num; ring
    rw [hks, hp1, hp2]
    change 8 * (2 : ℝ) ^ (m - 2) - 1 -
      (4 * (2 : ℝ) ^ (m - 2) + ((2 : ℝ) ^ 2 - 1) * (2 : ℝ) ^ (m - 2)) = (2 : ℝ) ^ (m - 2) - 1
    ring
  let A := strongCoeff (2 * m) k s₂ - expFreimanConst (2 * m)
  let B := strongCoeff (2 * m) k s₁ - expFreimanConst (2 * m)
  let E := expFreimanConst (2 * m) - strongCoeff (2 * m) k s₀
  have hA_nonneg : 0 ≤ A := by dsimp [A]; rw [hd2]; positivity
  have hB_nonneg : 0 ≤ B := by dsimp [B]; rw [hd1]; positivity
  have hx0_nonneg : 0 ≤ sliceSum k r x s₀ := sliceSum_nonneg h.x_nonneg s₀
  have hm3_nonneg : (0 : ℝ) ≤ ((m - 3 : ℕ) : ℝ) := by positivity
  have hm2_nonneg : (0 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by positivity
  have hm1_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  have hmp2_nonneg : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
  have hchain : ((m - 3 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * sliceSum k r x s₀ ≤
      ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * sliceSum k r x s₂ := by
    have h1 : ((m - 3 : ℕ) : ℝ) * (((m - 2 : ℕ) : ℝ) * sliceSum k r x s₀) ≤
        ((m - 3 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * sliceSum k r x s₁) :=
      mul_le_mul_of_nonneg_left hred1 hm3_nonneg
    have h2 : ((m + 1 : ℕ) : ℝ) * (((m - 3 : ℕ) : ℝ) * sliceSum k r x s₁) ≤
        ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * sliceSum k r x s₂) :=
      mul_le_mul_of_nonneg_left hred2 hm1_nonneg
    linarith
  have hpartA : ((m - 3 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * A * sliceSum k r x s₀ ≤
      ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (A * sliceSum k r x s₂) := by
    have := mul_le_mul_of_nonneg_left hchain hA_nonneg
    linarith
  have hpartB : ((m - 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * B * sliceSum k r x s₀ ≤
      ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (B * sliceSum k r x s₁) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hred1 hmp2_nonneg) hB_nonneg
    linarith
  have hcoeff := two_step_coeff_ineq hm4 hm7
  rw [← hd2, ← hd1, ← hd0] at hcoeff
  have hpartE :
      ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (E * sliceSum k r x s₀) ≤
        (((m - 3 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * A +
          ((m - 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * B) * sliceSum k r x s₀ := by
    have := mul_le_mul_of_nonneg_right hcoeff hx0_nonneg
    linarith
  have hmul :
      0 ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
        (A * sliceSum k r x s₂ + B * sliceSum k r x s₁ +
          (strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m)) * sliceSum k r x s₀) := by
    have hE_eq : -E = strongCoeff (2 * m) k s₀ - expFreimanConst (2 * m) := by dsimp [E]; ring
    linarith
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by positivity
  exact (mul_nonneg_iff_of_pos_left hpos).mp hmul

/-- Theorem 1.2 for all even dimensions $d = 2m \ge 6$ and
$0 \le k < 2m$. -/
theorem mainIneq_even {m k : ℕ} (hm : 3 ≤ m) (hk : k < 2 * m)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst (2 * m) * ∑ u : Fin k → Fin 2, (x u) ^ (2 * m - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (2 * m - k) := by
  by_cases hk0 : k = 0
  · subst hk0
    exact mainIneq_k_zero (d := 2 * m) (by omega) h
  · by_cases hk_pred : k = 2 * m - 1
    · subst hk_pred
      exact mainIneq_k_pred (d := 2 * m) (by omega) h
    · have hk_le : k ≤ 2 * m - 2 := by omega
      have hsi := strongIneq (d := 2 * m) hk h
      rw [← sum_sliceSum_eq k (2 * m - k) x, Finset.mul_sum]
      let f : ℕ → ℝ := fun s ↦
        (strongCoeff (2 * m) k s - expFreimanConst (2 * m)) * sliceSum k (2 * m - k) x s
      have hdiff : 0 ≤ ∑ s ∈ Finset.range (k + 1), f s := by
        by_cases hkm : k ≤ m
        · refine Finset.sum_nonneg fun s hs ↦ mul_nonneg ?_ (sliceSum_nonneg h.x_nonneg s)
          exact sub_nonneg.mpr
            (expFreimanConst_le_strongCoeff_even_of_le hm hkm (Nat.lt_succ_iff.mp
              (Finset.mem_range.mp hs)))
        · have hmk : m + 1 ≤ k := by omega
          by_cases hex : k = 2 * m - 2 ∧ (m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7)
          · rcases hex with ⟨rfl, hm_or⟩
            have hm4 : 4 ≤ m := by omega
            have hm7 : m ≤ 7 := by omega
            have hsub : ({m - 4, m - 3, m - 2} : Finset ℕ) ⊆ Finset.range (2 * m - 2 + 1) := by
              intro s hs
              rw [Finset.mem_range]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              omega
            have hrest : ∀ s ∈ Finset.range (2 * m - 2 + 1),
                s ∉ ({m - 4, m - 3, m - 2} : Finset ℕ) → 0 ≤ f s := by
              intro s hs hnot
              rw [Finset.mem_range] at hs
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              refine mul_nonneg (sub_nonneg.mpr ?_) (sliceSum_nonneg h.x_nonneg s)
              exact expFreimanConst_le_strongCoeff_even_ne hm hmk (le_refl _) (by omega)
                (by omega)
            have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub hrest
            have hpair : ∑ s ∈ ({m - 4, m - 3, m - 2} : Finset ℕ), f s =
                f (m - 4) + f (m - 3) + f (m - 2) := by
              rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                Finset.sum_singleton]
              ring
            have htwo := two_step_slice_nonneg hm4 hm7 h
            dsimp [f] at hle_sum hpair
            linarith
          · have hsub : ({k - m - 1, k - m} : Finset ℕ) ⊆ Finset.range (k + 1) := by
              intro s hs
              rw [Finset.mem_range]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              omega
            have hrest : ∀ s ∈ Finset.range (k + 1),
                s ∉ ({k - m - 1, k - m} : Finset ℕ) → 0 ≤ f s := by
              intro s hs hnot
              rw [Finset.mem_range] at hs
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              refine mul_nonneg (sub_nonneg.mpr ?_) (sliceSum_nonneg h.x_nonneg s)
              exact expFreimanConst_le_strongCoeff_even_ne hm hmk hk_le (by omega) hnot.2
            have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub hrest
            have hpair : ∑ s ∈ ({k - m - 1, k - m} : Finset ℕ), f s =
                f (k - m - 1) + f (k - m) :=
              Finset.sum_pair (by omega)
            have hone := one_step_slice_nonneg hm hmk hk_le hex h
            dsimp [f] at hle_sum hpair
            linarith
      have hsum_eq : ∑ s ∈ Finset.range (k + 1), f s =
          ∑ s ∈ Finset.range (k + 1), strongCoeff (2 * m) k s * sliceSum k (2 * m - k) x s -
            ∑ s ∈ Finset.range (k + 1), expFreimanConst (2 * m) * sliceSum k (2 * m - k) x s := by
        simp_rw [f, sub_mul, Finset.sum_sub_distrib]
      linarith

end Papers.arxiv_2512_14403
