module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sicheng He, Hang Li, Kivanc Ekici, "Torus
   Time-Spectral Method for Quasi-Periodic Problems", arXiv:2512.13631 (v1),
   https://arxiv.org/abs/2512.13631. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13631.Convergence
public import Papers.arxiv_2512_13631.Defs
public import Papers.arxiv_2512_13631.SpectralDiff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_13631.TorusConsistency

/-!
# Uniform Sawtooth Bound, Inf--Sup Stability Witness, and Non-Vacuity

This module establishes, under standard Lean axioms, a uniform sawtooth partial-sum bound, an
explicit `ℓ∞` uniform inf--sup stability witness for `𝓓₁ + I`, and joint non-vacuity of the
Theorem 5.2 hypotheses from He, Li, and Ekici, *Torus Time-Spectral Method for Quasi-Periodic
Problems* (`arXiv:2512.13631v1`):

* `abs_sum_sin_div_le`: uniform sawtooth partial-sum bound `|∑_{r=1}^m sin(rθ)/r| ≤ 1 + 2π`.
* `inf_sup_D1_add_one`: uniform `ℓ∞` inf--sup stability of `𝓓₁ + I` across all odd grids.
* `theorem_5_2_hypotheses_nonvacuous`: joint non-vacuity of all Theorem 5.2 hypotheses on a
  non-constant torus solution.
* `spectralDiffMatrix_mulVec_sin_alias_zero`: aliasing identity for `D (sin(ν ·))` at node `0`.
-/

namespace Papers.arxiv_2512_13631

open scoped Matrix

noncomputable section

public section

/-! ### Part 1: Uniform sawtooth partial-sum bound and inf--sup stability witness -/

private lemma dirichlet_sin_sum_mul (θ : ℝ) (k : ℕ) :
    2 * Real.sin (θ / 2) * (∑ r ∈ Finset.Icc 1 k, Real.sin ((r : ℝ) * θ)) =
      Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ) := by
  induction k with
  | zero => simp [div_eq_inv_mul]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    have htrig : 2 * Real.sin (θ / 2) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
        Real.cos (((k : ℝ) + 1 / 2) * θ) - Real.cos ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) := by
      have h1 : (((k : ℝ) + 1 / 2) * θ) = (((k + 1 : ℕ) : ℝ) * θ) - θ / 2 := by
        push_cast; ring
      have h2 : ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) = (((k + 1 : ℕ) : ℝ) * θ) + θ / 2 := by
        push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    linarith

private lemma abel_sum_Ico (D : ℕ → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    ∑ r ∈ Finset.Ico a b, (D r - D (r - 1)) / (r : ℝ) =
      D (b - 1) / ((b - 1 : ℕ) : ℝ) - D (a - 1) / (a : ℝ) +
        ∑ r ∈ Finset.Ico a (b - 1), D r * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) := by
  induction b with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · simp [sub_div]
    · rw [Finset.sum_Ico_succ_top (le_of_lt hlt), ih hlt]
      have h1 : n + 1 - 1 = n := by omega
      have h2 : n - 1 + 1 = n := by omega
      have hsplit : Finset.Ico a n = insert (n - 1) (Finset.Ico a (n - 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, hsplit, Finset.sum_insert (by simp), h2]
      ring

private lemma abs_sum_sin_div_le_of_mem_Icc (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    |∑ r ∈ Finset.Icc 1 m, Real.sin ((r : ℝ) * θ) / (r : ℝ)| ≤ 1 + 2 * Real.pi := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp only [mul_zero, Real.sin_zero, zero_div, Finset.sum_const_zero, abs_zero]
    positivity
  let M : ℕ := min m ⌊1 / θ⌋₊
  have hMm : M ≤ m := min_le_left _ _
  have hsplit : ∑ r ∈ Finset.Icc 1 m, Real.sin ((r : ℝ) * θ) / (r : ℝ) =
      (∑ r ∈ Finset.Ico 1 (M + 1), Real.sin ((r : ℝ) * θ) / (r : ℝ)) +
      (∑ r ∈ Finset.Ico (M + 1) (m + 1), Real.sin ((r : ℝ) * θ) / (r : ℝ)) := by
    have hIcc : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have hhead : |∑ r ∈ Finset.Ico 1 (M + 1), Real.sin ((r : ℝ) * θ) / (r : ℝ)| ≤ 1 := by
    calc |∑ r ∈ Finset.Ico 1 (M + 1), Real.sin ((r : ℝ) * θ) / (r : ℝ)|
        ≤ ∑ r ∈ Finset.Ico 1 (M + 1), |Real.sin ((r : ℝ) * θ) / (r : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Ico 1 (M + 1), θ := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
          have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [abs_div, abs_of_pos hrpos]
          calc |Real.sin ((r : ℝ) * θ)| / (r : ℝ)
              ≤ |(r : ℝ) * θ| / (r : ℝ) :=
                div_le_div_of_nonneg_right Real.abs_sin_le_abs (le_of_lt hrpos)
            _ = θ := by
                rw [abs_of_pos (mul_pos hrpos hpos), mul_div_cancel_left₀ _ (ne_of_gt hrpos)]
      _ = (M : ℝ) * θ := by simp [Nat.card_Ico]
      _ ≤ (⌊1 / θ⌋₊ : ℝ) * θ := by
          gcongr; exact Nat.cast_le.mpr (min_le_right _ _)
      _ ≤ (1 / θ) * θ := by gcongr; exact Nat.floor_le (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hpos)
  have htail : |∑ r ∈ Finset.Ico (M + 1) (m + 1), Real.sin ((r : ℝ) * θ) / (r : ℝ)| ≤
      2 * Real.pi := by
    rcases le_or_gt m M with hmM | hMm_lt
    · have hemp : Finset.Ico (M + 1) (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, abs_zero]; positivity
    · have hM_eq : M = ⌊1 / θ⌋₊ := by
        dsimp only [M]; exact min_eq_right (by omega)
      have hM1_gt : 1 / θ < ((M + 1 : ℕ) : ℝ) := by
        rw [hM_eq]; exact_mod_cast Nat.lt_floor_add_one (1 / θ)
      have hM1_mul : 1 < ((M + 1 : ℕ) : ℝ) * θ := (div_lt_iff₀ hpos).mp hM1_gt
      let D : ℕ → ℝ := fun k ↦ ∑ r ∈ Finset.Icc 1 k, Real.sin ((r : ℝ) * θ)
      have hjordan : θ / Real.pi ≤ Real.sin (θ / 2) := by
        have h := Real.mul_le_sin (by linarith) (by linarith : θ / 2 ≤ Real.pi / 2)
        have hsimp : 2 / Real.pi * (θ / 2) = θ / Real.pi := by
          field_simp [Real.pi_ne_zero]
        linarith
      have hsin_pos : 0 < Real.sin (θ / 2) := lt_of_lt_of_le (by positivity) hjordan
      have hD_le : ∀ k : ℕ, |D k| ≤ Real.pi / θ := by
        intro k
        have hmul := dirichlet_sin_sum_mul θ k
        have hcos : |Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ)| ≤ 2 := by
          calc |Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ)|
              ≤ |Real.cos (θ / 2)| + |Real.cos (((k : ℝ) + 1 / 2) * θ)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            _ = 2 := by norm_num
        have h2 : 2 * Real.sin (θ / 2) * |D k| ≤ 2 := by
          rw [← abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsin_pos), ← abs_mul, hmul]
          exact hcos
        have h3 : (2 * (θ / Real.pi)) * |D k| ≤ 2 :=
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans h2
        rw [le_div_iff₀ hpos]
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        nlinarith [div_mul_cancel₀ θ (ne_of_gt hpi_pos)]
      have hrew : ∑ r ∈ Finset.Ico (M + 1) (m + 1), Real.sin ((r : ℝ) * θ) / (r : ℝ) =
          ∑ r ∈ Finset.Ico (M + 1) (m + 1), (D r - D (r - 1)) / (r : ℝ) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
        have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hDdiff : D r - D (r - 1) = Real.sin ((r : ℝ) * θ) := by
          dsimp only [D]
          rw [hIcc, Finset.sum_insert (by simp; omega)]
          ring
        rw [hDdiff]
      rw [hrew, abel_sum_Ico D (M + 1) (m + 1) (by omega) (by omega)]
      have hm1 : m + 1 - 1 = m := by omega
      rw [hm1]
      have hsum_le : |∑ r ∈ Finset.Ico (M + 1) m,
          D r * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))| ≤
          (Real.pi / θ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        have htele : ∑ r ∈ Finset.Ico (M + 1) m,
            (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) =
            1 / ((M + 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
          have h := Finset.sum_Ico_sub (f := fun k : ℕ ↦ -1 / (k : ℝ)) (by omega : M + 1 ≤ m)
          have hcongr : ∑ r ∈ Finset.Ico (M + 1) m, (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) =
              ∑ r ∈ Finset.Ico (M + 1) m, (-1 / ((r + 1 : ℕ) : ℝ) - (-1 / (r : ℝ))) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hcongr, h]; ring
        calc |∑ r ∈ Finset.Ico (M + 1) m, D r * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))|
            ≤ ∑ r ∈ Finset.Ico (M + 1) m, |D r * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ Finset.Ico (M + 1) m,
                (Real.pi / θ) * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
              have hnonneg : 0 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
                have hle : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
                have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
                have := one_div_le_one_div_of_le hrpos hle
                linarith
              rw [abs_mul, abs_of_nonneg hnonneg]
              exact mul_le_mul_of_nonneg_right (hD_le r) hnonneg
          _ = (Real.pi / θ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
              rw [← Finset.mul_sum, htele]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : |D m / (m : ℝ)| ≤ (Real.pi / θ) * (1 / (m : ℝ)) := by
        rw [abs_div, abs_of_pos hmpos, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (hD_le m) (by positivity)
      have h2 : |D M / ((M + 1 : ℕ) : ℝ)| ≤ (Real.pi / θ) * (1 / ((M + 1 : ℕ) : ℝ)) := by
        rw [abs_div, abs_of_pos hM1pos, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (hD_le M) (by positivity)
      have h3 : |D m / (m : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
          ∑ r ∈ Finset.Ico (M + 1) m, D r * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))| ≤
          (Real.pi / θ) * (2 / ((M + 1 : ℕ) : ℝ)) := by
        have htri : |D m / (m : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
            ∑ r ∈ Finset.Ico (M + 1) m, D r * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))| ≤
            |D m / (m : ℝ)| + |D M / ((M + 1 : ℕ) : ℝ)| +
              |∑ r ∈ Finset.Ico (M + 1) m, D r * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        have hsum_eq : (Real.pi / θ) * (1 / (m : ℝ)) +
            (Real.pi / θ) * (1 / ((M + 1 : ℕ) : ℝ)) +
            (Real.pi / θ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
            (Real.pi / θ) * (2 / ((M + 1 : ℕ) : ℝ)) := by ring
        linarith
      refine h3.trans ?_
      have hmul_pos : 0 < ((M + 1 : ℕ) : ℝ) * θ := by positivity
      have hrew2 : (Real.pi / θ) * (2 / ((M + 1 : ℕ) : ℝ)) =
          (2 * Real.pi) / (((M + 1 : ℕ) : ℝ) * θ) := by
        field_simp [ne_of_gt hpos, ne_of_gt hM1pos]
      rw [hrew2, div_le_iff₀ hmul_pos]
      nlinarith [Real.pi_pos]
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hhead htail)

/-- Uniform sawtooth partial-sum bound `|∑_{r=1}^m sin(r θ) / r| ≤ 1 + 2π` for all `m : ℕ`
and `θ : ℝ`. -/
theorem abs_sum_sin_div_le (m : ℕ) (θ : ℝ) :
    |∑ r ∈ Finset.Icc 1 m, Real.sin ((r : ℝ) * θ) / (r : ℝ)| ≤ 1 + 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊θ / (2 * Real.pi)⌋
  set φ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hφ0 : 0 ≤ φ := by
    have hle : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    linarith [(le_div_iff₀ h2pi).mp hle]
  have hφ2pi : φ ≤ 2 * Real.pi := by
    have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    linarith [(div_lt_iff₀ h2pi).mp hlt]
  have hshift : ∑ r ∈ Finset.Icc 1 m, Real.sin ((r : ℝ) * θ) / (r : ℝ) =
      ∑ r ∈ Finset.Icc 1 m, Real.sin ((r : ℝ) * φ) / (r : ℝ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have harg : (r : ℝ) * θ = (r : ℝ) * φ + (((r : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [φ, Int.cast_mul, Int.cast_natCast]; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  rw [hshift]
  rcases le_or_gt φ Real.pi with hle | hgt
  · exact abs_sum_sin_div_le_of_mem_Icc m hφ0 hle
  · have hneg : ∑ r ∈ Finset.Icc 1 m, Real.sin ((r : ℝ) * φ) / (r : ℝ) =
        -(∑ r ∈ Finset.Icc 1 m, Real.sin ((r : ℝ) * (2 * Real.pi - φ)) / (r : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have harg : (r : ℝ) * (2 * Real.pi - φ) = -((r : ℝ) * φ) + (r : ℝ) * (2 * Real.pi) := by
        ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg, neg_div, neg_neg]
    rw [hneg, abs_neg]
    exact abs_sum_sin_div_le_of_mem_Icc m (by linarith) (by linarith)

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  have hstrong : ∀ K : ℕ, 1 ≤ K →
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (K : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp; norm_num
      · have hprev := ih (by omega)
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          have hdiff : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]; ring
          rw [hdiff]
          apply one_div_le_one_div_of_le (mul_pos hn_pos hn1_pos)
          have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          nlinarith
        linarith
  rcases eq_or_ne K 0 with rfl | hK0
  · simp
  · have h := hstrong K (by omega)
    have hpos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    linarith

private def invKer (K : ℕ) (j p : Fin (2 * K + 1)) : ℂ :=
  ((2 * K + 1 : ℕ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (1 + Complex.I * (k : ℂ))⁻¹ *
        Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ))

private lemma one_add_I_mul_int_ne_zero (k : ℤ) : (1 : ℂ) + Complex.I * (k : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [Complex.add_re, Complex.mul_re] at hre

private lemma invKer_left_inv (K : ℕ) (u : Fin (2 * K + 1) → ℝ) (j : Fin (2 * K + 1)) :
    (∑ l : Fin (2 * K + 1), invKer K j l *
      ((∑ p : Fin (2 * K + 1), (spectralDiffMatrix (2 * K + 1) l p : ℂ) * (u p : ℂ)) +
        (u l : ℂ))) = (u j : ℂ) := by
  have hNne : ((2 * K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hswap : ∀ l : Fin (2 * K + 1),
      invKer K j l *
        ((∑ p : Fin (2 * K + 1), (spectralDiffMatrix (2 * K + 1) l p : ℂ) * (u p : ℂ)) +
          (u l : ℂ)) =
      ∑ p : Fin (2 * K + 1),
        invKer K j l * ((spectralDiffMatrix (2 * K + 1) l p : ℂ) +
          (if l = p then 1 else 0)) * (u p : ℂ) := by
    intro l
    rw [mul_add, Finset.mul_sum]
    have hdiag : invKer K j l * (u l : ℂ) =
        ∑ p : Fin (2 * K + 1), invKer K j l * (if l = p then 1 else 0) * (u p : ℂ) := by
      simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hcol : ∀ p : Fin (2 * K + 1),
      ∑ l : Fin (2 * K + 1), invKer K j l *
        ((spectralDiffMatrix (2 * K + 1) l p : ℂ) + (if l = p then 1 else 0)) =
      if j = p then 1 else 0 := by
    intro p
    simp_rw [invKer, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hmode : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ∑ l : Fin (2 * K + 1),
          (1 + Complex.I * (k : ℂ))⁻¹ *
            (Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
              (Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) *
                ((spectralDiffMatrix (2 * K + 1) l p : ℂ) + (if l = p then 1 else 0)))) =
        Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) := by
      intro k hk
      have hskew : ∀ l : Fin (2 * K + 1),
          spectralDiffMatrix (2 * K + 1) l p = -spectralDiffMatrix (2 * K + 1) p l := by
        intro l
        have htr := congr_fun (congr_fun (spectralDiffMatrix_transpose (2 * K + 1)) p) l
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at htr
        exact htr
      have hDsum : ∑ l : Fin (2 * K + 1),
          Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) *
            (spectralDiffMatrix (2 * K + 1) l p : ℂ) =
          Complex.I * (k : ℂ) *
            Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) := by
        have hnegk : |-k| ≤ (K : ℤ) := by
          rw [abs_neg, abs_le]; exact Finset.mem_Icc.mp hk
        have hm := spectralDiffMatrix_mulVec_exp_mode K (-k) hnegk p
        have hrew : ∑ l : Fin (2 * K + 1),
            Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) *
              (spectralDiffMatrix (2 * K + 1) l p : ℂ) =
            -(∑ l : Fin (2 * K + 1),
              (spectralDiffMatrix (2 * K + 1) p l : ℂ) *
                Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (collocNode (2 * K + 1) l : ℂ))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hskew l, Complex.ofReal_neg, Int.cast_neg]
          have harg : Complex.I * -(k : ℂ) * (collocNode (2 * K + 1) l : ℂ) =
              -Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ) := by ring
          rw [harg]; ring
        rw [hrew, hm, Int.cast_neg]
        have harg : Complex.I * -(k : ℂ) * (collocNode (2 * K + 1) p : ℂ) =
            -Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ) := by ring
        rw [harg]; ring
      have hinner : ∑ l : Fin (2 * K + 1),
          Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) *
            ((spectralDiffMatrix (2 * K + 1) l p : ℂ) + (if l = p then 1 else 0)) =
          (1 + Complex.I * (k : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, hDsum]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      calc ∑ l : Fin (2 * K + 1),
            (1 + Complex.I * (k : ℂ))⁻¹ *
              (Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
                (Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) *
                  ((spectralDiffMatrix (2 * K + 1) l p : ℂ) + (if l = p then 1 else 0))))
          = (1 + Complex.I * (k : ℂ))⁻¹ *
              (Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
                ∑ l : Fin (2 * K + 1),
                  Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) *
                    ((spectralDiffMatrix (2 * K + 1) l p : ℂ) +
                      (if l = p then 1 else 0))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = (1 + Complex.I * (k : ℂ))⁻¹ * (1 + Complex.I * (k : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
                Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ))) := by
            rw [hinner]; ring
        _ = Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) := by
            rw [inv_mul_cancel₀ (one_add_I_mul_int_ne_zero k), one_mul]
    have hsum_align :
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ∑ l : Fin (2 * K + 1),
            (1 + Complex.I * (k : ℂ))⁻¹ *
                (Complex.exp (Complex.I * ((k : ℂ) * (collocNode (2 * K + 1) j : ℂ))) *
                  Complex.exp (-Complex.I * ((k : ℂ) * (collocNode (2 * K + 1) l : ℂ)))) *
              ((spectralDiffMatrix (2 * K + 1) l p : ℂ) + (if l = p then 1 else 0)) =
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← hmode k hk]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have harg1 : Complex.I * ((k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) =
          Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ) := by ring
      have harg2 : -Complex.I * ((k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) =
          -Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ) := by ring
      rw [harg1, harg2]
      ring
    rw [hsum_align, discrete_fourier_dual_orthogonality K j p]
    split_ifs
    · exact inv_mul_cancel₀ hNne
    · simp
  have hfinal : ∑ p : Fin (2 * K + 1),
      ∑ l : Fin (2 * K + 1),
        invKer K j l * ((spectralDiffMatrix (2 * K + 1) l p : ℂ) +
          (if l = p then 1 else 0)) * (u p : ℂ) =
      ∑ p : Fin (2 * K + 1), (if j = p then 1 else 0) * (u p : ℂ) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_mul, hcol p]
  rw [hfinal]
  simp

private lemma norm_invKer_le (K : ℕ) (j p : Fin (2 * K + 1)) :
    ‖invKer K j p‖ ≤ (7 + 4 * Real.pi) / ((2 * K + 1 : ℕ) : ℝ) := by
  set θ : ℝ := collocNode (2 * K + 1) j - collocNode (2 * K + 1) p
  have hexp : ∀ k : ℤ,
      Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    simp only [θ, Complex.ofReal_sub]; ring
  have hsum_split :
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (1 + Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      1 + (2 : ℂ) * ((∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * θ) / (k : ℝ) : ℝ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 K,
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) /
              (Complex.I * (k : ℂ) * (1 + Complex.I * (k : ℂ))) +
           Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) /
              (-Complex.I * (k : ℂ) * (1 - Complex.I * (k : ℂ)))) := by
    have hpair : ∀ (M : ℕ) (f : ℤ → ℂ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k =
          f 0 + ∑ k ∈ Finset.Icc 1 M, (f (k : ℤ) + f (-(k : ℤ))) := by
      intro M f
      induction M with
      | zero => simp
      | succ n ih =>
        have h1 : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
            insert ((n + 1 : ℕ) : ℤ)
              (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h2 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hmem1 : ((n + 1 : ℕ) : ℤ) ∉
            insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hmem2 : -((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        rw [h1, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
          ih, h2, Finset.sum_insert (by simp)]
        ring
    rw [hpair K]
    simp only [Int.cast_zero, mul_zero, add_zero, zero_mul, inv_one, Complex.exp_zero, mul_one,
      Complex.ofReal_sum, Finset.mul_sum]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hpos_ne : (1 : ℂ) + Complex.I * (k : ℂ) ≠ 0 := one_add_I_mul_int_ne_zero (k : ℤ)
    have hneg_ne : (1 : ℂ) - Complex.I * (k : ℂ) ≠ 0 := by
      have h := one_add_I_mul_int_ne_zero (-(k : ℤ))
      simpa [sub_eq_add_neg] using h
    have hsin : (Real.sin ((k : ℝ) * θ) : ℂ) =
        (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) -
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.sin]
      have harg1 : -((k : ℂ) * (θ : ℂ)) * Complex.I = -Complex.I * (k : ℂ) * (θ : ℂ) := by ring
      have harg2 : (k : ℂ) * (θ : ℂ) * Complex.I = Complex.I * (k : ℂ) * (θ : ℂ) := by ring
      have harg3 : -(Complex.I * (k : ℂ) * (θ : ℂ)) = -Complex.I * (k : ℂ) * (θ : ℂ) := by ring
      rw [harg1, harg2]
      field_simp [hI]
      rw [harg3]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination (Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) * hI2
    have hterm1 : (1 + Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) /
            (Complex.I * (k : ℂ) * (1 + Complex.I * (k : ℂ))) := by
      field_simp [hI, hkne, hpos_ne]; ring
    have hterm2 : (1 + Complex.I * -(k : ℂ))⁻¹ *
          Complex.exp (Complex.I * -(k : ℂ) * (θ : ℂ)) =
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) / (-Complex.I * (k : ℂ)) -
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) /
            (-Complex.I * (k : ℂ) * (1 - Complex.I * (k : ℂ))) := by
      have harg : Complex.I * -(k : ℂ) * (θ : ℂ) = -Complex.I * (k : ℂ) * (θ : ℂ) := by ring
      have hden : (1 : ℂ) + Complex.I * -(k : ℂ) = 1 - Complex.I * (k : ℂ) := by ring
      rw [harg, hden]
      field_simp [hI, hkne, hneg_ne]; ring
    rw [Int.cast_natCast, hterm1, Int.cast_neg, Int.cast_natCast, hterm2,
      Complex.ofReal_div, Complex.ofReal_natCast, hsin]
    field_simp [hI, hkne]
    ring
  have hnorm_inner :
      ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (1 + Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ ≤
      7 + 4 * Real.pi := by
    rw [hsum_split]
    have h1 : ‖(1 : ℂ)‖ = 1 := by simp
    have h2 : ‖(2 : ℂ) * ((∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * θ) / (k : ℝ) : ℝ) : ℂ)‖ ≤
        2 * (1 + 2 * Real.pi) := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_sum_sin_div_le K θ) (by norm_num)
    have h3 : ‖∑ k ∈ Finset.Icc 1 K,
        (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) /
            (Complex.I * (k : ℂ) * (1 + Complex.I * (k : ℂ))) +
         Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) /
            (-Complex.I * (k : ℂ) * (1 - Complex.I * (k : ℂ))))‖ ≤ 4 := by
      have hterm : ∀ k ∈ Finset.Icc 1 K,
          ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) /
              (Complex.I * (k : ℂ) * (1 + Complex.I * (k : ℂ))) +
           Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) /
              (-Complex.I * (k : ℂ) * (1 - Complex.I * (k : ℂ)))‖ ≤
          2 * (1 / ((k : ℝ) ^ 2)) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hexp1 : ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
          have harg : Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        have hexp2 : ‖Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
          have harg : -Complex.I * (k : ℂ) * (θ : ℂ) = ((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        have hden1 : (k : ℝ) ≤ ‖(1 : ℂ) + Complex.I * (k : ℂ)‖ := by
          have him := Complex.abs_im_le_norm ((1 : ℂ) + Complex.I * (k : ℂ))
          simpa [Complex.add_im, Complex.mul_im, abs_of_pos hkpos] using him
        have hden2 : (k : ℝ) ≤ ‖(1 : ℂ) - Complex.I * (k : ℂ)‖ := by
          have him := Complex.abs_im_le_norm ((1 : ℂ) - Complex.I * (k : ℂ))
          simpa [Complex.sub_im, Complex.mul_im, abs_neg, abs_of_pos hkpos] using him
        have hb1 : ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) /
            (Complex.I * (k : ℂ) * (1 + Complex.I * (k : ℂ)))‖ ≤ 1 / ((k : ℝ) ^ 2) := by
          rw [norm_div, hexp1, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hkpos) (by nlinarith)
        have hb2 : ‖Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) /
            (-Complex.I * (k : ℂ) * (1 - Complex.I * (k : ℂ)))‖ ≤ 1 / ((k : ℝ) ^ 2) := by
          rw [norm_div, hexp2, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
            Complex.norm_natCast]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hkpos) (by nlinarith)
        exact (norm_add_le _ _).trans (by linarith)
      calc _ ≤ ∑ k ∈ Finset.Icc 1 K,
              ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) /
                  (Complex.I * (k : ℂ) * (1 + Complex.I * (k : ℂ))) +
               Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) /
                  (-Complex.I * (k : ℂ) * (1 - Complex.I * (k : ℂ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 K, 2 * (1 / ((k : ℝ) ^ 2)) := Finset.sum_le_sum hterm
        _ = 2 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * 2 := by gcongr; exact sum_inv_sq_le_two K
        _ = 4 := by norm_num
    calc ‖1 + (2 : ℂ) * ((∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * θ) / (k : ℝ) : ℝ) : ℂ) -
            ∑ k ∈ Finset.Icc 1 K,
              (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) /
                  (Complex.I * (k : ℂ) * (1 + Complex.I * (k : ℂ))) +
               Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) /
                  (-Complex.I * (k : ℂ) * (1 - Complex.I * (k : ℂ))))‖
        ≤ ‖1 + (2 : ℂ) * ((∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * θ) / (k : ℝ) : ℝ) : ℂ)‖ +
            ‖∑ k ∈ Finset.Icc 1 K,
              (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) /
                  (Complex.I * (k : ℂ) * (1 + Complex.I * (k : ℂ))) +
               Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) /
                  (-Complex.I * (k : ℂ) * (1 - Complex.I * (k : ℂ))))‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ +
            ‖(2 : ℂ) * ((∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * θ) / (k : ℝ) : ℝ) : ℂ)‖) +
            4 := add_le_add (norm_add_le _ _) h3
      _ ≤ (1 + 2 * (1 + 2 * Real.pi)) + 4 := by linarith
      _ = 7 + 4 * Real.pi := by ring
  have hNpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : invKer K j p = ((2 * K + 1 : ℕ) : ℂ)⁻¹ *
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (1 + Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    dsimp only [invKer]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, hexp k]
  rw [hrew, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hnorm_inner (le_of_lt hNpos)

/-- Uniform `ℓ∞` inf--sup stability of the operator `𝓓₁ + I` (`ω₁ = 1`, `ω₂ = 0`, `df = -1`)
across all odd grid sizes `n₁, n₂ ≥ 1` with explicit constant `c₀ = (7 + 4π)⁻¹`. -/
theorem inf_sup_D1_add_one (qStar : ℝ → ℝ → (Fin 1 → ℝ)) :
    UniformInfSupStable 1 0 (fun _ _ _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) qStar := by
  rw [uniformInfSupStable_iff]
  have hCpos : 0 < 7 + 4 * Real.pi := by positivity
  refine ⟨(7 + 4 * Real.pi)⁻¹, inv_pos.mpr hCpos, 1, fun n₁ n₂ hn₁ _ _ _ z ↦ ?_⟩
  obtain ⟨K, rfl⟩ := hn₁
  set y : StackedVec (2 * K + 1) n₂ 1 :=
    (linearizedOp (2 * K + 1) n₂ 1 0 (fun _ _ _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) qStar).mulVec z
  rw [inv_mul_le_iff₀ hCpos]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hCpos) (norm_nonneg y))).mpr fun idx ↦ ?_
  rcases idx with ⟨⟨m, j⟩, a⟩
  fin_cases a
  let u : Fin (2 * K + 1) → ℝ := fun l ↦ z ((m, l), 0)
  have hy_eq : ∀ l : Fin (2 * K + 1),
      (y ((m, l), 0) : ℂ) =
        (∑ p : Fin (2 * K + 1), (spectralDiffMatrix (2 * K + 1) l p : ℂ) * (u p : ℂ)) +
          (u l : ℂ) := by
    intro l
    have hreal : y ((m, l), 0) =
        (∑ p : Fin (2 * K + 1), spectralDiffMatrix (2 * K + 1) l p * u p) + u l := by
      simp only [y, linearizedOp_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero,
        stackedDiff₁_mulVec, blockDiagJacobian_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
        Pi.neg_apply, sub_neg_eq_add, u]
    rw [hreal]
    push_cast
    rfl
  have hinv := invKer_left_inv K u j
  have hNne : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ‖z ((m, j), 0)‖ = ‖(u j : ℂ)‖ := by rw [Complex.norm_real]
    _ = ‖∑ l : Fin (2 * K + 1), invKer K j l * (y ((m, l), 0) : ℂ)‖ := by
        rw [← hinv]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ by rw [hy_eq l]
    _ ≤ ∑ l : Fin (2 * K + 1), ‖invKer K j l * (y ((m, l), 0) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin (2 * K + 1), ((7 + 4 * Real.pi) / ((2 * K + 1 : ℕ) : ℝ)) * ‖y‖ := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (norm_invKer_le K j l) (norm_le_pi_norm y ((m, l), 0))
          (norm_nonneg _) (by positivity)
    _ = (7 + 4 * Real.pi) * ‖y‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNne]

/-- Joint non-vacuity of all Theorem 5.2 hypotheses on the non-constant torus solution
`q⋆(θ₁, θ₂) = sin θ₁` with `ω₁ = 1`, `ω₂ = 0`, `f(y, θ₁, θ₂) = -y + cos θ₁ + sin θ₁`, and
`∂_q f = -1`. -/
theorem theorem_5_2_hypotheses_nonvacuous :
    let qStar : ℝ → ℝ → (Fin 1 → ℝ) := fun θ₁ _ _ ↦ Real.sin θ₁
    let f : (Fin 1 → ℝ) → ℝ → ℝ → (Fin 1 → ℝ) :=
      fun y θ₁ _ _ ↦ -(y 0) + Real.cos θ₁ + Real.sin θ₁
    let df : (Fin 1 → ℝ) → ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ -1
    SolvesTorusInvariance 1 0 f qStar ∧
    UniformInfSupStable 1 0 df qStar ∧
    UniformC1NearTorus f df qStar ∧
    (∀ θ₁ θ₂ : ℝ, ∀ y : Fin 1 → ℝ,
      HasFDerivAt (fun u ↦ f u θ₁ θ₂)
        (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap y) ∧
    qStar (Real.pi / 2) 0 0 ≠ qStar 0 0 0 := by
  intro qStar f df
  have hfderiv : ∀ θ₁ θ₂ : ℝ, ∀ y : Fin 1 → ℝ,
      HasFDerivAt (fun u ↦ f u θ₁ θ₂)
        (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap y := by
    intro θ₁ θ₂ y
    have hfun : (fun u : Fin 1 → ℝ ↦ f u θ₁ θ₂) =
        fun u ↦ (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap u +
          (fun _ ↦ Real.cos θ₁ + Real.sin θ₁) := by
      ext u i; fin_cases i
      simp [f, df]; ring
    rw [hfun]
    exact (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap.hasFDerivAt.add_const _
  refine ⟨?_, inf_sup_D1_add_one qStar, ?_, hfderiv, ?_⟩
  · rw [solvesTorusInvariance_iff, isDoublyPeriodic_iff]
    refine ⟨⟨fun _ θ₁ ↦ by ext _; simp [qStar, Real.sin_add_two_pi],
        fun _ _ ↦ rfl⟩, fun θ₁ θ₂ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · exact differentiableAt_pi.mpr fun _ ↦
        Real.differentiableAt_sin.comp (θ₁, θ₂) differentiableAt_fst
    · ext i; fin_cases i
      have hd1 : HasDerivAt (fun s : ℝ ↦ qStar s θ₂) (fun _ ↦ Real.cos θ₁) θ₁ :=
        hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_sin θ₁
      simp [f, qStar, hd1.deriv]
  · rw [uniformC1NearTorus_iff]
    refine ⟨⟨1, zero_lt_one, fun θ₁ θ₂ y _ ↦ hfderiv θ₁ θ₂ y⟩, fun ε hε ↦ ?_⟩
    refine ⟨1, zero_lt_one, fun θ₁ θ₂ y _ w ↦ ?_⟩
    simp only [df, sub_self, Matrix.zero_mulVec, norm_zero]
    positivity
  · simp [qStar, Real.sin_pi_div_two, Real.sin_zero]


/-- Aliasing action of `spectralDiffMatrix (2K + 1)` on `sin(ν θ)` at node `0`. -/
theorem spectralDiffMatrix_mulVec_sin_alias_zero (K : ℕ) (ν : ℕ) :
    ∑ p : Fin (2 * K + 1),
      spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
        Real.sin ((ν : ℝ) * collocNode (2 * K + 1) p) =
      (centeredMod K (ν : ℤ) : ℝ) := by
  have hexp := congr_arg Complex.im
    (spectralDiffMatrix_mulVec_exp_alias K (ν : ℤ) ⟨0, by omega⟩)
  have him_lhs : ∀ p : Fin (2 * K + 1),
      ((spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p : ℂ) *
        Complex.exp (Complex.I * ((ν : ℤ) : ℂ) * (collocNode (2 * K + 1) p : ℂ))).im =
      spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
        Real.sin ((ν : ℝ) * collocNode (2 * K + 1) p) := by
    intro p
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1
    have harg : Complex.I * ((ν : ℤ) : ℂ) * (collocNode (2 * K + 1) p : ℂ) =
        (((ν : ℝ) * collocNode (2 * K + 1) p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  rw [Complex.im_sum, Finset.sum_congr rfl fun p _ ↦ him_lhs p] at hexp
  have hcol0 : collocNode (2 * K + 1) ⟨0, by omega⟩ = 0 := by simp [collocNode_def]
  rw [hcol0] at hexp
  simpa [Complex.mul_im] using hexp


end

end

end Papers.arxiv_2512_13631
