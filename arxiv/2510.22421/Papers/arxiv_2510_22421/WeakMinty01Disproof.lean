module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_22421.Defs

import Papers.arxiv_2510_22421.WeakMinty01Op

/-!
# Counterexample to Literal Theorem 3.9 (`arXiv:2510.22421`)

Formalizes a concrete counterexample to the literal Theorem 3.9 displayed rate
(`\label{theorem:weak_minty_alpha01}`, `main.tex` lines 520–529) of Sayantan Choudhury and Nicolas
Loizou, *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems*
(`arXiv:2510.22421`), where the omitted `2 * √2` numerator factor and mistyped `2 ^ (-3 / 2)`
exponent under-predict the achieved minimum squared norm at `K = 400`.

## Main declarations

- `Papers.arxiv_2510_22421.weakMinty_alpha01_literal_disproof`: on
  `E = EuclideanSpace ℝ (Fin 2)` with `wmCounterExOp x = (‖x‖² / (‖x‖⁴ + 1)) • J x`,
  `α = 1 / 100`, `L₀ = 0`, `L₁ = 1`, `ρ = 0`, `x_* = 0`, `x₀ = (2, 0)`, all standing and local
  hypotheses of Theorem 3.9 hold, yet at `K = 400`, `min_{0 ≤ k ≤ K} ‖F(x̂_k)‖²` strictly exceeds
  the literal displayed upper bound.

## Source correspondence

- Section 3.3 Theorem 3.9 (`\label{theorem:weak_minty_alpha01}`, `\eqref{eq:restriction_rho_alpha}`
  and displayed convergence bound): `weakMinty_alpha01_literal_disproof`.

## Formalization Notes

See `README.md#formalization-notes` and `WeakMinty.lean`: the literal Theorem 3.9 bound fails at
`(α, L₀, L₁, ρ) =
(1/100, 0, 1, 0)` on `wmCounterExOp`; the repaired theorem `weakMinty_alpha01_rate` holds for all
`α ∈ (0, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open scoped InnerProductSpace

section WeakMinty01Disproof

private lemma wm_rpow_inv_le_one_add_div {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (1 / (k : ℝ)) ≤ 1 + 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ k := by
    have hge : (-2 : ℝ) ≤ 1 / (k : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    have hb := one_add_mul_le_pow hge k
    have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
    linarith
  have hpow := Real.rpow_le_rpow (by norm_num) h1 (by positivity : 0 ≤ 1 / (k : ℝ))
  rw [← Real.rpow_natCast (1 + 1 / (k : ℝ)) k, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hpow
  exact hpow

private lemma three_rpow_inv_thousand_le : (3 : ℝ) ^ (1 / 1000 : ℝ) ≤ 501 / 500 := by
  have h1 : (3 : ℝ) ≤ ((501 / 500 : ℝ)) ^ (1000 : ℕ) := by
    have hb := one_add_mul_le_pow (a := (1 / 500 : ℝ)) (by norm_num) 1000
    rw [show (1 + (1 / 500 : ℝ)) = 501 / 500 by norm_num,
      show (1 : ℝ) + ((1000 : ℕ) : ℝ) * (1 / 500 : ℝ) = 3 by norm_num] at hb
    exact hb
  have hpow := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  rw [← Real.rpow_natCast (501 / 500 : ℝ) 1000, ← Real.rpow_mul (by norm_num)] at hpow
  norm_num at hpow
  exact hpow

private lemma three_rpow_inv_ten_thousand_le : (3 : ℝ) ^ (1 / 10000 : ℝ) ≤ 5001 / 5000 := by
  have h1 : (3 : ℝ) ≤ ((5001 / 5000 : ℝ)) ^ (10000 : ℕ) := by
    have hb := one_add_mul_le_pow (a := (1 / 5000 : ℝ)) (by norm_num) 10000
    rw [show (1 + (1 / 5000 : ℝ)) = 5001 / 5000 by norm_num,
      show (1 : ℝ) + ((10000 : ℕ) : ℝ) * (1 / 5000 : ℝ) = 3 by norm_num] at hb
    exact hb
  have hpow := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10000)
  rw [← Real.rpow_natCast (5001 / 5000 : ℝ) 10000, ← Real.rpow_mul (by norm_num)] at hpow
  norm_num at hpow
  exact hpow

private lemma two_mul_sqrt_two_eq_rpow' : 2 * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
  calc 2 * Real.sqrt 2 = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add two_pos _ _).symm
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by norm_num

private lemma wm_mid_high (u : ℝ) (hu : 28 / 10 ≤ u) : u ^ 3 / (u ^ 2 + 1) ^ 2 ≤ 281 / 1000 := by
  rw [div_le_iff₀ (by positivity)]
  set t : ℝ := u - 28 / 10
  have ht : 0 ≤ t := sub_nonneg.mpr hu
  have hu_eq : u = 28 / 10 + t := by dsimp only [t]; ring
  rw [hu_eq]
  have h1 : 0 ≤ t ^ 2 := sq_nonneg t
  have h2 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have h3 : 0 ≤ t ^ 4 := pow_nonneg ht 4
  nlinarith

private lemma wm_mid_low (u : ℝ) (hu_lo : 96 / 100 ≤ u) (hu_hi : u ≤ 402 / 100) :
    218 / 1000 ≤ u ^ 3 / (u ^ 2 + 1) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have hprod : 0 ≤ (u - 96 / 100) * (402 / 100 - u) :=
    mul_nonneg (sub_nonneg.mpr hu_lo) (sub_nonneg.mpr hu_hi)
  have hu_nn : 0 ≤ u := by linarith
  have hq_nn : 0 ≤ 218 * u ^ 2 + 86 * u + 64 := by positivity
  have hmul : 0 ≤ (218 * u ^ 2 + 86 * u + 64) * ((u - 96 / 100) * (402 / 100 - u)) :=
    mul_nonneg hq_nn hprod
  have hrem : 0 ≤ (9 / 25 : ℝ) * u ^ 3 + (25641 / 625) * u ^ 2 +
      (8232 / 625) * u + 18118 / 625 := by positivity
  linarith [show (218 : ℝ) * (u ^ 2 + 1) ^ 2 = 1000 * u ^ 3 -
    ((218 * u ^ 2 + 86 * u + 64) * ((u - 96 / 100) * (402 / 100 - u)) +
      ((9 / 25 : ℝ) * u ^ 3 + (25641 / 625) * u ^ 2 +
        (8232 / 625) * u + 18118 / 625)) by ring]

private noncomputable def wmX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 0]

private noncomputable def wmX : ℕ → EuclideanSpace ℝ (Fin 2) :=
  extragradientIter wmCounterExOp wmStep (fun y ↦ wmStep y / 2) wmX0

private noncomputable def wmXHat : ℕ → EuclideanSpace ℝ (Fin 2) :=
  extragradientMidIter wmCounterExOp wmStep (fun y ↦ wmStep y / 2) wmX0

private lemma wm_phase1 (k : ℕ) (hk : k ≤ 160) :
    4 - (k : ℝ) * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (281 / 1000)) ≤ ‖wmX k‖ ^ 2 ∧
      ‖wmX k‖ ^ 2 ≤ 4 := by
  induction k with
  | zero =>
    have hx0_sq : ‖wmX 0‖ ^ 2 = 4 := by
      change ‖wmX0‖ ^ 2 = 4
      rw [EuclideanSpace.norm_sq_eq]; simp [wmX0, Fin.sum_univ_two]; norm_num
    rw [hx0_sq, Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    have hj := ih (Nat.le_of_succ_le hk)
    have hj_le : (j : ℝ) ≤ 159 := by exact_mod_cast (by omega : j ≤ 159)
    have hj_lo : 28 / 10 ≤ ‖wmX j‖ ^ 2 := by nlinarith [hj.1]
    have hFy := wm_ge_interval (wmX j) (by linarith) hj.2
    have hdrop := wm_step_drop (wmX j) hFy
    have hhat := wm_mid_bound (wmX j) hFy hj.2
    have hu_ge :
        28 / 10 ≤ ‖extragradientMid wmCounterExOp (wmStep (wmX j)) (wmX j)‖ ^ 2 := by
      linarith [hhat.1]
    have hFu_le := wm_mid_high _ hu_ge
    have hFhat_sq :
        ‖wmCounterExOp (extragradientMid wmCounterExOp (wmStep (wmX j)) (wmX j))‖ ^ 2 ≤
          281 / 1000 := by
      set yHat := extragradientMid wmCounterExOp (wmStep (wmX j)) (wmX j)
      have hF_eq : ‖wmCounterExOp yHat‖ ^ 2 =
          (‖yHat‖ ^ 2) ^ 3 / ((‖yHat‖ ^ 2) ^ 2 + 1) ^ 2 := by
        rw [wmCounterExOp_norm yHat, div_pow]
        ring
      rw [hF_eq]
      exact hFu_le
    have hstep_drop_j :
        ‖wmX j‖ ^ 2 - ‖wmX (j + 1)‖ ^ 2 ≤
          (3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (281 / 1000) := by
      have hdrop2 : ‖wmX j‖ ^ 2 - ‖wmX (j + 1)‖ ^ 2 ≤
          (3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 *
            ‖wmCounterExOp (extragradientMid wmCounterExOp (wmStep (wmX j)) (wmX j))‖ ^ 2 :=
        hdrop.2
      exact hdrop2.trans (mul_le_mul_of_nonneg_left hFhat_sq (by norm_num))
    have hx_dec : ‖wmX (j + 1)‖ ^ 2 ≤ ‖wmX j‖ ^ 2 := wm_dec_all (wmX j)
    have hj_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hj_cast]
    exact ⟨by linarith [hj.1, hstep_drop_j], hx_dec.trans hj.2⟩

private lemma wm_phase2 (m : ℕ) (hm : m ≤ 240) :
    2907 / 1000 - (m : ℝ) * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (1 / 3)) ≤
        ‖wmX (160 + m)‖ ^ 2 ∧
      ‖wmX (160 + m)‖ ^ 2 ≤ 4 := by
  induction m with
  | zero =>
    rw [Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero]
    have h160 := wm_phase1 160 le_rfl
    have hnum : (2907 / 1000 : ℝ) ≤
        4 - ((160 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (281 / 1000)) := by
      norm_num
    exact ⟨hnum.trans h160.1, h160.2⟩
  | succ j ih =>
    have hj := ih (Nat.le_of_succ_le hm)
    have hj_le : (j : ℝ) ≤ 239 := by exact_mod_cast (by omega : j ≤ 239)
    have hj_lo : 95 / 100 ≤ ‖wmX (160 + j)‖ ^ 2 := by nlinarith [hj.1]
    have hFy := wm_ge_interval (wmX (160 + j)) hj_lo hj.2
    have hdrop := wm_step_drop (wmX (160 + j)) hFy
    have hFu_le := wmCounterExOp_norm_sq_le
      (extragradientMid wmCounterExOp (wmStep (wmX (160 + j))) (wmX (160 + j)))
    have hstep_drop_j :
        ‖wmX (160 + j)‖ ^ 2 - ‖wmX (160 + (j + 1))‖ ^ 2 ≤
          (3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (1 / 3) := by
      rw [show 160 + (j + 1) = (160 + j) + 1 by omega]
      have hdrop2 : ‖wmX (160 + j)‖ ^ 2 - ‖wmX ((160 + j) + 1)‖ ^ 2 ≤
          (3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 *
            ‖wmCounterExOp (extragradientMid wmCounterExOp
              (wmStep (wmX (160 + j))) (wmX (160 + j)))‖ ^ 2 := hdrop.2
      exact hdrop2.trans (mul_le_mul_of_nonneg_left hFu_le (by norm_num))
    have hx_dec : ‖wmX (160 + (j + 1))‖ ^ 2 ≤ ‖wmX (160 + j)‖ ^ 2 := by
      rw [show 160 + (j + 1) = (160 + j) + 1 by omega]
      exact wm_dec_all (wmX (160 + j))
    have hj_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hj_cast]
    exact ⟨by linarith [hj.1, hstep_drop_j], hx_dec.trans hj.2⟩

private lemma wm_mid_low_all (k : ℕ) (hk : k ≤ 400) :
    (218 / 1000 : ℝ) ≤ ‖wmCounterExOp (wmXHat k)‖ ^ 2 := by
  have hband : 96 / 100 ≤ ‖wmX k‖ ^ 2 ∧ ‖wmX k‖ ^ 2 ≤ 4 := by
    rcases le_or_gt k 160 with hk1 | hk2
    · have hp := wm_phase1 k hk1
      have hk_le : (k : ℝ) ≤ 160 := by exact_mod_cast hk1
      have hmul : (k : ℝ) * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (281 / 1000)) ≤
          160 * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (281 / 1000)) :=
        mul_le_mul_of_nonneg_right hk_le (by norm_num)
      have hlo : (96 / 100 : ℝ) ≤
          4 - (k : ℝ) * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (281 / 1000)) := by linarith
      exact ⟨hlo.trans hp.1, hp.2⟩
    · have hk_eq : k = 160 + (k - 160) := by omega
      have hm_le : k - 160 ≤ 240 := by omega
      have hp := wm_phase2 (k - 160) hm_le
      have hm_real : ((k - 160 : ℕ) : ℝ) ≤ 240 := by exact_mod_cast hm_le
      have hmul : ((k - 160 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (1 / 3)) ≤
          240 * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (1 / 3)) :=
        mul_le_mul_of_nonneg_right hm_real (by norm_num)
      have hlo : (96 / 100 : ℝ) ≤
          2907 / 1000 - ((k - 160 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 * (1 / 3)) := by
        linarith
      rw [hk_eq]
      exact ⟨hlo.trans hp.1, hp.2⟩
  have hFy := wm_ge_interval (wmX k) (by linarith [hband.1]) hband.2
  have hhat := wm_mid_bound (wmX k) hFy hband.2
  have hu_lo : 96 / 100 ≤ ‖wmXHat k‖ ^ 2 := by
    change 96 / 100 ≤ ‖extragradientMid wmCounterExOp (wmStep (wmX k)) (wmX k)‖ ^ 2
    linarith [hband.1, hhat.1]
  have hu_hi : ‖wmXHat k‖ ^ 2 ≤ 402 / 100 := hhat.2
  have hF_sq : ‖wmCounterExOp (wmXHat k)‖ ^ 2 =
      (‖wmXHat k‖ ^ 2) ^ 3 / ((‖wmXHat k‖ ^ 2) ^ 2 + 1) ^ 2 := by
    rw [wmCounterExOp_norm (wmXHat k), div_pow]
    ring
  rw [hF_sq]
  exact wm_mid_low _ hu_lo hu_hi

/-- **Counterexample to literal Theorem 3.9 (`\label{theorem:weak_minty_alpha01}`, `main.tex`
lines 520–529)**: on `E = EuclideanSpace ℝ (Fin 2)` with `F(x) = (‖x‖² / (‖x‖⁴ + 1)) • J x`,
`α = 1 / 100`, `L₀ = 0`, `L₁ = 1`, `ρ = 0`, `x_* = 0`, `x₀ = (2, 0)`, all assumptions of
Theorem 3.9 hold (`IsAlphaSymL0L1`, `IsWeakMinty`, `Δ_lit > 0`), yet at `K = 400`,
`min_{0 ≤ k ≤ K} ‖F(x̂_k)‖²` strictly exceeds the literal displayed upper bound. -/
theorem weakMinty_alpha01_literal_disproof :
    ∃ (α L₀ L₁ ρ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ),
      IsAlphaSymL0L1 α L₀ L₁ F ∧ 0 < α ∧ α < 1 ∧
      F xStar = 0 ∧ IsWeakMinty ρ xStar F ∧
      0 < claimedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ ∧
      let γ : EuclideanSpace ℝ (Fin 2) → ℝ := stepMono01 F α L₀ L₁
      let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ γ y / 2
      let xHat := extragradientMidIter F γ ω x₀
      let Δ_lit := claimedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ
      4 * (propK0 α L₀ + (propK1 α L₁ + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) * ‖x₀ - xStar‖ ^ 2 /
          (Δ_lit * ((K + 1 : ℕ) : ℝ)) <
        MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K := by
  let α : ℝ := 1 / 100
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hx0_norm : ‖x₀ - 0‖ = 2 := by
    rw [sub_zero]
    have hsq : ‖x₀‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hK0 : propK0 α 0 = 0 := by simp [propK0_def]
  have hK1 : propK1 α 1 = (2 : ℝ) ^ (1 / 9900 : ℝ) := by
    rw [propK1_def, one_mul]; congr 1; norm_num [α]
  have hK2 : propK2 α 1 = (2 : ℝ) ^ (1 / 9900 : ℝ) * (3 : ℝ) ^ (1 / 100 : ℝ) *
      (99 / 100 : ℝ) ^ (1 / 99 : ℝ) := by
    rw [propK2_def, Real.one_rpow, one_mul]
    congr 2 <;> norm_num [α]
  have hK2_pow : propK2 α 1 ^ (1 - α) =
      (2 : ℝ) ^ (1 / 10000 : ℝ) * (3 : ℝ) ^ (99 / 10000 : ℝ) * (99 / 100 : ℝ) ^ (1 / 100 : ℝ) := by
    rw [hK2, show (1 - α : ℝ) = 99 / 100 by norm_num [α]]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hM : alphaNormBound α 0 1 2 =
      (2 : ℝ) ^ (1 / 990000 : ℝ) * (3 : ℝ) ^ (1 / 10000 : ℝ) *
        (99 / 100 : ℝ) ^ (1 / 9900 : ℝ) * (2 : ℝ) ^ (1 / 99 : ℝ) := by
    rw [alphaNormBound_def, hK0, zero_add, hK2, show (α / (1 - α) : ℝ) = 1 / 99 by norm_num [α],
      show α = (1 / 100 : ℝ) from rfl, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul two_pos.le]
    have h2eq : (2 : ℝ) ^ ((1 / 99 : ℝ) * (1 / 100)) * (2 : ℝ) ^ (1 / 100 : ℝ) =
        (2 : ℝ) ^ (1 / 99 : ℝ) := by
      rw [← Real.rpow_add two_pos]
      congr 1; norm_num
    calc _ = ((2 : ℝ) ^ ((1 / 9900 : ℝ) * (1 / 100)) * (3 : ℝ) ^ ((1 / 100 : ℝ) * (1 / 100)) *
          (99 / 100 : ℝ) ^ ((1 / 99 : ℝ) * (1 / 100))) *
          ((2 : ℝ) ^ ((1 / 99 : ℝ) * (1 / 100)) * (2 : ℝ) ^ (1 / 100 : ℝ)) := by ring
      _ = _ := by rw [h2eq]; norm_num
  have hK1_le : propK1 α 1 ≤ 9901 / 9900 := by
    rw [hK1]
    exact (wm_rpow_inv_le_one_add_div (k := 9900) (by norm_num)).trans_eq (by norm_num)
  have hK2_pow_le : propK2 α 1 ^ (1 - α) ≤ (10001 / 10000) * (1021 / 1000) := by
    rw [hK2_pow]
    have h1 : (2 : ℝ) ^ (1 / 10000 : ℝ) ≤ 10001 / 10000 :=
      (wm_rpow_inv_le_one_add_div (k := 10000) (by norm_num)).trans_eq (by norm_num)
    have h2 : (3 : ℝ) ^ (99 / 10000 : ℝ) ≤ 1021 / 1000 := by
      have hle : (3 : ℝ) ^ (99 / 10000 : ℝ) ≤ (3 : ℝ) ^ ((1 / 1000 : ℝ) * ((10 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast] at hle
      have hpow10 : ((3 : ℝ) ^ (1 / 1000 : ℝ)) ^ 10 ≤ (501 / 500 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (by positivity) three_rpow_inv_thousand_le 10
      exact hle.trans (hpow10.trans (by norm_num))
    have h3 : (99 / 100 : ℝ) ^ (1 / 100 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h12 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    have h123 := mul_le_mul h12 h3 (by positivity) (by norm_num)
    linarith
  have hM_le : alphaNormBound α 0 1 2 ≤ (10001 / 10000) * (5001 / 5000) * (100 / 99) := by
    rw [hM]
    have h1 : (2 : ℝ) ^ (1 / 990000 : ℝ) ≤ 10001 / 10000 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans
        ((wm_rpow_inv_le_one_add_div (k := 10000) (by norm_num)).trans_eq (by norm_num))
    have h2 : (3 : ℝ) ^ (1 / 10000 : ℝ) ≤ 5001 / 5000 := three_rpow_inv_ten_thousand_le
    have h3 : (99 / 100 : ℝ) ^ (1 / 9900 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ (1 / 99 : ℝ) ≤ 100 / 99 :=
      (wm_rpow_inv_le_one_add_div (k := 99) (by norm_num)).trans_eq (by norm_num)
    have h12 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    have h123 := mul_le_mul h12 h3 (by positivity) (by norm_num)
    have h1234 := mul_le_mul h123 h4 (by positivity) (by norm_num)
    linarith
  have hD_lit_pos : 0 < claimedMono01Denom α 0 1 ‖x₀ - 0‖ := by
    rw [hx0_norm, claimedMono01Denom_def, hK0, mul_zero, zero_add]
    have hM_pos : 0 < alphaNormBound α 0 1 2 := by rw [hM]; positivity
    have h2_pos : 0 < (2 : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
    have hK2_nn : 0 ≤ propK2 α 1 ^ (1 - α) :=
      Real.rpow_nonneg (propK2_nonneg (by norm_num [α]) zero_le_one) _
    have hK1_pos : 0 < propK1 α 1 := by rw [hK1]; positivity
    have hbr_pos : 0 < propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α) := by
      linarith [mul_nonneg h2_pos.le hK2_nn]
    positivity
  have hΔ_lit_pos : 0 < claimedWeakMinty01Delta α 0 1 ‖x₀ - 0‖ 0 := by
    rw [claimedWeakMinty01Delta_def, mul_zero, sub_zero]
    exact div_pos one_pos hD_lit_pos
  refine ⟨α, 0, 1, 0, wmCounterExOp, 0, x₀, 400, wmCounterExOp_isAlphaSymL0L1,
    by norm_num [α], by norm_num [α], wmCounterExOp_zero, wmCounterExOp_weakMinty, hΔ_lit_pos, ?_⟩
  dsimp only
  have hsqrt2_le : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14143 / 10000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_ge : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142 / 10000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2n32_le : (2 : ℝ) ^ (-(3 : ℝ) / 2) ≤ 3536 / 10000 := by
    have hpow : (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) := by
      rw [show (-(3 : ℝ) / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg two_pos.le,
        ← one_div, two_mul_sqrt_two_eq_rpow']
    rw [hpow, div_le_iff₀ (by positivity)]
    nlinarith
  have hD_lit_le : claimedMono01Denom α 0 1 2 ≤ 390 / 100 := by
    rw [claimedMono01Denom_def, hK0, mul_zero, zero_add]
    have hM_nn : 0 ≤ alphaNormBound α 0 1 2 :=
      alphaNormBound_nonneg (by norm_num [α]) le_rfl zero_le_one (by norm_num)
    have hK1_nn : 0 ≤ propK1 α 1 := propK1_nonneg zero_le_one
    have hK2_nn : 0 ≤ propK2 α 1 ^ (1 - α) :=
      Real.rpow_nonneg (propK2_nonneg (by norm_num [α]) zero_le_one) _
    have h2_nn : 0 ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg two_pos.le _
    have hbr_nn : 0 ≤ propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α) :=
      add_nonneg hK1_nn (mul_nonneg h2_nn hK2_nn)
    have hbr_le : (propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α)) *
        alphaNormBound α 0 1 2 ≤
        (9901 / 9900 + (3536 / 10000) * ((10001 / 10000) * (1021 / 1000))) *
          ((10001 / 10000) * (5001 / 5000) * (100 / 99)) :=
      mul_le_mul (add_le_add hK1_le (mul_le_mul h2n32_le hK2_pow_le hK2_nn (by norm_num)))
        hM_le hM_nn (by norm_num)
    have hnum : 2 * (14143 / 10000 : ℝ) *
        ((9901 / 9900 + (3536 / 10000) * ((10001 / 10000) * (1021 / 1000))) *
          ((10001 / 10000) * (5001 / 5000) * (100 / 99))) ≤ 390 / 100 := by norm_num
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2_le zero_le_two) hbr_le
      (mul_nonneg hbr_nn hM_nn) (by norm_num)
    linarith
  have hrhs_le :
      4 * (propK0 α 0 + (propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α)) *
        alphaNormBound α 0 1 ‖x₀ - 0‖) * ‖x₀ - 0‖ ^ 2 /
        (claimedWeakMinty01Delta α 0 1 ‖x₀ - 0‖ 0 * ((400 + 1 : ℕ) : ℝ)) ≤ 215 / 1000 := by
    rw [hx0_norm, claimedWeakMinty01Delta_def, mul_zero, sub_zero,
      show ((400 + 1 : ℕ) : ℝ) = 401 by norm_num]
    have hnum_eq :
        4 * (propK0 α 0 + (propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α)) *
          alphaNormBound α 0 1 2) * (2 : ℝ) ^ 2 /
          ((1 / claimedMono01Denom α 0 1 2) * 401) =
        (4 * Real.sqrt 2) * (claimedMono01Denom α 0 1 2) ^ 2 / 401 := by
      have hD_eq :
          propK0 α 0 + (propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α)) *
            alphaNormBound α 0 1 2 = claimedMono01Denom α 0 1 2 / (2 * Real.sqrt 2) := by
        rw [claimedMono01Denom_def, hK0, mul_zero, zero_add]
        field_simp
        ring
      rw [hD_eq]
      have hD_ne : claimedMono01Denom α 0 1 2 ≠ 0 := by rw [← hx0_norm]; exact hD_lit_pos.ne'
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hD_ne]
      nlinarith [hsq2]
    rw [hnum_eq]
    have hD2_le : (claimedMono01Denom α 0 1 2) ^ 2 ≤ (390 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by rw [← hx0_norm]; exact hD_lit_pos.le) hD_lit_le 2
    have hcalc := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2_le (by norm_num : (0 : ℝ) ≤ 4))
      hD2_le (sq_nonneg _) (by norm_num)
    exact (div_le_div_of_nonneg_right hcalc (by norm_num)).trans (by norm_num)
  obtain ⟨k₀, hk₀_le, hk₀_eq⟩ :=
    MonotoneEquation.exists_le_eq_minPrefixVal (fun k ↦ ‖wmCounterExOp (wmXHat k)‖ ^ 2) 400
  have hmin_ge :
      (218 / 1000 : ℝ) ≤
        MonotoneEquation.minPrefixVal (fun k ↦ ‖wmCounterExOp (wmXHat k)‖ ^ 2) 400 := by
    rw [← hk₀_eq]
    exact wm_mid_low_all k₀ hk₀_le
  rw [← wmStep_eq]
  change _ < MonotoneEquation.minPrefixVal (fun k ↦ ‖wmCounterExOp (wmXHat k)‖ ^ 2) 400
  linarith [hrhs_le, hmin_ge]

end WeakMinty01Disproof

end Papers.arxiv_2510_22421
