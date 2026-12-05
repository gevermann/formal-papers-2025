module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.CoordTransform

/-!
# Step Contraction, Global Constants, and Filtered Linear Global Bound (`arXiv:2508.16485v1`)

This module establishes the step-size threshold `quicsortMaxStep`, explicit `d`- and
`h`-independent global constants (`globalErrBeta`, `globalErrC1`, `globalErrC2`, `globalErrC3`),
algebraic recurrence lemmas, one-step `L_2` contraction on `Euc(d + d)` under the block coordinate
change `coordTransform 0 γ`, inductive `L_2` membership of `Q_k - q_{t_k}`, and the general
filtered linear global `L_2` error bound (`global_linear_filtered`) under standard Lean axioms.

## Source correspondence

* `thm:global_error_bound` (lines 356–375) and Appendix D (`thm:global_error_bound_app`,
  lines 1992–2141) in `arXiv:2508.16485v1`.

## Formalization notes

* `thm:global_error_bound` (line 357) and `thm:global_error_bound_app` (line 1993) write
  `0 < h ≤ 1` in the theorem hypotheses while relying on a small-step condition (`α > 0` and
  `α h ≤ 1 / 2`) in the proof (lines 365, 2072–2073, 2131). Here `quicsortMaxStep γ u m M₁ ≤ 1`
  captures the exact small-step threshold.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

/-! ### Step-Size Threshold and Algebraic Recurrence Lemmas -/

section RecurrenceAlgebra

/-- Upper bound `quicsortMaxStep γ u m M₁ ≤ 1` ensuring positive contractivity `α ≥ α₀ / 2`
and `α h ≤ 1 / 2`. -/
def quicsortMaxStep (γ u m M₁ : ℝ) : ℝ :=
  min 1 (min (quicsortContractRate0 γ u m M₁ 0 / (2 * quicsortContractK γ u m M₁ 0))
    (1 / (2 * quicsortContractRate0 γ u m M₁ 0)))

theorem quicsortMaxStep_def (γ u m M₁ : ℝ) :
    quicsortMaxStep γ u m M₁ =
      min 1 (min (quicsortContractRate0 γ u m M₁ 0 / (2 * quicsortContractK γ u m M₁ 0))
        (1 / (2 * quicsortContractRate0 γ u m M₁ 0))) := by
  rw [quicsortMaxStep]

theorem gamma_sq_gt_quadrature_of_ge_two_sqrt {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM : 0 ≤ M₁) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ) :
    ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2 := by
  have hrt3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have huM : 0 ≤ u * M₁ := mul_nonneg hu.le hM
  have h4 : 4 * (u * M₁) ≤ γ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hgam 2
    rw [mul_pow, Real.sq_sqrt huM] at hsq
    linarith
  rcases eq_or_lt_of_le huM with h0 | hpos
  · calc ((3 + Real.sqrt 3) / 2) * u * M₁ = ((3 + Real.sqrt 3) / 2) * (u * M₁) := by ring
      _ = 0 := by rw [← h0, mul_zero]
      _ < γ ^ 2 := sq_pos_of_pos hγ
  · calc ((3 + Real.sqrt 3) / 2) * u * M₁ = ((3 + Real.sqrt 3) / 2) * (u * M₁) := by ring
      _ < 4 * (u * M₁) := mul_lt_mul_of_pos_right (by linarith) hpos
      _ ≤ γ ^ 2 := h4

theorem quicsortMaxStep_pos_of_gamma_sq {γ u m M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hm : 0 < m) (hM : 0 ≤ M₁) (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2) :
    0 < quicsortMaxStep γ u m M₁ := by
  have hrate0 := (quicsortContractRate_pos_of_gamma_sq hγ hu hm hM hgam).1
  have hK := quicsortContractK_pos (m := m) hu.le hM le_rfl (by linarith : (0 : ℝ) < γ / 2)
  rw [quicsortMaxStep_def]
  exact lt_min zero_lt_one
    (lt_min (div_pos hrate0 (by positivity)) (div_pos one_pos (by positivity)))

theorem quicsortMaxStep_pos {γ u m M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m) (hM : 0 ≤ M₁)
    (hgam : 2 * Real.sqrt (u * M₁) ≤ γ) :
    0 < quicsortMaxStep γ u m M₁ :=
  quicsortMaxStep_pos_of_gamma_sq hγ hu hm hM
    (gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu hM hgam)

theorem quicsortMaxStep_le_one (γ u m M₁ : ℝ) : quicsortMaxStep γ u m M₁ ≤ 1 := by
  rw [quicsortMaxStep_def]; exact min_le_left _ _

theorem quicsortContractRate_ge_half_of_gamma_sq {γ u m M₁ h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (_hm : 0 < m) (hM : 0 ≤ M₁) (_hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2)
    (hh : h ≤ quicsortMaxStep γ u m M₁) :
    quicsortContractRate0 γ u m M₁ 0 / 2 ≤ quicsortContractRate γ u m M₁ 0 h := by
  have hK := quicsortContractK_pos (m := m) hu.le hM le_rfl (by linarith : (0 : ℝ) < γ / 2)
  have hhK : h ≤ quicsortContractRate0 γ u m M₁ 0 / (2 * quicsortContractK γ u m M₁ 0) :=
    hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKh : quicsortContractK γ u m M₁ 0 * h ≤ quicsortContractRate0 γ u m M₁ 0 / 2 :=
    (mul_le_mul_of_nonneg_left hhK hK.le).trans_eq (by field_simp)
  rw [quicsortContractRate_def]; linarith

theorem quicsortContractRate_ge_half_of_le {γ u m M₁ h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hm : 0 < m) (hM : 0 ≤ M₁) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ)
    (hh : h ≤ quicsortMaxStep γ u m M₁) :
    quicsortContractRate0 γ u m M₁ 0 / 2 ≤ quicsortContractRate γ u m M₁ 0 h :=
  quicsortContractRate_ge_half_of_gamma_sq hγ hu hm hM
    (gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu hM hgam) hh

theorem quicsortContractRate_mul_le_half_of_gamma_sq {γ u m M₁ h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hm : 0 < m) (hM : 0 ≤ M₁) (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2)
    (hh0 : 0 ≤ h) (hh : h ≤ quicsortMaxStep γ u m M₁) :
    quicsortContractRate γ u m M₁ 0 h * h ≤ 1 / 2 := by
  have hrate0 := (quicsortContractRate_pos_of_gamma_sq hγ hu hm hM hgam).1
  have hK := quicsortContractK_pos (m := m) hu.le hM le_rfl (by linarith : (0 : ℝ) < γ / 2)
  have hle : quicsortContractRate γ u m M₁ 0 h ≤ quicsortContractRate0 γ u m M₁ 0 := by
    rw [quicsortContractRate_def]; linarith [mul_nonneg hK.le hh0]
  have hhR : h ≤ 1 / (2 * quicsortContractRate0 γ u m M₁ 0) :=
    hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  calc quicsortContractRate γ u m M₁ 0 h * h
      ≤ quicsortContractRate0 γ u m M₁ 0 * h := mul_le_mul_of_nonneg_right hle hh0
    _ ≤ quicsortContractRate0 γ u m M₁ 0 * (1 / (2 * quicsortContractRate0 γ u m M₁ 0)) :=
        mul_le_mul_of_nonneg_left hhR hrate0.le
    _ = 1 / 2 := by field_simp

theorem quicsortContractRate_mul_le_half {γ u m M₁ h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hm : 0 < m) (hM : 0 ≤ M₁) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ)
    (hh0 : 0 ≤ h) (hh : h ≤ quicsortMaxStep γ u m M₁) :
    quicsortContractRate γ u m M₁ 0 h * h ≤ 1 / 2 :=
  quicsortContractRate_mul_le_half_of_gamma_sq hγ hu hm hM
    (gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu hM hgam) hh0 hh

/-- Linear non-asymptotic recurrence bound used for order-1 and order-2 global bounds. -/
theorem global_recurrence_linear {b α h : ℝ} (ha : 0 < α) (hh0 : 0 < h)
    (hah : α * h ≤ 1 / 2) (hb : 0 ≤ b) {e : ℕ → ℝ} (he0 : ∀ n, 0 ≤ e n)
    (hstep : ∀ n, e (n + 1) ≤ Real.sqrt (1 - 2 * α * h) * e n + b) (n : ℕ) :
    e n ≤ Real.exp (-((n : ℝ) * α * h)) * e 0 + b / (α * h) := by
  have hr_pos : 0 < 1 - α * h := by linarith
  have hrt_le : Real.sqrt (1 - 2 * α * h) ≤ 1 - α * h := by
    rw [Real.sqrt_le_left hr_pos.le]
    nlinarith [sq_nonneg (α * h)]
  have hstep' : ∀ k, e (k + 1) ≤ (1 - α * h) * e k + b := fun k ↦ by
    have hk0 := he0 k
    exact (hstep k).trans (by gcongr)
  have hsum : ∀ k, e k ≤ (1 - α * h) ^ k * e 0 +
      b * ∑ i ∈ Finset.range k, (1 - α * h) ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hsum_eq : (1 - α * h) * ∑ i ∈ Finset.range k, (1 - α * h) ^ i =
            ∑ i ∈ Finset.range k, (1 - α * h) ^ (i + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ']
        calc e (k + 1) ≤ (1 - α * h) * e k + b := hstep' k
          _ ≤ (1 - α * h) * ((1 - α * h) ^ k * e 0 +
                b * ∑ i ∈ Finset.range k, (1 - α * h) ^ i) + b := by gcongr
          _ = ((1 - α * h) ^ k * (1 - α * h)) * e 0 +
                b * ((1 - α * h) * ∑ i ∈ Finset.range k, (1 - α * h) ^ i + 1) := by ring
          _ = (1 - α * h) ^ (k + 1) * e 0 +
                b * ((∑ i ∈ Finset.range k, (1 - α * h) ^ (i + 1)) + 1) := by
              rw [hsum_eq, pow_succ]
          _ = (1 - α * h) ^ (k + 1) * e 0 +
                b * ∑ i ∈ Finset.range (k + 1), (1 - α * h) ^ i := by
              rw [Finset.sum_range_succ', pow_zero]
  have hgeom : ∑ i ∈ Finset.range n, (1 - α * h) ^ i ≤ 1 / (α * h) := by
    have hmul : (α * h) * ∑ i ∈ Finset.range n, (1 - α * h) ^ i = 1 - (1 - α * h) ^ n := by
      calc (α * h) * ∑ i ∈ Finset.range n, (1 - α * h) ^ i
          = (1 - (1 - α * h)) * ∑ i ∈ Finset.range n, (1 - α * h) ^ i := by ring_nf
        _ = 1 - (1 - α * h) ^ n := mul_neg_geom_sum (1 - α * h) n
    have hpow_nn : 0 ≤ (1 - α * h) ^ n := pow_nonneg hr_pos.le n
    rw [le_div_iff₀ (mul_pos ha hh0), mul_comm _ (α * h)]
    linarith
  have hexp : (1 - α * h) ^ n ≤ Real.exp (-((n : ℝ) * α * h)) := by
    have h1 : 1 - α * h ≤ Real.exp (-(α * h)) := by
      linarith [Real.add_one_le_exp (-(α * h))]
    have hpow := pow_le_pow_left₀ hr_pos.le h1 n
    rwa [← Real.exp_nat_mul, show (n : ℝ) * -(α * h) = -((n : ℝ) * α * h) by ring] at hpow
  calc e n ≤ (1 - α * h) ^ n * e 0 + b * ∑ i ∈ Finset.range n, (1 - α * h) ^ i := hsum n
    _ ≤ Real.exp (-((n : ℝ) * α * h)) * e 0 + b * (1 / (α * h)) :=
        add_le_add (mul_le_mul_of_nonneg_right hexp (he0 0))
          (mul_le_mul_of_nonneg_left hgeom hb)
    _ = Real.exp (-((n : ℝ) * α * h)) * e 0 + b / (α * h) := by ring

/-- Quadratic non-asymptotic recurrence bound used for the order-3 global `L_2` proof. -/
theorem global_recurrence_quadratic {b α h : ℝ} (ha : 0 < α) (hh0 : 0 < h)
    (hah : α * h ≤ 1 / 2) (hb : 0 ≤ b) {e : ℕ → ℝ}
    (hstep : ∀ n, e (n + 1) ^ 2 ≤ (1 - α * h) * e n ^ 2 + b) (n : ℕ) :
    e n ^ 2 ≤ Real.exp (-((n : ℝ) * α * h)) * e 0 ^ 2 + b / (α * h) := by
  have hr_pos : 0 < 1 - α * h := by linarith
  have hsum : ∀ k, e k ^ 2 ≤ (1 - α * h) ^ k * e 0 ^ 2 +
      b * ∑ i ∈ Finset.range k, (1 - α * h) ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hsum_eq : (1 - α * h) * ∑ i ∈ Finset.range k, (1 - α * h) ^ i =
            ∑ i ∈ Finset.range k, (1 - α * h) ^ (i + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ']
        calc e (k + 1) ^ 2 ≤ (1 - α * h) * e k ^ 2 + b := hstep k
          _ ≤ (1 - α * h) * ((1 - α * h) ^ k * e 0 ^ 2 +
                b * ∑ i ∈ Finset.range k, (1 - α * h) ^ i) + b := by gcongr
          _ = ((1 - α * h) ^ k * (1 - α * h)) * e 0 ^ 2 +
                b * ((1 - α * h) * ∑ i ∈ Finset.range k, (1 - α * h) ^ i + 1) := by ring
          _ = (1 - α * h) ^ (k + 1) * e 0 ^ 2 +
                b * ((∑ i ∈ Finset.range k, (1 - α * h) ^ (i + 1)) + 1) := by
              rw [hsum_eq, pow_succ (1 - α * h) k]
          _ = (1 - α * h) ^ (k + 1) * e 0 ^ 2 +
                b * ∑ i ∈ Finset.range (k + 1), (1 - α * h) ^ i := by
              rw [Finset.sum_range_succ', pow_zero]
  have hgeom : ∑ i ∈ Finset.range n, (1 - α * h) ^ i ≤ 1 / (α * h) := by
    have hmul : (α * h) * ∑ i ∈ Finset.range n, (1 - α * h) ^ i = 1 - (1 - α * h) ^ n := by
      calc (α * h) * ∑ i ∈ Finset.range n, (1 - α * h) ^ i
          = (1 - (1 - α * h)) * ∑ i ∈ Finset.range n, (1 - α * h) ^ i := by ring_nf
        _ = 1 - (1 - α * h) ^ n := mul_neg_geom_sum (1 - α * h) n
    have hpow_nn : 0 ≤ (1 - α * h) ^ n := pow_nonneg hr_pos.le n
    rw [le_div_iff₀ (mul_pos ha hh0), mul_comm _ (α * h)]
    linarith
  have hexp : (1 - α * h) ^ n ≤ Real.exp (-((n : ℝ) * α * h)) := by
    have h1 : 1 - α * h ≤ Real.exp (-(α * h)) := by
      linarith [Real.add_one_le_exp (-(α * h))]
    have hpow := pow_le_pow_left₀ hr_pos.le h1 n
    rwa [← Real.exp_nat_mul, show (n : ℝ) * -(α * h) = -((n : ℝ) * α * h) by ring] at hpow
  calc e n ^ 2 ≤ (1 - α * h) ^ n * e 0 ^ 2 + b * ∑ i ∈ Finset.range n, (1 - α * h) ^ i := hsum n
    _ ≤ Real.exp (-((n : ℝ) * α * h)) * e 0 ^ 2 + b * (1 / (α * h)) :=
        add_le_add (mul_le_mul_of_nonneg_right hexp (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hgeom hb)
    _ = Real.exp (-((n : ℝ) * α * h)) * e 0 ^ 2 + b / (α * h) := by ring

end RecurrenceAlgebra

/-! ### Explicit `d`- and `h`-Independent Global Error Constants -/

section GlobalConstants

/-- Uniform `d`- and `h`-independent contraction rate `β = α₀ / 2`. -/
def globalErrBeta (γ u m M₁ : ℝ) : ℝ :=
  quicsortContractRate0 γ u m M₁ 0 / 2

/-- Order-1 global `L_2` constant `C_1` (independent of `d` and `h`). -/
def globalErrC1 (γ u m M₁ : ℝ) : ℝ :=
  coordCondNum 0 γ * ((localStrongCX1 γ u M₁ + localStrongCV1 γ u M₁) / globalErrBeta γ u m M₁)

/-- Order-2 global `L_2` constant `C_2` (independent of `d` and `h`). -/
def globalErrC2 (γ u m M₁ M₂ : ℝ) : ℝ :=
  coordCondNum 0 γ *
    ((localStrongCX2 γ u M₁ + localStrongCV2 γ u M₁ M₂) / globalErrBeta γ u m M₁)

/-- Order-3 global `L_2` constant `C_3` (independent of `d` and `h`). -/
def globalErrC3 (γ u m M₁ M₂ M₃ : ℝ) : ℝ :=
  let β := globalErrBeta γ u m M₁
  let κ := coordCondNum 0 γ
  let Cq := quicsortGrowthConst γ u M₁
  let Cs := localStrongCX3 γ u M₁ M₂ + localStrongCV3 γ u M₁ M₂ M₃
  let Cw := localWeakCX3 γ u M₁ M₂ + localWeakCV3 γ u M₁ M₂ M₃
  κ * (Cs / Real.sqrt β + (Cw + κ * Cq * Cs) / β)

theorem globalErrBeta_def (γ u m M₁ : ℝ) :
    globalErrBeta γ u m M₁ = quicsortContractRate0 γ u m M₁ 0 / 2 := by
  rw [globalErrBeta]

theorem globalErrC1_def (γ u m M₁ : ℝ) :
    globalErrC1 γ u m M₁ =
      coordCondNum 0 γ *
        ((localStrongCX1 γ u M₁ + localStrongCV1 γ u M₁) / globalErrBeta γ u m M₁) := by
  rw [globalErrC1]

theorem globalErrC2_def (γ u m M₁ M₂ : ℝ) :
    globalErrC2 γ u m M₁ M₂ =
      coordCondNum 0 γ *
        ((localStrongCX2 γ u M₁ + localStrongCV2 γ u M₁ M₂) / globalErrBeta γ u m M₁) := by
  rw [globalErrC2]

theorem globalErrC3_def (γ u m M₁ M₂ M₃ : ℝ) :
    globalErrC3 γ u m M₁ M₂ M₃ =
      coordCondNum 0 γ *
        ((localStrongCX3 γ u M₁ M₂ + localStrongCV3 γ u M₁ M₂ M₃) /
            Real.sqrt (globalErrBeta γ u m M₁) +
          ((localWeakCX3 γ u M₁ M₂ + localWeakCV3 γ u M₁ M₂ M₃) +
              coordCondNum 0 γ * quicsortGrowthConst γ u M₁ *
                (localStrongCX3 γ u M₁ M₂ + localStrongCV3 γ u M₁ M₂ M₃)) /
            globalErrBeta γ u m M₁) := by
  rw [globalErrC3]

theorem globalErrBeta_pos_of_gamma_sq {γ u m M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m)
    (hM : 0 ≤ M₁) (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2) :
    0 < globalErrBeta γ u m M₁ := by
  rw [globalErrBeta_def]
  exact div_pos (quicsortContractRate_pos_of_gamma_sq hγ hu hm hM hgam).1 zero_lt_two

theorem globalErrC1_pos_of_gamma_sq {γ u m M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m)
    (hM : 0 ≤ M₁) (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2) :
    0 < globalErrC1 γ u m M₁ := by
  rw [globalErrC1_def]
  have hκ := coordCondNum_pos hγ.ne
  have hβ := globalErrBeta_pos_of_gamma_sq hγ hu hm hM hgam
  have hcs := add_pos (localStrongCX1_pos hγ hu hM) (localStrongCV1_pos hγ hu hM)
  exact mul_pos hκ (div_pos hcs hβ)

theorem globalErrC2_pos_of_gamma_sq {γ u m M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2) :
    0 < globalErrC2 γ u m M₁ M₂ := by
  rw [globalErrC2_def]
  have hκ := coordCondNum_pos hγ.ne
  have hβ := globalErrBeta_pos_of_gamma_sq hγ hu hm hM1 hgam
  have hcs := add_pos (localStrongCX2_pos hγ hu hM1) (localStrongCV2_pos hγ hu hM1 hM2)
  exact mul_pos hκ (div_pos hcs hβ)

theorem globalErrC3_pos_of_gamma_sq {γ u m M₁ M₂ M₃ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hm : 0 < m) (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃)
    (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2) :
    0 < globalErrC3 γ u m M₁ M₂ M₃ := by
  rw [globalErrC3_def]
  have hκ := coordCondNum_pos hγ.ne
  have hβ := globalErrBeta_pos_of_gamma_sq hγ hu hm hM1 hgam
  have hq := quicsortGrowthConst_pos hγ hu.le hM1
  have hcs := add_pos (localStrongCX3_pos hγ hu hM1 hM2) (localStrongCV3_pos hγ hu hM1 hM2 hM3)
  have hcw := add_pos (localWeakCX3_pos hγ hu hM1 hM2) (localWeakCV3_pos hγ hu hM1 hM2 hM3)
  have hrt := Real.sqrt_pos.mpr hβ
  have hnum := add_pos hcw (mul_pos (mul_pos hκ hq) hcs)
  exact mul_pos hκ (add_pos (div_pos hcs hrt) (div_pos hnum hβ))

theorem globalErrBeta_pos {γ u m M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m) (hM : 0 ≤ M₁)
    (hgam : 2 * Real.sqrt (u * M₁) ≤ γ) : 0 < globalErrBeta γ u m M₁ :=
  globalErrBeta_pos_of_gamma_sq hγ hu hm hM (gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu hM hgam)

theorem globalErrC1_pos {γ u m M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m) (hM : 0 ≤ M₁)
    (hgam : 2 * Real.sqrt (u * M₁) ≤ γ) : 0 < globalErrC1 γ u m M₁ :=
  globalErrC1_pos_of_gamma_sq hγ hu hm hM (gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu hM hgam)

theorem globalErrC2_pos {γ u m M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ) :
    0 < globalErrC2 γ u m M₁ M₂ :=
  globalErrC2_pos_of_gamma_sq hγ hu hm hM1 hM2
    (gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu hM1 hgam)

theorem globalErrC3_pos {γ u m M₁ M₂ M₃ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ) :
    0 < globalErrC3 γ u m M₁ M₂ M₃ :=
  globalErrC3_pos_of_gamma_sq hγ hu hm hM1 hM2 hM3
    (gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu hM1 hgam)

end GlobalConstants

/-! ### Step Contraction, Inductive `L_2` Membership, and Filtered Linear Global Bound -/

section FilteredLinearBounds

/-- Recover component `L_2` membership from `phasePack d (X, V) ∈ L_2`. -/
theorem memLp_phaseFst_snd_of_phasePack {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X V : Ω → EuclideanSpace ℝ (Fin d)}
    (hp : MemLp (fun ω ↦ phasePack d (X ω, V ω)) 2 P) : MemLp X 2 P ∧ MemLp V 2 P := by
  have h1 : MemLp X 2 P := by
    have heq : X = fun ω ↦ phaseFst d (phasePack d (X ω, V ω)) := funext fun ω ↦ by simp
    rw [heq]
    refine hp.norm.mono' ((phaseFst d).continuous.measurable.comp_aemeasurable
      hp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using
      norm_phaseFst_le (phasePack d (X ω, V ω))
  have h2 : MemLp V 2 P := by
    have heq : V = fun ω ↦ phaseSnd d (phasePack d (X ω, V ω)) := funext fun ω ↦ by simp
    rw [heq]
    refine hp.norm.mono' ((phaseSnd d).continuous.measurable.comp_aemeasurable
      hp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using
      norm_phaseSnd_le (phasePack d (X ω, V ω))
  exact ⟨h1, h2⟩

/-- One-step `L_2` contraction of synchronously coupled `quicsortNext` iterates in the
coordinate-transformed norm `coordTransform 0 γ`. -/
theorem quicsort_step_coord_contract {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hh0 : 0 < h) (hh1 : h ≤ 1)
    {X V Y U W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hXY : MemLp (fun ω ↦ X ω - Y ω) 2 P) (hVU : MemLp (fun ω ↦ V ω - U ω) 2 P) :
    let qX := fun ω ↦ quicsortNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)
    let qY := fun ω ↦ quicsortNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω)
    MemLp (fun ω ↦ (qX ω).1 - (qY ω).1) 2 P ∧
    MemLp (fun ω ↦ (qX ω).2 - (qY ω).2) 2 P ∧
    lpNorm (fun ω ↦ coordTransform 0 γ
        (phasePack d ((qX ω).1 - (qY ω).1, (qX ω).2 - (qY ω).2))) 2 P ≤
      Real.sqrt (1 - 2 * quicsortContractRate γ u m M₁ 0 h * h) *
        lpNorm (fun ω ↦ coordTransform 0 γ (phasePack d (X ω - Y ω, V ω - U ω))) 2 P := by
  intro qX qY
  have hqX := aestronglyMeasurable_quicsortNext ha2 γ u h hX hV hW hH hK
  have hqY := aestronglyMeasurable_quicsortNext ha2 γ u h hY hU hW hH hK
  have hW_mem := memLp_coordW (0 : ℝ) hXY hVU
  have hZ_mem := memLp_coordZ (γ - 0) hXY hVU
  have hnonneg := one_sub_two_mul_quicsortContractRate_mul_nonneg (m := m) hu ha2.nonneg le_rfl
    (by linarith : (0 : ℝ) < γ / 2) h
  have hcon := lift_pair_lpNorm_sq hnonneg
    (aestronglyMeasurable_coordW 0 hqX.fst hqX.snd hqY.fst hqY.snd)
    (aestronglyMeasurable_coordZ (γ - 0) hqX.fst hqX.snd hqY.fst hqY.snd)
    hW_mem hZ_mem fun ω ↦
      quicsortNext_coord_sq_le ha1 ha2 hu le_rfl (by linarith) hh0 hh1
        (X ω) (V ω) (Y ω) (U ω) (W ω) (H ω) (K ω)
  have hW_sub : MemLp (fun ω ↦ coordW 0 (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P := hcon.1
  have hZ_sub : MemLp (fun ω ↦ coordZ γ (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P := by
    simpa only [sub_zero] using hcon.2.1
  have hW₀_mem : MemLp (fun ω ↦ coordW 0 (X ω) (V ω) (Y ω) (U ω)) 2 P := hW_mem
  have hZ₀_mem : MemLp (fun ω ↦ coordZ γ (X ω) (V ω) (Y ω) (U ω)) 2 P := by
    simpa only [sub_zero] using hZ_mem
  have hγ_ne : γ - 0 ≠ 0 := by simpa using hγ.ne'
  have hmX : MemLp (fun ω ↦ (qX ω).1 - (qY ω).1) 2 P := by
    have heq : (fun ω ↦ (qX ω).1 - (qY ω).1) = fun ω ↦
        (γ - 0)⁻¹ • (coordZ γ (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2 -
          coordW 0 (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) :=
      funext fun ω ↦ sub_X_eq_coord hγ_ne _ _ _ _
    rw [heq]; exact (hZ_sub.sub hW_sub).const_smul (γ - 0)⁻¹
  have hmV : MemLp (fun ω ↦ (qX ω).2 - (qY ω).2) 2 P := by
    have heq : (fun ω ↦ (qX ω).2 - (qY ω).2) = fun ω ↦
        (γ - 0)⁻¹ • (γ • coordW 0 (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2 -
          (0 : ℝ) • coordZ γ (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) :=
      funext fun ω ↦ sub_V_eq_coord hγ_ne _ _ _ _
    rw [heq]; exact ((hW_sub.const_smul γ).sub (hZ_sub.const_smul (0 : ℝ))).const_smul (γ - 0)⁻¹
  refine ⟨hmX, hmV, ?_⟩
  have hL_eq : (fun ω ↦ coordTransform 0 γ
      (phasePack d ((qX ω).1 - (qY ω).1, (qX ω).2 - (qY ω).2))) =
      fun ω ↦ phasePack d (coordW 0 (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2,
        coordZ γ (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) :=
    funext fun ω ↦ coordTransform_phasePack_sub_eq 0 γ _ _ _ _
  have hR_eq : (fun ω ↦ coordTransform 0 γ (phasePack d (X ω - Y ω, V ω - U ω))) =
      fun ω ↦ phasePack d (coordW 0 (X ω) (V ω) (Y ω) (U ω),
        coordZ γ (X ω) (V ω) (Y ω) (U ω)) :=
    funext fun ω ↦ coordTransform_phasePack_sub_eq 0 γ _ _ _ _
  rw [hL_eq, hR_eq]
  have hsq : lpNorm (fun ω ↦ phasePack d (coordW 0 (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2,
        coordZ γ (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2)) 2 P ^ 2 ≤
      (1 - 2 * quicsortContractRate γ u m M₁ 0 h * h) *
        lpNorm (fun ω ↦ phasePack d (coordW 0 (X ω) (V ω) (Y ω) (U ω),
          coordZ γ (X ω) (V ω) (Y ω) (U ω))) 2 P ^ 2 := by
    rw [lpNorm_phasePack_sq hW_sub hZ_sub, lpNorm_phasePack_sq hW₀_mem hZ₀_mem]
    simpa only [sub_zero] using hcon.2.2
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq lpNorm_nonneg, Real.sqrt_mul hnonneg, Real.sqrt_sq lpNorm_nonneg] at hrt

/-- Inductive `L_2` membership of `X_k - x_{t_k}` and `V_k - v_{t_k}` along the trajectory. -/
theorem quicsort_uld_memLp_ind {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hh0 : 0 < h) (hh1 : h ≤ 1)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : Measurable[ℱ 0] X₀) (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hX₀_mem : MemLp (fun ω ↦ X₀ ω - x₀ ω) 2 P)
    (hloc_mem : ∀ k : ℕ,
      let t : ℕ → ℝ := fun j ↦ (j : ℝ) * h
      MemLp (fun ω ↦ phasePack d
        ((quicsortNext f γ u h (uldPos f γ u W x₀ v₀ (t k) ω)
            (uldVel f γ u W x₀ v₀ (t k) ω) (bmW W (t k) (t (k + 1)) ω)
            (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).1 -
          uldPos f γ u W x₀ v₀ (t (k + 1)) ω,
          (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ (t k) ω)
            (uldVel f γ u W x₀ v₀ (t k) ω) (bmW W (t k) (t (k + 1)) ω)
            (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).2 -
          uldVel f γ u W x₀ v₀ (t (k + 1)) ω)) 2 P) (k : ℕ) :
    let t : ℕ → ℝ := fun j ↦ (j : ℝ) * h
    let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k
    MemLp (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t k) ω) 2 P ∧
      MemLp (fun ω ↦ (Q ω).2 - uldVel f γ u W x₀ v₀ (t k) ω) 2 P := by
  intro t
  have hW' := hW.toIsStandardBrownianVec
  have hx₀_g : Measurable x₀ := hx₀.mono (ℱ.le 0) le_rfl
  have hv₀_g : Measurable v₀ := hv₀.mono (ℱ.le 0) le_rfl
  let tₙ : ℕ → ℝ≥0 := fun j ↦ ⟨(j : ℝ) * h, mul_nonneg (Nat.cast_nonneg j) hh0.le⟩
  let Qp := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω))
  let xp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ uldPos f γ u W x₀ v₀ (t j) ω
  let vp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ uldVel f γ u W x₀ v₀ (t j) ω
  have hQp_m : ∀ j, Measurable (Qp j) := fun j ↦
    (measurable_quicsortProcess_filtration ha2 hh0 hW hX₀ hv₀ j).mono (ℱ.le _) le_rfl
  have hxp_m : ∀ j, Measurable (xp j) := fun j ↦
    measurable_uldPos ha2 γ u hW.continuous_path (fun s ↦ hW'.measurable_eval s)
      hx₀_g hv₀_g (tₙ j).coe_nonneg
  have hvp_m : ∀ j, Measurable (vp j) := fun j ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun s ↦ hW'.measurable_eval s)
      hx₀_g hv₀_g (tₙ j).coe_nonneg
  induction k with
  | zero =>
      change MemLp (fun ω ↦ (Qp 0 ω).1 - xp 0 ω) 2 P ∧
        MemLp (fun ω ↦ (Qp 0 ω).2 - vp 0 ω) 2 P
      have h0x : (fun ω ↦ (Qp 0 ω).1 - xp 0 ω) = fun ω ↦ X₀ ω - x₀ ω := funext fun ω ↦ by
        simp [Qp, xp, t]
      have h0v : (fun ω ↦ (Qp 0 ω).2 - vp 0 ω) = 0 := funext fun ω ↦ by
        simp [Qp, vp, t]
      rw [h0x, h0v]
      exact ⟨hX₀_mem, MemLp.zero⟩
  | succ k ih =>
      change MemLp (fun ω ↦ (Qp (k + 1) ω).1 - xp (k + 1) ω) 2 P ∧
        MemLp (fun ω ↦ (Qp (k + 1) ω).2 - vp (k + 1) ω) 2 P
      have hsub_t : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
      have hlt : (tₙ k : ℝ) < t (k + 1) := by
        change (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h; push_cast; linarith
      have hstep := quicsort_step_coord_contract ha1 ha2 hγ hu hh0 hh1
        (measurable_fst.comp (hQp_m k)).aestronglyMeasurable
        (measurable_snd.comp (hQp_m k)).aestronglyMeasurable
        (hxp_m k).aestronglyMeasurable (hvp_m k).aestronglyMeasurable
        (measurable_bmW hW' (tₙ k) hlt).aestronglyMeasurable
        (measurable_bmH hW' (tₙ k) hlt).aestronglyMeasurable
        (measurable_bmK hW' (tₙ k) hlt).aestronglyMeasurable ih.1 ih.2
      have herr := memLp_phaseFst_snd_of_phasePack (hloc_mem k)
      have hQp_succ : Qp (k + 1) = fun ω ↦ quicsortNext f γ u h (Qp k ω).1 (Qp k ω).2
          (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
          (bmK W (t k) (t (k + 1)) ω) :=
        funext fun ω ↦ by simp [Qp, quicsortProcess_succ, hsub_t]
      rw [hQp_succ]
      have hX_split : (fun ω ↦ (quicsortNext f γ u h (Qp k ω).1 (Qp k ω).2
          (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
          (bmK W (t k) (t (k + 1)) ω)).1 - xp (k + 1) ω) =
          fun ω ↦ ((quicsortNext f γ u h (Qp k ω).1 (Qp k ω).2 (bmW W (t k) (t (k + 1)) ω)
            (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).1 -
            (quicsortNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
              (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).1) +
            ((quicsortNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
              (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).1 - xp (k + 1) ω) :=
        funext fun ω ↦ by abel
      have hV_split : (fun ω ↦ (quicsortNext f γ u h (Qp k ω).1 (Qp k ω).2
          (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
          (bmK W (t k) (t (k + 1)) ω)).2 - vp (k + 1) ω) =
          fun ω ↦ ((quicsortNext f γ u h (Qp k ω).1 (Qp k ω).2 (bmW W (t k) (t (k + 1)) ω)
            (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).2 -
            (quicsortNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
              (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).2) +
            ((quicsortNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
              (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).2 - vp (k + 1) ω) :=
        funext fun ω ↦ by abel
      rw [hX_split, hV_split]
      exact ⟨hstep.1.add herr.1, hstep.2.1.add herr.2⟩

/-- Unconditional `L_2` Cauchy-Schwarz bound `∫ ⟪y, z⟫ ∂P ≤ ‖y‖_{L_2} * ‖z‖_{L_2}`. -/
theorem integral_inner_le_lpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {y z : Ω → EuclideanSpace ℝ (Fin N)}
    (hy_lp : MemLp y 2 P) (hz_lp : MemLp z 2 P) :
    ∫ ω, ⟪y ω, z ω⟫ ∂P ≤ lpNorm y 2 P * lpNorm z 2 P := by
  have hint_prod : Integrable (fun ω ↦ ‖y ω‖ * ‖z ω‖) P := hy_lp.norm.integrable_mul hz_lp.norm
  have hint_inn : Integrable (fun ω ↦ ⟪y ω, z ω⟫) P :=
    hint_prod.mono' (hy_lp.aestronglyMeasurable.inner hz_lp.aestronglyMeasurable)
      (.of_forall fun ω ↦ abs_real_inner_le_norm (y ω) (z ω))
  refine (integral_mono hint_inn hint_prod fun ω ↦ real_inner_le_norm _ _).trans ?_
  have hy2 : MemLp (fun ω ↦ ‖y ω‖) (2 * (1 : ℝ≥0∞)) P := by simpa using hy_lp.norm
  have hz2 : MemLp (fun ω ↦ ‖z ω‖) (2 * (1 : ℝ≥0∞)) P := by simpa using hz_lp.norm
  have hmul := lpNorm_le_mul_lpNorm_two_mul (p := 1) (C := 1) zero_le_one
    (hy_lp.norm.aestronglyMeasurable.mul hz_lp.norm.aestronglyMeasurable) hy2 hz2
    (fun ω ↦ by
      change ‖‖y ω‖ * ‖z ω‖‖ ≤ 1 * ‖‖y ω‖‖ * ‖‖z ω‖‖
      rw [norm_norm, norm_norm, one_mul,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  have hmul2 : lpNorm (fun ω ↦ ‖y ω‖ * ‖z ω‖) 1 P ≤ lpNorm y 2 P * lpNorm z 2 P := by
    have h2 := hmul.2
    simp only [one_mul, mul_one] at h2
    change lpNorm (fun ω ↦ ‖y ω‖ * ‖z ω‖) 1 P ≤
        lpNorm (fun ω ↦ ‖y ω‖) 2 P * lpNorm (fun ω ↦ ‖z ω‖) 2 P at h2
    rwa [lpNorm_norm hy_lp.aestronglyMeasurable, lpNorm_norm hz_lp.aestronglyMeasurable] at h2
  have h1 : lpNorm (fun ω ↦ ‖y ω‖ * ‖z ω‖) 1 P = ∫ ω, ‖y ω‖ * ‖z ω‖ ∂P := by
    rw [lpNorm_one_eq_integral_norm hint_prod.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact h1.symm.trans_le hmul2

/-- Elementary subadditivity `√(a + b + c) ≤ √a + √b + √c` for nonnegative reals. -/
theorem sqrt_add3_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc,
    Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]

/-- Almost-sure congruence of `quicsortProcess` under initial-value changes. -/
theorem quicsortProcess_ae_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ) (t : ℕ → ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {X₀ X₀' v₀ v₀' : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : X₀ =ᵐ[P] X₀') (hv : v₀ =ᵐ[P] v₀') (n : ℕ) :
    quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n =ᵐ[P]
      quicsortProcess f γ u t W (fun ω ↦ (X₀' ω, v₀' ω)) n := by
  filter_upwards [hX, hv] with ω hXω hvω
  induction n with
  | zero => simp [quicsortProcess_zero, hXω, hvω]
  | succ k ih =>
      simp only [quicsortProcess_succ]
      rw [ih]

/-- Filtered linear global `L_2` phase-space error bound used for orders 1 and 2. -/
theorem global_linear_filtered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : Measurable[ℱ 0] X₀) (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hX₀_mem : MemLp (fun ω ↦ X₀ ω - x₀ ω) 2 P)
    {Cs B : ℝ} (hCs : 0 ≤ Cs) (hB_eq : B = Cs * h)
    (hloc : ∀ (t₀ : ℝ≥0) (t₁ : ℝ), (t₀ : ℝ) < t₁ → t₁ - t₀ = h →
      let err := fun ω ↦ phasePack d
        ((quicsortNext f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
            (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
          uldPos f γ u W x₀ v₀ t₁ ω,
          (quicsortNext f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
            (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2 -
          uldVel f γ u W x₀ v₀ t₁ ω)
      MemLp err 2 P ∧ lpNorm err 2 P ≤ B) (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
    let α := quicsortContractRate γ u m M₁ 0 h
    (MemLp (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ∧
      MemLp (fun ω ↦ (Q ω).2 - uldVel f γ u W x₀ v₀ (t n) ω) 2 P) ∧
    lpNorm (fun ω ↦ phasePack d
        ((Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω,
          (Q ω).2 - uldVel f γ u W x₀ v₀ (t n) ω)) 2 P ≤
      coordCondNum 0 γ * Real.exp (-((n : ℝ) * α * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
        coordCondNum 0 γ * (Cs / α) := by
  intro t Q α
  have hW' := hW.toIsStandardBrownianVec
  have hh1 : h ≤ 1 := hh_le.trans (quicsortMaxStep_le_one γ u m M₁)
  have hβ_pos := globalErrBeta_pos_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam
  have hα_pos : 0 < α :=
    lt_of_lt_of_le hβ_pos (quicsortContractRate_ge_half_of_gamma_sq hγ hu ha1.pos ha2.nonneg
      hgam hh_le)
  have hαh : α * h ≤ 1 / 2 :=
    quicsortContractRate_mul_le_half_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam hh0.le hh_le
  have hx₀_g : Measurable x₀ := hx₀.mono (ℱ.le 0) le_rfl
  have hv₀_g : Measurable v₀ := hv₀.mono (ℱ.le 0) le_rfl
  let tₙ : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * h, mul_nonneg (Nat.cast_nonneg k) hh0.le⟩
  let Qp := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω))
  let xp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ uldPos f γ u W x₀ v₀ (t k) ω
  let vp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ uldVel f γ u W x₀ v₀ (t k) ω
  have hQp_m : ∀ k, Measurable (Qp k) := fun k ↦
    (measurable_quicsortProcess_filtration ha2 hh0 hW hX₀ hv₀ k).mono (ℱ.le _) le_rfl
  have hxp_m : ∀ k, Measurable (xp k) := fun k ↦
    measurable_uldPos ha2 γ u hW.continuous_path (fun s ↦ hW'.measurable_eval s)
      hx₀_g hv₀_g (tₙ k).coe_nonneg
  have hvp_m : ∀ k, Measurable (vp k) := fun k ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun s ↦ hW'.measurable_eval s)
      hx₀_g hv₀_g (tₙ k).coe_nonneg
  have hloc_step : ∀ k : ℕ,
      let err := fun ω ↦ phasePack d
        ((quicsortNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
            (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).1 - xp (k + 1) ω,
          (quicsortNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
            (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).2 - vp (k + 1) ω)
      MemLp err 2 P ∧ lpNorm err 2 P ≤ B := fun k ↦ by
    have hsub_t : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
    have htn : (tₙ k : ℝ) = t k := NNReal.coe_mk _ _
    have hlt : (tₙ k : ℝ) < t (k + 1) := by
      change (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h; push_cast; linarith
    have hsub_nn : t (k + 1) - (tₙ k : ℝ) = h := by rw [htn]; exact hsub_t
    have hl := hloc (tₙ k) (t (k + 1)) hlt hsub_nn
    dsimp only at hl
    rw [htn, hsub_t] at hl
    exact hl
  have hmem_ind := quicsort_uld_memLp_ind ha1 ha2 hγ hu.le hh0 hh1 hW hX₀ hx₀ hv₀ hX₀_mem
    (fun k ↦ (hloc_step k).1)
  let eTilde : ℕ → ℝ := fun k ↦
    lpNorm (fun ω ↦ coordTransform 0 γ (phasePack d ((Qp k ω).1 - xp k ω, (Qp k ω).2 - vp k ω)))
      2 P
  have heTilde_step :
      ∀ k, eTilde (k + 1) ≤ Real.sqrt (1 - 2 * α * h) * eTilde k + coordSigmaMax 0 γ * B := by
    intro k
    have hsub_t : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
    have hlt : (tₙ k : ℝ) < t (k + 1) := by
      change (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h; push_cast; linarith
    let Qhat : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun ω ↦
      quicsortNext f γ u h (xp k ω) (vp k ω)
        (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)
    let yTilde : Ω → EuclideanSpace ℝ (Fin (d + d)) := fun ω ↦
      coordTransform 0 γ
        (phasePack d ((Qp (k + 1) ω).1 - (Qhat ω).1, (Qp (k + 1) ω).2 - (Qhat ω).2))
    let yHat : Ω → EuclideanSpace ℝ (Fin (d + d)) := fun ω ↦
      coordTransform 0 γ (phasePack d ((Qhat ω).1 - xp (k + 1) ω, (Qhat ω).2 - vp (k + 1) ω))
    have hy_eq : (fun ω ↦ coordTransform 0 γ
        (phasePack d ((Qp (k + 1) ω).1 - xp (k + 1) ω, (Qp (k + 1) ω).2 - vp (k + 1) ω))) =
        fun ω ↦ yTilde ω + yHat ω := funext fun ω ↦ by
      dsimp only [yTilde, yHat]; rw [← map_add, ← map_add]; congr 1; ext; simp
    have hQ1_m : AEStronglyMeasurable (fun ω ↦ (Qp k ω).1) P :=
      (measurable_fst.comp (hQp_m k)).aestronglyMeasurable
    have hQ2_m : AEStronglyMeasurable (fun ω ↦ (Qp k ω).2) P :=
      (measurable_snd.comp (hQp_m k)).aestronglyMeasurable
    have hbmW_m : AEStronglyMeasurable (bmW W (t k) (t (k + 1))) P :=
      (measurable_bmW hW' (tₙ k) hlt).aestronglyMeasurable
    have hbmH_m : AEStronglyMeasurable (bmH W (t k) (t (k + 1))) P :=
      (measurable_bmH hW' (tₙ k) hlt).aestronglyMeasurable
    have hbmK_m : AEStronglyMeasurable (bmK W (t k) (t (k + 1))) P :=
      (measurable_bmK hW' (tₙ k) hlt).aestronglyMeasurable
    have hstep := quicsort_step_coord_contract ha1 ha2 hγ hu.le hh0 hh1
      hQ1_m hQ2_m (hxp_m k).aestronglyMeasurable (hvp_m k).aestronglyMeasurable
      hbmW_m hbmH_m hbmK_m (hmem_ind k).1 (hmem_ind k).2
    have hQp_succ : ∀ ω, Qp (k + 1) ω = quicsortNext f γ u h (Qp k ω).1 (Qp k ω).2
        (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
        (bmK W (t k) (t (k + 1)) ω) := fun ω ↦ by
      simp [Qp, quicsortProcess_succ, hsub_t]
    have hyTilde_mem : MemLp yTilde 2 P := by
      have h1 := hstep.1
      have h2 := hstep.2.1
      dsimp only at h1 h2
      simp_rw [← hQp_succ] at h1 h2
      exact (lpNorm_coordTransform_bounds 0 γ (lpNorm_phasePack_le h1 h2).1).1
    have hyTilde_bd : lpNorm yTilde 2 P ≤ Real.sqrt (1 - 2 * α * h) * eTilde k := by
      have h2 := hstep.2.2
      dsimp only at h2
      simp_rw [← hQp_succ] at h2
      exact h2
    have hyHat_b := lpNorm_coordTransform_bounds 0 γ (hloc_step k).1
    have hyHat_bd : lpNorm yHat 2 P ≤ coordSigmaMax 0 γ * B :=
      hyHat_b.2.2.trans (mul_le_mul_of_nonneg_left (hloc_step k).2 (coordSigmaMax_nonneg 0 γ))
    have htri := lpNorm_memLp_add one_le_two hyTilde_mem hyHat_b.1 hyTilde_bd hyHat_bd
    change lpNorm (fun ω ↦ coordTransform 0 γ
        (phasePack d ((Qp (k + 1) ω).1 - xp (k + 1) ω, (Qp (k + 1) ω).2 - vp (k + 1) ω))) 2 P ≤ _
    rw [hy_eq]
    exact htri.2
  have hrec := global_recurrence_linear (e := eTilde) hα_pos hh0 hαh
    (mul_nonneg (coordSigmaMax_nonneg 0 γ) (hB_eq ▸ mul_nonneg hCs hh0.le))
    (fun _ ↦ lpNorm_nonneg) heTilde_step n
  have h0_mem : MemLp (fun ω ↦ phasePack d ((Qp 0 ω).1 - xp 0 ω, (Qp 0 ω).2 - vp 0 ω)) 2 P :=
    (lpNorm_phasePack_le (hmem_ind 0).1 (hmem_ind 0).2).1
  have heTilde_0 : eTilde 0 ≤ coordSigmaMax 0 γ * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P := by
    have h0_lp := (lpNorm_coordTransform_bounds 0 γ h0_mem).2.2
    have h0_eq : (fun ω ↦ phasePack d ((Qp 0 ω).1 - xp 0 ω, (Qp 0 ω).2 - vp 0 ω)) =
        fun ω ↦ phasePack d (X₀ ω - x₀ ω, 0) := funext fun ω ↦ by simp [Qp, xp, vp, t]
    rw [h0_eq, lpNorm_phasePack_zero_right hX₀_mem] at h0_lp
    exact h0_lp
  have hn_mem : MemLp (fun ω ↦ phasePack d ((Qp n ω).1 - xp n ω, (Qp n ω).2 - vp n ω)) 2 P :=
    (lpNorm_phasePack_le (hmem_ind n).1 (hmem_ind n).2).1
  have hen_low := (lpNorm_coordTransform_bounds 0 γ hn_mem).2.1
  have hmin_pos : 0 < coordSigmaMin 0 γ := coordSigmaMin_pos hγ.ne
  have hdiv : lpNorm (fun ω ↦ phasePack d ((Qp n ω).1 - xp n ω, (Qp n ω).2 - vp n ω)) 2 P ≤
      eTilde n / coordSigmaMin 0 γ := (le_div_iff₀' hmin_pos).mpr hen_low
  have heTilde_bd : eTilde n ≤ coordSigmaMax 0 γ * Real.exp (-((n : ℝ) * α * h)) *
        lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P + coordSigmaMax 0 γ * (Cs / α) := by
    refine hrec.trans ?_
    have h1 : Real.exp (-((n : ℝ) * α * h)) * eTilde 0 ≤
        coordSigmaMax 0 γ * Real.exp (-((n : ℝ) * α * h)) *
          lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P := by
      calc Real.exp (-((n : ℝ) * α * h)) * eTilde 0
          ≤ Real.exp (-((n : ℝ) * α * h)) * (coordSigmaMax 0 γ *
              lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P) :=
            mul_le_mul_of_nonneg_left heTilde_0 (Real.exp_pos _).le
        _ = _ := by ring
    have h2 : coordSigmaMax 0 γ * B / (α * h) = coordSigmaMax 0 γ * (Cs / α) := by
      rw [hB_eq]; field_simp [hα_pos.ne', hh0.ne']
    linarith
  refine ⟨hmem_ind n, hdiv.trans ((div_le_div_of_nonneg_right heTilde_bd hmin_pos.le).trans_eq ?_)⟩
  rw [coordCondNum_def]
  ring

end FilteredLinearBounds

end Papers.arxiv_2508_16485

end
