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

public import Papers.arxiv_2508_16485.LangevinGlobalBounds
public import Papers.arxiv_2508_16485.QuicsortTaylorExpansion
public import Papers.arxiv_2508_16485.UldRemainderBounds

/-!
# QUICSORT Remainder Constants and `L_p` Stage/Integral Remainder Bounds

This module defines the explicit Appendix C QUICSORT remainder constants (`quicsortRemCX1`–`3`,
`quicsortRemCV1`–`3`) and proves stationary `L_2`, `L_4`, and `L_6` bounds for the Brownian stage
combinations (`H + 6 K`, `W - 12 K`, `V^{(1)}`, `L^{(±)}`, `P`) and the six Taylor integral
remainders (`I_1..I_3`, `Ĩ_1..Ĩ_3`, `∇² f(X) I_1^{(-)}`), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».quicsortRemCX1`..`quicsortRemCX3`,
  `Papers.«arxiv-2508.16485».quicsortRemCV1`..`quicsortRemCV3`: explicit remainder constants.
* `Papers.«arxiv-2508.16485».lpNorm_bmH_add_six_bmK_le`,
  `Papers.«arxiv-2508.16485».lpNorm_bmW_sub_twelve_bmK_le`,
  `Papers.«arxiv-2508.16485».lpNorm_quicsortV1_le`,
  `Papers.«arxiv-2508.16485».lpNorm_quicsortL_le`,
  `Papers.«arxiv-2508.16485».lpNorm_quicsortP_le`: `L_{2p}` stage bounds (`p = 1, 2, 3`).
* `Papers.«arxiv-2508.16485».lpNorm_quicsortI1_le`, `lpNorm_quicsortI2_le`,
  `lpNorm_quicsortI3_le`, `lpNorm_quicsortITilde1_le`, `lpNorm_quicsortITilde2_le`,
  `lpNorm_quicsortITilde3_le`, `lpNorm_hessian_quicsortI1_le`: `L_2` integral remainder bounds.

## Source correspondence

* `thm:QUICSORT_remainder_bounds` (`eq:QUICSORT_remainder_strong_bounds_1`–`3` and proof display
  equations lines 1672–1715) in Appendix C of `arXiv:2508.16485v1`.

## Formalization notes

* Line 1740 / 1744: drops the `σ` factor on `γ σ u M₁` in `C_X^{(3)}`; `quicsortRemCX3` includes
  `γ * uldSigma γ u * u * M₁`.
* Line 1762: writes `/ 60` instead of `/ 120` in the `σ u^{1.5} M₂` term (so `L1765` rounds a true
  coefficient `< 1` as if `> 1`).
* Lines 1781, 1784, 1793: drops one factor of `M₁` in `‖∇² f(X_n) I_1^{(-)}‖₂ ≤ M₁² ‖L_n^{(-)}‖₂`;
  `quicsortRemCV3` uses the exact `M₁ ^ 2` terms.
* Lines 1789, 1790, 1796: drops `u ^ 2` in the `M₁ ^ 2 M₂` terms coming from `‖Ĩ_2‖₂`;
  `quicsortRemCV3` uses the exact `u ^ 4` and `σ * u ^ 3 * √u` terms.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Explicit QUICSORT Remainder Constants -/

section Constants

/-- First-order QUICSORT position remainder constant `C_X^{(1)}` (`L1726`). -/
def quicsortRemCX1 (γ u M₁ : ℝ) : ℝ :=
  let σ := uldSigma γ u
  γ * Real.sqrt u + γ * σ + u * Real.sqrt M₁ + u * Real.sqrt u * M₁ + σ * u * M₁ +
    u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 + σ * u ^ 2 * M₁ ^ 2

theorem quicsortRemCX1_def (γ u M₁ : ℝ) :
    quicsortRemCX1 γ u M₁ =
      γ * Real.sqrt u + γ * uldSigma γ u + u * Real.sqrt M₁ + u * Real.sqrt u * M₁ +
        uldSigma γ u * u * M₁ + u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2 := by rw [quicsortRemCX1]

theorem quicsortRemCX1_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M₁) :
    0 < quicsortRemCX1 γ u M₁ := by
  rw [quicsortRemCX1_def]
  have h1 : 0 < γ * Real.sqrt u := mul_pos hγ (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ * uldSigma γ u + u * Real.sqrt M₁ + u * Real.sqrt u * M₁ +
      uldSigma γ u * u * M₁ + u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
      uldSigma γ u * u ^ 2 * M₁ ^ 2 := by
    have := uldSigma_nonneg (γ := γ) (u := u); positivity
  linarith

/-- Second-order QUICSORT position remainder constant `C_X^{(2)}` (`L1733`). -/
def quicsortRemCX2 (γ u M₁ : ℝ) : ℝ :=
  let σ := uldSigma γ u
  γ ^ 2 * Real.sqrt u + γ ^ 2 * σ + γ * u * Real.sqrt M₁ + u * Real.sqrt u * M₁ +
    σ * u * M₁ + u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 + σ * u ^ 2 * M₁ ^ 2

theorem quicsortRemCX2_def (γ u M₁ : ℝ) :
    quicsortRemCX2 γ u M₁ =
      γ ^ 2 * Real.sqrt u + γ ^ 2 * uldSigma γ u + γ * u * Real.sqrt M₁ +
        u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ + u ^ 2 * M₁ * Real.sqrt M₁ +
        u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2 := by rw [quicsortRemCX2]

theorem quicsortRemCX2_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M₁) :
    0 < quicsortRemCX2 γ u M₁ := by
  rw [quicsortRemCX2_def]
  have h1 : 0 < γ ^ 2 * Real.sqrt u := mul_pos (sq_pos_of_pos hγ) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ ^ 2 * uldSigma γ u + γ * u * Real.sqrt M₁ + u * Real.sqrt u * M₁ +
      uldSigma γ u * u * M₁ + u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
      uldSigma γ u * u ^ 2 * M₁ ^ 2 := by
    have := uldSigma_nonneg (γ := γ) (u := u); positivity
  linarith

/-- Third-order QUICSORT position remainder constant `C_X^{(3)}` (`L1744–1745`, restoring the
`σ` factor on `γ σ u M₁`). -/
def quicsortRemCX3 (γ u M₁ M₂ : ℝ) : ℝ :=
  let σ := uldSigma γ u
  γ ^ 3 * Real.sqrt u + γ ^ 3 * σ + γ ^ 2 * u * Real.sqrt M₁ + γ * u * Real.sqrt u * M₁ +
    γ * σ * u * M₁ + u ^ 2 * M₂ + σ * u * Real.sqrt u * M₂ + σ ^ 2 * u * M₂ +
    u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 + σ * u ^ 2 * M₁ ^ 2

theorem quicsortRemCX3_def (γ u M₁ M₂ : ℝ) :
    quicsortRemCX3 γ u M₁ M₂ =
      γ ^ 3 * Real.sqrt u + γ ^ 3 * uldSigma γ u + γ ^ 2 * u * Real.sqrt M₁ +
        γ * u * Real.sqrt u * M₁ + γ * uldSigma γ u * u * M₁ + u ^ 2 * M₂ +
        uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2 := by rw [quicsortRemCX3]

theorem quicsortRemCX3_pos {γ u M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) : 0 < quicsortRemCX3 γ u M₁ M₂ := by
  rw [quicsortRemCX3_def]
  have h1 : 0 < γ ^ 3 * Real.sqrt u := mul_pos (pow_pos hγ 3) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ ^ 3 * uldSigma γ u + γ ^ 2 * u * Real.sqrt M₁ + γ * u * Real.sqrt u * M₁ +
      γ * uldSigma γ u * u * M₁ + u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ +
      uldSigma γ u ^ 2 * u * M₂ + u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
      uldSigma γ u * u ^ 2 * M₁ ^ 2 := by
    have := uldSigma_nonneg (γ := γ) (u := u); positivity
  linarith

/-- First-order QUICSORT momentum remainder constant `C_V^{(1)}` (`L1755`). -/
def quicsortRemCV1 (γ u M₁ : ℝ) : ℝ :=
  let σ := uldSigma γ u
  γ ^ 2 * Real.sqrt u + γ ^ 2 * σ + γ * u * Real.sqrt M₁ + u * Real.sqrt u * M₁ +
    σ * u * M₁ + u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 + σ * u ^ 2 * M₁ ^ 2

theorem quicsortRemCV1_def (γ u M₁ : ℝ) :
    quicsortRemCV1 γ u M₁ =
      γ ^ 2 * Real.sqrt u + γ ^ 2 * uldSigma γ u + γ * u * Real.sqrt M₁ +
        u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ + u ^ 2 * M₁ * Real.sqrt M₁ +
        u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2 := by rw [quicsortRemCV1]

theorem quicsortRemCV1_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M₁) :
    0 < quicsortRemCV1 γ u M₁ := by
  rw [quicsortRemCV1_def]
  have h1 : 0 < γ ^ 2 * Real.sqrt u := mul_pos (sq_pos_of_pos hγ) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ ^ 2 * uldSigma γ u + γ * u * Real.sqrt M₁ + u * Real.sqrt u * M₁ +
      uldSigma γ u * u * M₁ + u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
      uldSigma γ u * u ^ 2 * M₁ ^ 2 := by
    have := uldSigma_nonneg (γ := γ) (u := u); positivity
  linarith

/-- Second-order QUICSORT momentum remainder constant `C_V^{(2)}` (`L1765–1766`). -/
def quicsortRemCV2 (γ u M₁ M₂ : ℝ) : ℝ :=
  let σ := uldSigma γ u
  γ ^ 3 * Real.sqrt u + γ ^ 3 * σ + γ ^ 2 * u * Real.sqrt M₁ + γ * u * Real.sqrt u * M₁ +
    γ * σ * u * M₁ + u ^ 2 * M₂ + σ * u * Real.sqrt u * M₂ + σ ^ 2 * u * M₂ +
    u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 + σ * u ^ 2 * M₁ ^ 2

theorem quicsortRemCV2_def (γ u M₁ M₂ : ℝ) :
    quicsortRemCV2 γ u M₁ M₂ =
      γ ^ 3 * Real.sqrt u + γ ^ 3 * uldSigma γ u + γ ^ 2 * u * Real.sqrt M₁ +
        γ * u * Real.sqrt u * M₁ + γ * uldSigma γ u * u * M₁ + u ^ 2 * M₂ +
        uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2 := by rw [quicsortRemCV2]

theorem quicsortRemCV2_pos {γ u M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) : 0 < quicsortRemCV2 γ u M₁ M₂ := by
  rw [quicsortRemCV2_def]
  have h1 : 0 < γ ^ 3 * Real.sqrt u := mul_pos (pow_pos hγ 3) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ ^ 3 * uldSigma γ u + γ ^ 2 * u * Real.sqrt M₁ + γ * u * Real.sqrt u * M₁ +
      γ * uldSigma γ u * u * M₁ + u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ +
      uldSigma γ u ^ 2 * u * M₂ + u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
      uldSigma γ u * u ^ 2 * M₁ ^ 2 := by
    have := uldSigma_nonneg (γ := γ) (u := u); positivity
  linarith

/-- Third-order QUICSORT momentum remainder constant `C_V^{(3)}` (`L1793–1797`, restoring the
dropped `M₁` factors on `u^{2.5} M₁²`, `σ u² M₁²` and `u²` factors on `u⁴ M₁² M₂`,
`σ u^{3.5} M₁² M₂`). -/
def quicsortRemCV3 (γ u M₁ M₂ M₃ : ℝ) : ℝ :=
  let σ := uldSigma γ u
  γ ^ 4 * Real.sqrt u + γ ^ 4 * σ + γ ^ 3 * u * Real.sqrt M₁ + γ ^ 2 * u * Real.sqrt u * M₁ +
    γ ^ 2 * σ * u * M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 + σ * u ^ 2 * M₁ ^ 2 +
    γ * u ^ 2 * M₂ + γ * σ * u * Real.sqrt u * M₂ + σ ^ 2 * u * M₂ +
    u ^ 2 * Real.sqrt u * M₃ + σ * u ^ 2 * M₃ + σ ^ 2 * u * Real.sqrt u * M₃ + σ ^ 3 * u * M₃ +
    γ * u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ +
    σ * u ^ 2 * Real.sqrt M₁ * M₂ + u ^ 3 * M₁ * M₂ + σ * u ^ 2 * Real.sqrt u * M₁ * M₂ +
    σ ^ 2 * u ^ 2 * M₁ * M₂ + u ^ 3 * Real.sqrt u * M₁ * Real.sqrt M₁ * M₂ +
    σ * u ^ 3 * M₁ * Real.sqrt M₁ * M₂ + u ^ 4 * M₁ ^ 2 * M₂ +
    σ * u ^ 3 * Real.sqrt u * M₁ ^ 2 * M₂ + σ ^ 2 * u ^ 3 * M₁ ^ 2 * M₂

theorem quicsortRemCV3_def (γ u M₁ M₂ M₃ : ℝ) :
    quicsortRemCV3 γ u M₁ M₂ M₃ =
      γ ^ 4 * Real.sqrt u + γ ^ 4 * uldSigma γ u + γ ^ 3 * u * Real.sqrt M₁ +
        γ ^ 2 * u * Real.sqrt u * M₁ + γ ^ 2 * uldSigma γ u * u * M₁ +
        u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2 +
        γ * u ^ 2 * M₂ + γ * uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
        u ^ 2 * Real.sqrt u * M₃ + uldSigma γ u * u ^ 2 * M₃ +
        uldSigma γ u ^ 2 * u * Real.sqrt u * M₃ + uldSigma γ u ^ 3 * u * M₃ +
        γ * u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ +
        uldSigma γ u * u ^ 2 * Real.sqrt M₁ * M₂ + u ^ 3 * M₁ * M₂ +
        uldSigma γ u * u ^ 2 * Real.sqrt u * M₁ * M₂ + uldSigma γ u ^ 2 * u ^ 2 * M₁ * M₂ +
        u ^ 3 * Real.sqrt u * M₁ * Real.sqrt M₁ * M₂ +
        uldSigma γ u * u ^ 3 * M₁ * Real.sqrt M₁ * M₂ + u ^ 4 * M₁ ^ 2 * M₂ +
        uldSigma γ u * u ^ 3 * Real.sqrt u * M₁ ^ 2 * M₂ +
        uldSigma γ u ^ 2 * u ^ 3 * M₁ ^ 2 * M₂ := by rw [quicsortRemCV3]

theorem quicsortRemCV3_pos {γ u M₁ M₂ M₃ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) : 0 < quicsortRemCV3 γ u M₁ M₂ M₃ := by
  rw [quicsortRemCV3_def]
  have h1 : 0 < γ ^ 4 * Real.sqrt u := mul_pos (pow_pos hγ 4) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ ^ 4 * uldSigma γ u + γ ^ 3 * u * Real.sqrt M₁ +
      γ ^ 2 * u * Real.sqrt u * M₁ + γ ^ 2 * uldSigma γ u * u * M₁ +
      u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2 +
      γ * u ^ 2 * M₂ + γ * uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
      u ^ 2 * Real.sqrt u * M₃ + uldSigma γ u * u ^ 2 * M₃ +
      uldSigma γ u ^ 2 * u * Real.sqrt u * M₃ + uldSigma γ u ^ 3 * u * M₃ +
      γ * u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ +
      uldSigma γ u * u ^ 2 * Real.sqrt M₁ * M₂ + u ^ 3 * M₁ * M₂ +
      uldSigma γ u * u ^ 2 * Real.sqrt u * M₁ * M₂ + uldSigma γ u ^ 2 * u ^ 2 * M₁ * M₂ +
      u ^ 3 * Real.sqrt u * M₁ * Real.sqrt M₁ * M₂ +
      uldSigma γ u * u ^ 3 * M₁ * Real.sqrt M₁ * M₂ + u ^ 4 * M₁ ^ 2 * M₂ +
      uldSigma γ u * u ^ 3 * Real.sqrt u * M₁ ^ 2 * M₂ +
      uldSigma γ u ^ 2 * u ^ 3 * M₁ ^ 2 * M₂ := by
    have := uldSigma_nonneg (γ := γ) (u := u); positivity
  linarith

end Constants

/-! ### Numeric Helpers and Stage `L_{2p}` Bounds -/

section StageBounds

private lemma rpow_le_rat_of_pow_le {a b : ℝ} (_ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k)
    (hpow : a ^ k ≤ b ^ k) (hb : 0 ≤ b) : a ≤ b := by
  by_contra! hlt
  have hlt_pow : b ^ k < a ^ k := pow_lt_pow_left₀ hlt hb (by omega)
  linarith

private lemma three_quarter_root_le : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 / 3 := by
  have hpow : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine rpow_le_rat_of_pow_le (Real.rpow_nonneg (by norm_num) _) (k := 4) (by decide)
    ?_ (by norm_num)
  rw [hpow]; norm_num

private lemma fifteen_sixth_root_le : (15 : ℝ) ^ (1 / 6 : ℝ) ≤ 8 / 5 := by
  have hpow : ((15 : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = 15 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine rpow_le_rat_of_pow_le (Real.rpow_nonneg (by norm_num) _) (k := 6) (by decide)
    ?_ (by norm_num)
  rw [hpow]; norm_num

private lemma sqrt_one_div_twelve_le : Real.sqrt ((1 / 12 : ℝ)) ≤ 1 / 3 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

private lemma six_mul_sqrt_one_div_720_le : 6 * Real.sqrt ((1 / 720 : ℝ)) ≤ 1 / 4 := by
  have h36 : (6 : ℝ) = Real.sqrt 36 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 6 * Real.sqrt ((1 / 720 : ℝ)) = Real.sqrt (36 / 720) := by
    rw [h36, ← Real.sqrt_mul (by norm_num)]; ring_nf
  rw [h1, Real.sqrt_le_left (by norm_num)]; norm_num

private lemma twelve_mul_sqrt_one_div_720_le : 12 * Real.sqrt ((1 / 720 : ℝ)) ≤ 1 / 2 := by
  have h144 : (12 : ℝ) = Real.sqrt 144 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 12 * Real.sqrt ((1 / 720 : ℝ)) = Real.sqrt (144 / 720) := by
    rw [h144, ← Real.sqrt_mul (by norm_num)]; ring_nf
  rw [h1, Real.sqrt_le_left (by norm_num)]; norm_num

private lemma lpNorm_bmH_add_six_bmK_base {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) {p : ℕ} (hp : 1 ≤ p) :
    MemLp (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)
        ((2 * p : ℕ) : ℝ≥0∞) P ∧
      lpNorm (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)
          ((2 * p : ℕ) : ℝ≥0∞) P ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) *
          (7 / 12 : ℝ) * Real.sqrt (d * (t₁ - t₀)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ((2 * p : ℕ) : ℝ≥0∞) := by
    have : 1 ≤ 2 * p := by omega
    exact_mod_cast this
  have hmemH := memLp_bmH hW t₀ hlt (2 * p)
  have hmemK := memLp_bmK hW t₀ hlt (2 * p)
  have h6K := lpNorm_memLp_smul (6 : ℝ) hmemK (lpNorm_bmK_le hW t₀ hlt hp)
  have hadd := lpNorm_memLp_add hp1 hmemH h6K.1 (lpNorm_bmH_le hW t₀ hlt hp) h6K.2
  refine ⟨hadd.1, hadd.2.trans ?_⟩
  set C := (Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))
  set r := Real.sqrt (d * (t₁ - t₀))
  have hC : 0 ≤ C := by positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h1 : Real.sqrt ((1 / 12 : ℝ) * d * (t₁ - t₀)) = Real.sqrt (1 / 12) * r := by
    rw [show (1 / 12 : ℝ) * d * (t₁ - t₀) = (1 / 12) * (d * (t₁ - t₀)) by ring,
      Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt ((1 / 720 : ℝ) * d * (t₁ - t₀)) = Real.sqrt (1 / 720) * r := by
    rw [show (1 / 720 : ℝ) * d * (t₁ - t₀) = (1 / 720) * (d * (t₁ - t₀)) by ring,
      Real.sqrt_mul (by norm_num)]
  rw [h1, h2, show |(6 : ℝ)| = 6 by norm_num]
  have hlin : Real.sqrt (1 / 12) + 6 * Real.sqrt (1 / 720) ≤ 7 / 12 := by
    linarith [sqrt_one_div_twelve_le, six_mul_sqrt_one_div_720_le]
  calc C * (Real.sqrt (1 / 12) * r) + 6 * (C * (Real.sqrt (1 / 720) * r))
      = (C * r) * (Real.sqrt (1 / 12) + 6 * Real.sqrt (1 / 720)) := by ring
    _ ≤ (C * r) * (7 / 12) := mul_le_mul_of_nonneg_left hlin (mul_nonneg hC hr)
    _ = C * (7 / 12) * r := by ring

private lemma lpNorm_bmW_sub_twelve_bmK_base {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) {p : ℕ} (hp : 1 ≤ p) :
    MemLp (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)
        ((2 * p : ℕ) : ℝ≥0∞) P ∧
      lpNorm (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)
          ((2 * p : ℕ) : ℝ≥0∞) P ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) *
          (3 / 2 : ℝ) * Real.sqrt (d * (t₁ - t₀)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ((2 * p : ℕ) : ℝ≥0∞) := by
    have : 1 ≤ 2 * p := by omega
    exact_mod_cast this
  have hmemW := memLp_bmW hW t₀ hlt (2 * p)
  have hmemK := memLp_bmK hW t₀ hlt (2 * p)
  have h12K := lpNorm_memLp_smul (12 : ℝ) hmemK (lpNorm_bmK_le hW t₀ hlt hp)
  have hsub := lpNorm_memLp_sub hp1 hmemW h12K.1 (lpNorm_bmW_le hW t₀ hlt hp) h12K.2
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  set C := (Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))
  set r := Real.sqrt (d * (t₁ - t₀))
  have hC : 0 ≤ C := by positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h2 : Real.sqrt ((1 / 720 : ℝ) * d * (t₁ - t₀)) = Real.sqrt (1 / 720) * r := by
    rw [show (1 / 720 : ℝ) * d * (t₁ - t₀) = (1 / 720) * (d * (t₁ - t₀)) by ring,
      Real.sqrt_mul (by norm_num)]
  rw [h2, show |(12 : ℝ)| = 12 by norm_num]
  have hlin : 1 + 12 * Real.sqrt (1 / 720) ≤ 3 / 2 := by
    linarith [twelve_mul_sqrt_one_div_720_le]
  calc C * r + 12 * (C * (Real.sqrt (1 / 720) * r))
      = (C * r) * (1 + 12 * Real.sqrt (1 / 720)) := by ring
    _ ≤ (C * r) * (3 / 2) := mul_le_mul_of_nonneg_left hlin (mul_nonneg hC hr)
    _ = C * (3 / 2) * r := by ring

/-- `L_2`, `L_4`, and `L_6` bounds for `H_n + 6 K_n` (assuming `t₁ - t₀ ≤ 1`). -/
theorem lpNorm_bmH_add_six_bmK_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    (MemLp (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 2 P ≤
        (7 / 12 : ℝ) * Real.sqrt d) ∧
    (MemLp (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 4 P ∧
      lpNorm (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 4 P ≤
        Real.sqrt d) ∧
    (MemLp (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 6 P ∧
      lpNorm (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 6 P ≤
        Real.sqrt d) := by
  have h_le : Real.sqrt ((d : ℝ) * (t₁ - t₀)) ≤ Real.sqrt d :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right (Nat.cast_nonneg d) hh1)
  have b1 := lpNorm_bmH_add_six_bmK_base hW t₀ hlt (p := 1) le_rfl
  have b2 := lpNorm_bmH_add_six_bmK_base hW t₀ hlt (p := 2) (by omega)
  have b3 := lpNorm_bmH_add_six_bmK_base hW t₀ hlt (p := 3) (by omega)
  refine ⟨⟨b1.1, b1.2.trans ?_⟩, ⟨b2.1, b2.2.trans ?_⟩, ⟨b3.1, b3.2.trans ?_⟩⟩
  · simpa [Nat.doubleFactorial] using
      (mul_le_mul_of_nonneg_left h_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) * (7 / 12)))
  · rw [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide,
      show (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num]
    have hcoeff : (3 : ℝ) ^ (1 / 4 : ℝ) * (7 / 12 : ℝ) ≤ 1 := by
      nlinarith [three_quarter_root_le]
    calc ((3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (7 / 12 : ℝ) * Real.sqrt (d * (t₁ - t₀))
        = (3 : ℝ) ^ (1 / 4 : ℝ) * (7 / 12 : ℝ) * Real.sqrt (d * (t₁ - t₀)) := by norm_num
      _ ≤ 1 * Real.sqrt (d * (t₁ - t₀)) := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt d := by simpa using h_le
  · rw [show Nat.doubleFactorial (2 * 3 - 1) = 15 by decide,
      show (1 : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 1 / 6 by norm_num]
    have hcoeff : (15 : ℝ) ^ (1 / 6 : ℝ) * (7 / 12 : ℝ) ≤ 1 := by
      nlinarith [fifteen_sixth_root_le]
    calc ((15 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * (7 / 12 : ℝ) * Real.sqrt (d * (t₁ - t₀))
        = (15 : ℝ) ^ (1 / 6 : ℝ) * (7 / 12 : ℝ) * Real.sqrt (d * (t₁ - t₀)) := by norm_num
      _ ≤ 1 * Real.sqrt (d * (t₁ - t₀)) := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt d := by simpa using h_le

/-- `L_2`, `L_4`, and `L_6` bounds for `W_n - 12 K_n` (assuming `t₁ - t₀ ≤ 1`). -/
theorem lpNorm_bmW_sub_twelve_bmK_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    (MemLp (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 2 P ≤
        (3 / 2 : ℝ) * Real.sqrt d) ∧
    (MemLp (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 4 P ∧
      lpNorm (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 4 P ≤
        2 * Real.sqrt d) ∧
    (MemLp (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 6 P ∧
      lpNorm (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 6 P ≤
        (12 / 5 : ℝ) * Real.sqrt d) := by
  have h_le : Real.sqrt ((d : ℝ) * (t₁ - t₀)) ≤ Real.sqrt d :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right (Nat.cast_nonneg d) hh1)
  have b1 := lpNorm_bmW_sub_twelve_bmK_base hW t₀ hlt (p := 1) le_rfl
  have b2 := lpNorm_bmW_sub_twelve_bmK_base hW t₀ hlt (p := 2) (by omega)
  have b3 := lpNorm_bmW_sub_twelve_bmK_base hW t₀ hlt (p := 3) (by omega)
  refine ⟨⟨b1.1, b1.2.trans ?_⟩, ⟨b2.1, b2.2.trans ?_⟩, ⟨b3.1, b3.2.trans ?_⟩⟩
  · simpa [Nat.doubleFactorial] using
      (mul_le_mul_of_nonneg_left h_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) * (3 / 2)))
  · rw [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide,
      show (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num]
    have hcoeff : (3 : ℝ) ^ (1 / 4 : ℝ) * (3 / 2 : ℝ) ≤ 2 := by
      nlinarith [three_quarter_root_le]
    calc ((3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (3 / 2 : ℝ) * Real.sqrt (d * (t₁ - t₀))
        = (3 : ℝ) ^ (1 / 4 : ℝ) * (3 / 2 : ℝ) * Real.sqrt (d * (t₁ - t₀)) := by norm_num
      _ ≤ 2 * Real.sqrt (d * (t₁ - t₀)) := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.sqrt d := mul_le_mul_of_nonneg_left h_le (by norm_num)
  · rw [show Nat.doubleFactorial (2 * 3 - 1) = 15 by decide,
      show (1 : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 1 / 6 by norm_num]
    have hcoeff : (15 : ℝ) ^ (1 / 6 : ℝ) * (3 / 2 : ℝ) ≤ 12 / 5 := by
      nlinarith [fifteen_sixth_root_le]
    calc ((15 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * (3 / 2 : ℝ) * Real.sqrt (d * (t₁ - t₀))
        = (15 : ℝ) ^ (1 / 6 : ℝ) * (3 / 2 : ℝ) * Real.sqrt (d * (t₁ - t₀)) := by norm_num
      _ ≤ (12 / 5 : ℝ) * Real.sqrt (d * (t₁ - t₀)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
      _ ≤ (12 / 5 : ℝ) * Real.sqrt d := mul_le_mul_of_nonneg_left h_le (by norm_num)

/-- Stationary `L_2`, `L_4`, and `L_6` bounds for `V_n^{(1)} = V_n + σ (H_n + 6 K_n)`. -/
theorem lpNorm_quicsortV1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {γ u : ℝ} (_hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {V : Ω → EuclideanSpace ℝ (Fin d)}
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let V1 := fun ω ↦ quicsortV1 γ u (V ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    (MemLp V1 2 P ∧
      lpNorm V1 2 P ≤ (Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) ∧
    (MemLp V1 4 P ∧
      lpNorm V1 4 P ≤ ((4 / 3 : ℝ) * Real.sqrt u + uldSigma γ u) * Real.sqrt d) ∧
    (MemLp V1 6 P ∧
      lpNorm V1 6 P ≤ ((8 / 5 : ℝ) * Real.sqrt u + uldSigma γ u) * Real.sqrt d) := by
  have hHK := lpNorm_bmH_add_six_bmK_le hW t₀ hlt hh1
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have h2_sm := lpNorm_memLp_smul (uldSigma γ u) hHK.1.1 hHK.1.2
  have h2_add := lpNorm_memLp_add one_le_two hV2.1 h2_sm.1 hV2.2 h2_sm.2
  have h4_sm := lpNorm_memLp_smul (uldSigma γ u) hHK.2.1.1 hHK.2.1.2
  have h4_add := lpNorm_memLp_add (by norm_num) hV4.1 h4_sm.1 hV4.2 h4_sm.2
  have h6_sm := lpNorm_memLp_smul (uldSigma γ u) hHK.2.2.1 hHK.2.2.2
  have h6_add := lpNorm_memLp_add (by norm_num) hV6.1 h6_sm.1 hV6.2 h6_sm.2
  have hsq_ud : Real.sqrt (u * d) = Real.sqrt u * Real.sqrt d :=
    Real.sqrt_mul hu.le d
  simp_rw [quicsortV1_def]
  refine ⟨⟨h2_add.1, h2_add.2.trans ?_⟩, ⟨h4_add.1, h4_add.2.trans ?_⟩,
      ⟨h6_add.1, h6_add.2.trans ?_⟩⟩
  · rw [abs_of_nonneg hσ, hsq_ud]; exact le_of_eq (by ring)
  · rw [abs_of_nonneg hσ, hsq_ud]
    have hV4' : (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d) ≤
        ((4 / 3 : ℝ) * Real.sqrt u) * Real.sqrt d := by
      have hm := mul_le_mul_of_nonneg_right three_quarter_root_le
        (mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg d))
      linarith
    linarith
  · rw [abs_of_nonneg hσ, hsq_ud]
    have hV6' : (15 : ℝ) ^ (1 / 6 : ℝ) * (Real.sqrt u * Real.sqrt d) ≤
        ((8 / 5 : ℝ) * Real.sqrt u) * Real.sqrt d := by
      have hm := mul_le_mul_of_nonneg_right fifteen_sixth_root_le
        (mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg d))
      linarith
    linarith

/-- `L_2`, `L_4`, and `L_6` bounds for `quicsortL s γ u h` (`0 ≤ s ≤ 1`, `0 < h ≤ 1`). -/
theorem lpNorm_quicsortL_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {s γ u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {V : Ω → EuclideanSpace ℝ (Fin d)}
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let L := fun ω ↦ quicsortL s γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    (MemLp L 2 P ∧
      lpNorm L 2 P ≤ s * h * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) ∧
    (MemLp L 4 P ∧
      lpNorm L 4 P ≤ s * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) * Real.sqrt d) ∧
    (MemLp L 6 P ∧
      lpNorm L 6 P ≤
        s * h * ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * uldSigma γ u) * Real.sqrt d) := by
  intro h L
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hV1 := lpNorm_quicsortV1_le hγ.le hu hW hV2 hV4 hV6 t₀ hlt hh1
  have hWK := lpNorm_bmW_sub_twelve_bmK_le hW t₀ hlt hh1
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hφ1 : |phiFn γ h 1 s| ≤ s * h := abs_phiFn_one_le hγ hh0.le hs0
  have hφ2 : |phiFn γ h 2 s / h| ≤ (1 / 2 : ℝ) * s ^ 2 * h := by
    rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    exact (abs_phiFn_two_le hγ hh0.le hs0).trans_eq (by ring)
  have hL_eq : L = fun ω ↦ phiFn γ h 1 s •
      quicsortV1 γ u (V ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) +
      (phiFn γ h 2 s / h * uldSigma γ u) •
        (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) := by
    funext ω
    simp only [L, quicsortL_def, quicsortV1_def, quicsortC_def, smul_smul]
  rw [hL_eq]
  have aux : ∀ {p : ℝ≥0∞} (hp : 1 ≤ p) {a c d_ : ℝ}
      (ha : 0 ≤ a) (hc : 0 ≤ c)
      (hv_m : MemLp (fun ω ↦ quicsortV1 γ u (V ω)
        (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) p P)
      (hv_b : lpNorm (fun ω ↦ quicsortV1 γ u (V ω)
        (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) p P ≤ a * Real.sqrt d)
      (hw_m : MemLp (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) p P)
      (hw_b : lpNorm (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) p P ≤
        c * Real.sqrt d)
      (hle : s * h * a + (1 / 2 : ℝ) * s * h * uldSigma γ u * c ≤ s * h * d_),
      MemLp (fun ω ↦ phiFn γ h 1 s • quicsortV1 γ u (V ω)
          (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) +
        (phiFn γ h 2 s / h * uldSigma γ u) •
          (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) p P ∧
      lpNorm (fun ω ↦ phiFn γ h 1 s • quicsortV1 γ u (V ω)
          (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) +
        (phiFn γ h 2 s / h * uldSigma γ u) •
          (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) p P ≤
        s * h * d_ * Real.sqrt d := by
    intro p hp a c d_ ha hc hv_m hv_b hw_m hw_b hle
    have t1 := lpNorm_memLp_smul (phiFn γ h 1 s) hv_m hv_b
    have t2 := lpNorm_memLp_smul (phiFn γ h 2 s / h * uldSigma γ u) hw_m hw_b
    have hadd := lpNorm_memLp_add hp t1.1 t2.1 t1.2 t2.2
    refine ⟨hadd.1, hadd.2.trans ?_⟩
    have hs2 : s ^ 2 ≤ s := by nlinarith
    have hφ2' : |phiFn γ h 2 s / h| ≤ (1 / 2 : ℝ) * s * h :=
      hφ2.trans (by nlinarith [hh0.le])
    have ha1 : |phiFn γ h 1 s| * (a * Real.sqrt d) ≤ (s * h * a) * Real.sqrt d :=
      (mul_le_mul_of_nonneg_right hφ1 (mul_nonneg ha (Real.sqrt_nonneg d))).trans_eq (by ring)
    have ha2 : |phiFn γ h 2 s / h * uldSigma γ u| * (c * Real.sqrt d) ≤
        ((1 / 2 : ℝ) * s * h * uldSigma γ u * c) * Real.sqrt d := by
      rw [abs_mul, abs_of_nonneg hσ]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφ2' hσ)
        (mul_nonneg hc (Real.sqrt_nonneg d))).trans_eq (by ring)
    have h3 : (s * h * a + (1 / 2 : ℝ) * s * h * uldSigma γ u * c) * Real.sqrt d ≤
        s * h * d_ * Real.sqrt d := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg d)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine aux one_le_two (by positivity) (by norm_num) hV1.1.1 hV1.1.2 hWK.1.1 hWK.1.2 ?_
    nlinarith [mul_nonneg hs0 hh0.le, hσ]
  · refine aux (by norm_num) (by positivity) (by norm_num)
      hV1.2.1.1 hV1.2.1.2 hWK.2.1.1 hWK.2.1.2 ?_
    nlinarith [mul_nonneg hs0 hh0.le, hσ]
  · refine aux (by norm_num) (by positivity) (by norm_num)
      hV1.2.2.1 hV1.2.2.2 hWK.2.2.1 hWK.2.2.2 ?_
    nlinarith [mul_nonneg hs0 hh0.le, hσ]

end StageBounds

/-! ### `P_n` Bounds and Integral Remainder `L_2` Bounds -/

section IntegralBounds

private lemma lpNorm_mono_mul_norm {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {P : Measure Ω} {p : ℝ≥0∞}
    {C : ℝ} (hC : 0 ≤ C) {g : Ω → F} {h : Ω → E}
    (hg_meas : AEStronglyMeasurable g P) (hh_mem : MemLp h p P)
    (hbd : ∀ ω, ‖g ω‖ ≤ C * ‖h ω‖) :
    MemLp g p P ∧ lpNorm g p P ≤ C * lpNorm h p P := by
  let Cnn : ℝ≥0 := C.toNNReal
  have hC_eq : (Cnn : ℝ) = C := Real.coe_toNNReal C hC
  have hsm : eLpNorm (fun ω ↦ (Cnn : ℝ) • h ω) p P = (Cnn : ℝ≥0∞) * eLpNorm h p P := by
    have h0 := eLpNorm_const_smul (Cnn : ℝ) h p P
    change eLpNorm (fun ω ↦ (Cnn : ℝ) • h ω) p P = _ at h0
    simpa [ENNReal.ofReal_coe_nnreal] using h0
  have he : eLpNorm g p P ≤ (Cnn : ℝ≥0∞) * eLpNorm h p P := by
    rw [← hsm]
    refine eLpNorm_mono_ae hg_meas (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg Cnn), hC_eq]
    exact hbd ω
  have hfin : (Cnn : ℝ≥0∞) * eLpNorm h p P < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hh_mem
  refine ⟨he.trans_lt hfin, ?_⟩
  have htr := ENNReal.toReal_mono hfin.ne he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hC_eq] at htr
  simpa only [lpNorm] using htr

private lemma asm_quicsortL_bm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (s γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : AEStronglyMeasurable V P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    AEStronglyMeasurable (fun ω ↦ quicsortL s γ u (t₁ - t₀) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) P :=
  aestronglyMeasurable_quicsortL s γ u (t₁ - t₀) hV
    (measurable_bmW hW t₀ hlt).aestronglyMeasurable
    (measurable_bmH hW t₀ hlt).aestronglyMeasurable
    (measurable_bmK hW t₀ hlt).aestronglyMeasurable

private lemma asm_quicsortLP_P_bm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    AEStronglyMeasurable (fun ω ↦ quicsortLPlus γ u (t₁ - t₀) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) P ∧
    AEStronglyMeasurable (fun ω ↦ quicsortP f γ u (t₁ - t₀) (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) P :=
  ⟨aestronglyMeasurable_quicsortLPlus γ u (t₁ - t₀) hV
      (measurable_bmW hW t₀ hlt).aestronglyMeasurable
      (measurable_bmH hW t₀ hlt).aestronglyMeasurable
      (measurable_bmK hW t₀ hlt).aestronglyMeasurable,
   aestronglyMeasurable_quicsortP ha2 γ u (t₁ - t₀) hX hV
      (measurable_bmW hW t₀ hlt).aestronglyMeasurable
      (measurable_bmH hW t₀ hlt).aestronglyMeasurable
      (measurable_bmK hW t₀ hlt).aestronglyMeasurable⟩

/-- `L_2` and `L_4` bounds for `quicsortP` (`0 < h ≤ 1`). -/
theorem lpNorm_quicsortP_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Pn := fun ω ↦ quicsortP f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    (MemLp Pn 2 P ∧
      lpNorm Pn 2 P ≤ (1 / 3 : ℝ) * u * h ^ 2 *
        (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d) ∧
    (MemLp Pn 4 P ∧
      lpNorm Pn 4 P ≤ (1 / 3 : ℝ) * u * h ^ 2 *
        ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) * Real.sqrt d) := by
  intro h Pn
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hLM := lpNorm_quicsortL_le lambdaMinus_pos.le lambdaMinus_lt_one.le hγ hu hW
    hV2 hV4 hV6 t₀ hlt hh1
  have hmLM : AEStronglyMeasurable (fun ω ↦ quicsortLMinus γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) P := by
    simpa only [← quicsortLMinus_def] using
      asm_quicsortL_bm lambdaMinus γ u hW hV2.1.aestronglyMeasurable t₀ hlt
  have hmI1 : AEStronglyMeasurable (fun ω ↦ quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) P :=
    aestronglyMeasurable_quicsortI1_of_continuous ha2.continuous_gradient hX hmLM
  have hLM2 : MemLp (fun ω ↦ quicsortLMinus γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 2 P ≤
      lambdaMinus * h * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d := by
    simpa only [← quicsortLMinus_def] using hLM.1
  have hLM4 : MemLp (fun ω ↦ quicsortLMinus γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 4 P ∧
      lpNorm (fun ω ↦ quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 4 P ≤
      lambdaMinus * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) * Real.sqrt d := by
    simpa only [← quicsortLMinus_def] using hLM.2.1
  have hI1_2 : MemLp (fun ω ↦ quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
      M₁ * (lambdaMinus * h * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) := by
    have b := lpNorm_mono_mul_norm ha2.nonneg hmI1 hLM2.1 fun ω ↦ norm_quicsortI1_le ha2 _ _
    exact ⟨b.1, b.2.trans (mul_le_mul_of_nonneg_left hLM2.2 ha2.nonneg)⟩
  have hI1_4 : MemLp (fun ω ↦ quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 4 P ∧
      lpNorm (fun ω ↦ quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 4 P ≤
      M₁ * (lambdaMinus * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) * Real.sqrt d) := by
    have b := lpNorm_mono_mul_norm ha2.nonneg hmI1 hLM4.1 fun ω ↦ norm_quicsortI1_le ha2 _ _
    exact ⟨b.1, b.2.trans (mul_le_mul_of_nonneg_left hLM4.2 ha2.nonneg)⟩
  have hPn_eq : Pn = fun ω ↦ -(u * h * phiFn γ h 1 (1 / 3 : ℝ)) •
      (gradient f (X ω) + quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) := by
    funext ω; exact quicsortP_eq_grad_add_I1 f γ u h (X ω) (V ω) _ _ _
  have hφ : |-(u * h * phiFn γ h 1 (1 / 3 : ℝ))| ≤ (1 / 3 : ℝ) * u * h ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hh0]
    have hφ1 := abs_phiFn_one_le hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact (mul_le_mul_of_nonneg_left hφ1 (mul_pos hu hh0).le).trans_eq (by ring)
  have hsq_md : Real.sqrt (M₁ * d) = Real.sqrt M₁ * Real.sqrt d :=
    Real.sqrt_mul ha2.nonneg d
  rw [hPn_eq]
  refine ⟨?_, ?_⟩
  · have hadd := lpNorm_memLp_add one_le_two hg2.1 hI1_2.1 hg2.2 hI1_2.2
    have hsm := lpNorm_memLp_smul (-(u * h * phiFn γ h 1 (1 / 3 : ℝ))) hadd.1 hadd.2
    refine ⟨hsm.1, hsm.2.trans ?_⟩
    rw [hsq_md]
    have hs_nn : 0 ≤ Real.sqrt M₁ * Real.sqrt d +
        M₁ * (lambdaMinus * h * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) := by
      have := lambdaMinus_pos; have := uldSigma_nonneg (γ := γ) (u := u)
      have := ha2.nonneg; positivity
    exact (mul_le_mul_of_nonneg_right hφ hs_nn).trans_eq (by ring)
  · have hadd := lpNorm_memLp_add (by norm_num) hg4.1 hI1_4.1 hg4.2 hI1_4.2
    have hsm := lpNorm_memLp_smul (-(u * h * phiFn γ h 1 (1 / 3 : ℝ))) hadd.1 hadd.2
    refine ⟨hsm.1, hsm.2.trans ?_⟩
    rw [hsq_md]
    have hg4' : (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt M₁ * Real.sqrt d) ≤
        ((4 / 3 : ℝ) * Real.sqrt M₁) * Real.sqrt d := by
      have hm := mul_le_mul_of_nonneg_right three_quarter_root_le
        (mul_nonneg (Real.sqrt_nonneg M₁) (Real.sqrt_nonneg d))
      linarith
    have hsum : (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt M₁ * Real.sqrt d) +
        M₁ * (lambdaMinus * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) *
          Real.sqrt d) ≤
        (4 / 3 : ℝ) * Real.sqrt M₁ * Real.sqrt d + M₁ * (lambdaMinus * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) * Real.sqrt d) := by
      linarith [hg4']
    have h0_nn : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt M₁ * Real.sqrt d) +
        M₁ * (lambdaMinus * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) *
          Real.sqrt d) := by
      have := lambdaMinus_pos; have := uldSigma_nonneg (γ := γ) (u := u)
      have := ha2.nonneg; positivity
    exact (mul_le_mul hφ hsum h0_nn (by positivity)).trans_eq (by ring)

/-- `L_2` bound for `quicsortI1 f X (quicsortL s γ u h ...)` (`0 ≤ s ≤ 1`, `0 < h ≤ 1`). -/
theorem lpNorm_quicsortI1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {s γ u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let I1 := fun ω ↦ quicsortI1 f (X ω) (quicsortL s γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))
    MemLp I1 2 P ∧
      lpNorm I1 2 P ≤
        s * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d := by
  intro h I1
  have hL := lpNorm_quicsortL_le hs0 hs1 hγ hu hW hV2 hV4 hV6 t₀ hlt hh1
  have hmI := aestronglyMeasurable_quicsortI1_of_continuous ha2.continuous_gradient hX
    (asm_quicsortL_bm s γ u hW hV2.1.aestronglyMeasurable t₀ hlt)
  have b := lpNorm_mono_mul_norm ha2.nonneg hmI hL.1.1 fun ω ↦ norm_quicsortI1_le ha2 _ _
  exact ⟨b.1, b.2.trans ((mul_le_mul_of_nonneg_left hL.1.2 ha2.nonneg).trans_eq (by ring))⟩

/-- `L_2` bound for `hessian f X (quicsortI1 f X (quicsortL s γ u h ...))`. -/
theorem lpNorm_hessian_quicsortI1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f)
    {s γ u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let H1 := fun ω ↦ hessian f (X ω) (quicsortI1 f (X ω) (quicsortL s γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)))
    MemLp H1 2 P ∧
      lpNorm H1 2 P ≤
        s * h * M₁ ^ 2 * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d := by
  intro h H1
  have hI1 := lpNorm_quicsortI1_le ha2 hs0 hs1 hγ hu hW hX hV2 hV4 hV6 t₀ hlt hh1
  have hmH1 : AEStronglyMeasurable H1 P :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((ha3.lipschitzWith_hessian.continuous.comp_aestronglyMeasurable hX).prodMk
        hI1.1.aestronglyMeasurable)
  have b := lpNorm_mono_mul_norm ha2.nonneg hmH1 hI1.1 fun ω ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ha2.norm_hessian_le _) (norm_nonneg _))
  exact ⟨b.1, b.2.trans ((mul_le_mul_of_nonneg_left hI1.2 ha2.nonneg).trans_eq (by ring))⟩

/-- `L_2` bound for `quicsortI2 f X (quicsortL s γ u h ...)` (`0 ≤ s ≤ 1`, `0 < h ≤ 1`). -/
theorem lpNorm_quicsortI2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    {s γ u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let I2 := fun ω ↦ quicsortI2 f (X ω) (quicsortL s γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))
    MemLp I2 2 P ∧
      lpNorm I2 2 P ≤ (1 / 2 : ℝ) * s ^ 2 * h ^ 2 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by
  intro h I2
  have hL := lpNorm_quicsortL_le hs0 hs1 hγ hu hW hV2 hV4 hV6 t₀ hlt hh1
  have hmI := aestronglyMeasurable_quicsortI2 ha3 hX
    (asm_quicsortL_bm s γ u hW hV2.1.aestronglyMeasurable t₀ hlt)
  have h4_eq : ((2 : ℝ≥0∞) * 2) = 4 := by norm_num
  have hL4 : MemLp (fun ω ↦ quicsortL s γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) (2 * 2) P := by
    rw [h4_eq]; exact hL.2.1.1
  have b := lpNorm_le_mul_lpNorm_two_mul (p := 2) (C := (1 / 2 : ℝ) * M₂)
    (by have := ha3.nonneg; positivity) hmI hL4 hL4
    fun ω ↦ (norm_quicsortI2_le ha3 _ _).trans_eq (by ring)
  refine ⟨b.1, b.2.trans ?_⟩
  rw [h4_eq, mul_assoc]
  have hprod := mul_le_mul hL.2.1.2 hL.2.1.2 lpNorm_nonneg (by
    have := sub_pos.mpr hlt; have := uldSigma_nonneg (γ := γ) (u := u); positivity)
  have hmul := mul_le_mul_of_nonneg_left hprod (by have := ha3.nonneg; positivity :
    0 ≤ (1 / 2 : ℝ) * M₂)
  refine hmul.trans_eq ?_
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc (1 / 2 : ℝ) * M₂ *
        ((s * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) * Real.sqrt d) *
          (s * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) * Real.sqrt d))
      = (1 / 2 : ℝ) * s ^ 2 * h ^ 2 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 *
          (Real.sqrt d * Real.sqrt d) := by ring
    _ = _ := by rw [hsq]

/-- `L_2` bound for `quicsortI3 f X (quicsortL s γ u h ...)` (`0 ≤ s ≤ 1`, `0 < h ≤ 1`). -/
theorem lpNorm_quicsortI3_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f)
    {s γ u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let I3 := fun ω ↦ quicsortI3 f (X ω) (quicsortL s γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))
    MemLp I3 2 P ∧
      lpNorm I3 2 P ≤ (1 / 6 : ℝ) * s ^ 3 * h ^ 3 * M₃ *
        ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * uldSigma γ u) ^ 3 * (d : ℝ) ^ (1.5 : ℝ) := by
  intro h I3
  have hL := lpNorm_quicsortL_le hs0 hs1 hγ hu hW hV2 hV4 hV6 t₀ hlt hh1
  have hmI := aestronglyMeasurable_quicsortI3 ha4 hX
    (asm_quicsortL_bm s γ u hW hV2.1.aestronglyMeasurable t₀ hlt)
  have h6_eq : ((3 : ℝ≥0∞) * 2) = 6 := by norm_num
  have hL6 : MemLp (fun ω ↦ quicsortL s γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) (3 * 2) P := by
    rw [h6_eq]; exact hL.2.2.1
  have b := lpNorm_le_mul_lpNorm_three_mul (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    (C := (1 / 6 : ℝ) * M₃) (by have := ha4.nonneg; positivity) hmI hL6 hL6 hL6
    fun ω ↦ (norm_quicsortI3_le ha4 _ _).trans_eq (by ring)
  refine ⟨b.1, b.2.trans ?_⟩
  rw [h6_eq]
  have hbd_nn : 0 ≤ s * h * ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * uldSigma γ u) *
      Real.sqrt d := by
    have := sub_pos.mpr hlt; have := uldSigma_nonneg (γ := γ) (u := u); positivity
  have hprod12 := mul_le_mul hL.2.2.2 hL.2.2.2 lpNorm_nonneg hbd_nn
  have hprod123 := mul_le_mul hprod12 hL.2.2.2 lpNorm_nonneg (mul_nonneg hbd_nn hbd_nn)
  have hrp : Real.sqrt d * Real.sqrt d * Real.sqrt d = (d : ℝ) ^ (1.5 : ℝ) := by
    rw [rpow_three_halves_nat, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  calc (1 / 6 : ℝ) * M₃ *
        lpNorm (fun ω ↦ quicsortL s γ u h (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 6 P *
        lpNorm (fun ω ↦ quicsortL s γ u h (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 6 P *
        lpNorm (fun ω ↦ quicsortL s γ u h (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 6 P
      = (1 / 6 : ℝ) * M₃ *
          (lpNorm (fun ω ↦ quicsortL s γ u h (V ω)
            (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 6 P *
          lpNorm (fun ω ↦ quicsortL s γ u h (V ω)
            (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 6 P *
          lpNorm (fun ω ↦ quicsortL s γ u h (V ω)
            (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 6 P) := by ring
    _ ≤ (1 / 6 : ℝ) * M₃ *
        ((s * h * ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * uldSigma γ u) * Real.sqrt d) *
          (s * h * ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * uldSigma γ u) * Real.sqrt d) *
          (s * h * ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * uldSigma γ u) * Real.sqrt d)) :=
        mul_le_mul_of_nonneg_left hprod123 (by have := ha4.nonneg; positivity)
    _ = (1 / 6 : ℝ) * s ^ 3 * h ^ 3 * M₃ *
          ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * uldSigma γ u) ^ 3 *
          (Real.sqrt d * Real.sqrt d * Real.sqrt d) := by ring
    _ = _ := by rw [hrp]

/-- `L_2` bound for `quicsortITilde1 f X (quicsortLPlus ...) (quicsortP ...)`. -/
theorem lpNorm_quicsortITilde1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let T1 := fun ω ↦ quicsortITilde1 f (X ω)
      (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
        (bmK W (t₀ : ℝ) t₁ ω))
      (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
        (bmK W (t₀ : ℝ) t₁ ω))
    MemLp T1 2 P ∧
      lpNorm T1 2 P ≤ (1 / 3 : ℝ) * u * h ^ 2 * M₁ *
        (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d := by
  intro h T1
  have hP := lpNorm_quicsortP_le ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hm := asm_quicsortLP_P_bm ha2 γ u hW hX hV2.1.aestronglyMeasurable t₀ hlt
  have hmT1 :=
    aestronglyMeasurable_quicsortITilde1_of_continuous ha2.continuous_gradient hX hm.1 hm.2
  have b := lpNorm_mono_mul_norm ha2.nonneg hmT1 hP.1.1 fun ω ↦ norm_quicsortITilde1_le ha2 _ _ _
  exact ⟨b.1, b.2.trans ((mul_le_mul_of_nonneg_left hP.1.2 ha2.nonneg).trans_eq (by ring))⟩

/-- `L_2` bound for `quicsortITilde2 f X (quicsortLPlus ...) (quicsortP ...)`. -/
theorem lpNorm_quicsortITilde2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let T2 := fun ω ↦ quicsortITilde2 f (X ω)
      (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
        (bmK W (t₀ : ℝ) t₁ ω))
      (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
        (bmK W (t₀ : ℝ) t₁ ω))
    MemLp T2 2 P ∧
      lpNorm T2 2 P ≤ (1 / 18 : ℝ) * u ^ 2 * h ^ 4 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) ^ 2 * d := by
  intro h T2
  have hP := lpNorm_quicsortP_le ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hm := asm_quicsortLP_P_bm ha2 γ u hW hX hV2.1.aestronglyMeasurable t₀ hlt
  have hmT2 := aestronglyMeasurable_quicsortITilde2 ha3 hX hm.1 hm.2
  have h4_eq : ((2 : ℝ≥0∞) * 2) = 4 := by norm_num
  have hP4 : MemLp (fun ω ↦ quicsortP f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) (2 * 2) P := by
    rw [h4_eq]; exact hP.2.1
  have b := lpNorm_le_mul_lpNorm_two_mul (p := 2) (C := (1 / 2 : ℝ) * M₂)
    (by have := ha3.nonneg; positivity) hmT2 hP4 hP4
    fun ω ↦ (norm_quicsortITilde2_le ha3 _ _ _).trans_eq (by ring)
  refine ⟨b.1, b.2.trans ?_⟩
  rw [h4_eq, mul_assoc]
  have hbd_nn : 0 ≤ (1 / 3 : ℝ) * u * h ^ 2 *
      ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) * Real.sqrt d := by
    have := sub_pos.mpr hlt; have := lambdaMinus_pos; have := ha2.nonneg
    have := uldSigma_nonneg (γ := γ) (u := u); positivity
  have hprod := mul_le_mul hP.2.2 hP.2.2 lpNorm_nonneg hbd_nn
  have hmul := mul_le_mul_of_nonneg_left hprod (by have := ha3.nonneg; positivity :
    0 ≤ (1 / 2 : ℝ) * M₂)
  refine hmul.trans_eq ?_
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc (1 / 2 : ℝ) * M₂ *
        (((1 / 3 : ℝ) * u * h ^ 2 * ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) * Real.sqrt d) *
        ((1 / 3 : ℝ) * u * h ^ 2 * ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) * Real.sqrt d))
      = (1 / 18 : ℝ) * u ^ 2 * h ^ 4 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) ^ 2 *
          (Real.sqrt d * Real.sqrt d) := by ring
    _ = _ := by rw [hsq]

/-- `L_2` bound for `quicsortITilde3 f X (quicsortLPlus ...) (quicsortP ...)`. -/
theorem lpNorm_quicsortITilde3_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let T3 := fun ω ↦ quicsortITilde3 f (X ω)
      (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
        (bmK W (t₀ : ℝ) t₁ ω))
      (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
        (bmK W (t₀ : ℝ) t₁ ω))
    MemLp T3 2 P ∧
      lpNorm T3 2 P ≤ (1 / 3 : ℝ) * lambdaPlus * u * h ^ 3 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) *
        ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) * d := by
  intro h T3
  have hLP := lpNorm_quicsortL_le lambdaPlus_pos.le lambdaPlus_lt_one.le hγ hu hW
    hV2 hV4 hV6 t₀ hlt hh1
  have hP := lpNorm_quicsortP_le ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hm := asm_quicsortLP_P_bm ha2 γ u hW hX hV2.1.aestronglyMeasurable t₀ hlt
  have hmT3 := aestronglyMeasurable_quicsortITilde3 ha3 hX hm.1 hm.2
  have h4_eq : ((2 : ℝ≥0∞) * 2) = 4 := by norm_num
  have hLP4 : MemLp (fun ω ↦ quicsortLPlus γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) (2 * 2) P := by
    rw [h4_eq]; simpa only [← quicsortLPlus_def] using hLP.2.1.1
  have hP4 : MemLp (fun ω ↦ quicsortP f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) (2 * 2) P := by
    rw [h4_eq]; exact hP.2.1
  have b := lpNorm_le_mul_lpNorm_two_mul (p := 2) (C := M₂)
    ha3.nonneg hmT3 hLP4 hP4 fun ω ↦ by
      rw [quicsortLPlus_def]; exact norm_quicsortITilde3_le ha3 _ _ _
  refine ⟨b.1, b.2.trans ?_⟩
  rw [h4_eq, mul_assoc]
  have hLP4_b : lpNorm (fun ω ↦ quicsortLPlus γ u h (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 4 P ≤
      lambdaPlus * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) * Real.sqrt d := by
    simpa only [quicsortLPlus_def] using hLP.2.1.2
  have hprod := mul_le_mul hLP4_b hP.2.2 lpNorm_nonneg (by
    have := sub_pos.mpr hlt; have := lambdaPlus_pos; have := uldSigma_nonneg (γ := γ) (u := u)
    positivity)
  have hmul := mul_le_mul_of_nonneg_left hprod ha3.nonneg
  refine hmul.trans_eq ?_
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc M₂ *
        ((lambdaPlus * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) * Real.sqrt d) *
        ((1 / 3 : ℝ) * u * h ^ 2 * ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) * Real.sqrt d))
      = (1 / 3 : ℝ) * lambdaPlus * u * h ^ 3 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) *
          ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u)) *
          (Real.sqrt d * Real.sqrt d) := by ring
    _ = _ := by rw [hsq]

end IntegralBounds

end Papers.arxiv_2508_16485

end
