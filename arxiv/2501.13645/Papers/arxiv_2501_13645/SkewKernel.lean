module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Cornerless, peakless,
   valleyless Motzkin paths (regular and skew) and applications to bargraphs", arXiv:2501.13645,
   https://arxiv.org/abs/2501.13645v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13645.KernelMethod
public import Papers.arxiv_2501_13645.SkewAutomaton

/-!
# Skew Motzkin Kernel Method, Total Generating Function, and Series Expansions

Formalization of the kernel method, cancellation of the bad root `u - r_2`, total generating
function `F(u) + G(u) + H(u) + K(u) = 𝒜 / ℬ`, and explicit excursion and open-path series
expansions (including OEIS A082582) for Section 3 of *Cornerless, peakless, valleyless Motzkin
paths (regular and skew) and applications to bar graphs* by Helmut Prodinger (`arXiv:2501.13645v1`,
under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2501_13645.skewDiscriminantSq_eq`,
  `Papers.arxiv_2501_13645.skewW_sq`,
  `Papers.arxiv_2501_13645.two_mul_X_mul_skewR2`,
  `Papers.arxiv_2501_13645.two_mul_skewZR1`,
  `Papers.arxiv_2501_13645.constantCoeff_skewR2`,
  `Papers.arxiv_2501_13645.skewZR1_add_X_mul_skewR2`,
  `Papers.arxiv_2501_13645.skewZR1_mul_skewR2`,
  `Papers.arxiv_2501_13645.skewR2_quadratic`,
  `Papers.arxiv_2501_13645.skewKernelDenom_eq_mul`: skew kernel root identities and quadratic
  factorization.
* `Papers.arxiv_2501_13645.skewReducedNumF`, `Papers.arxiv_2501_13645.skewReducedNumG`,
  `Papers.arxiv_2501_13645.skewReducedNumH`, `Papers.arxiv_2501_13645.skewReducedNumK`,
  `Papers.arxiv_2501_13645.skewReducedDenom_mul_skewFGen`,
  `Papers.arxiv_2501_13645.skewReducedDenom_mul_skewGGen`,
  `Papers.arxiv_2501_13645.skewReducedDenom_mul_skewHGen`,
  `Papers.arxiv_2501_13645.skewReducedDenom_mul_skewKGen`,
  `Papers.arxiv_2501_13645.skewReducedNumH_literal_ne`: reduced generating-function equations
  after dividing out `u - r_2` (with the sign repair for `H(u)` and its counterexample).
* `Papers.arxiv_2501_13645.skewTotalNum`, `Papers.arxiv_2501_13645.skewTotalDenom`,
  `Papers.arxiv_2501_13645.skewExcursionSeries_eq_sum`,
  `Papers.arxiv_2501_13645.skewS0_eq`,
  `Papers.arxiv_2501_13645.skewTotalDenom_mul_sum_eq_skewTotalNum`: boundary series equation
  and total skew generating function `F(u) + G(u) + H(u) + K(u) = 𝒜 / ℬ`.
* `Papers.arxiv_2501_13645.skewOpenWeight`,
  `Papers.arxiv_2501_13645.skewOpenWeight_eq_sum`,
  `Papers.arxiv_2501_13645.skewTotalWeight_excursion_0` .. `skewTotalWeight_excursion_8`,
  `Papers.arxiv_2501_13645.skewOpenWeight_0` .. `skewOpenWeight_7`,
  `Papers.arxiv_2501_13645.skewExcursion_oeis_A082582`: exact bivariate series expansions and
  OEIS A082582 specialization.
-/

public section

namespace Papers.arxiv_2501_13645

open PowerSeries

/-! ## Section 1: Skew Kernel Root Identities and Factorization -/

private theorem two_mul_C_invOf_two {R : Type*} [CommRing R] [Invertible (2 : R)] :
    (2 : R⟦X⟧) * C (⅟(2 : R)) = 1 := by
  rw [← map_ofNat (C : R →+* R⟦X⟧) 2, ← map_mul, mul_invOf_self, map_one]

private theorem C_invOf_two_mul_two {R : Type*} [CommRing R] [Invertible (2 : R)] :
    C (⅟(2 : R)) * (2 : R⟦X⟧) = 1 := by
  rw [mul_comm, two_mul_C_invOf_two]

private theorem coeff_one_mul_X_pow_eq_zero {R : Type*} [CommSemiring R] (f : R⟦X⟧)
    {k : ℕ} (hk : 2 ≤ k) : coeff 1 (f * X ^ k) = 0 := by
  rw [mul_comm, coeff_X_pow_mul']
  simp [show ¬(k ≤ 1) by omega]

private theorem X_mul_shift_of_constantCoeff_eq_zero {R : Type*} [Semiring R] {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : X * shift f = f := by
  ext n
  cases n with
  | zero => simpa using hf.symm
  | succ n => simp [coeff_succ_X_mul]

/-- The squared skew discriminant equals `B_skew(z)^2 - 4 z (2 z - σ τ z^3)`. -/
theorem skewDiscriminantSq_eq {R : Type*} [CommRing R] (σ τ : R) :
    skewDiscriminantSq σ τ =
      skewKernelB σ τ ^ 2 - 4 * X * (2 * X - C (σ * τ) * X ^ 3) := by
  simp only [skewDiscriminantSq_def, skewKernelB_def, map_add, map_sub, map_mul, map_pow,
    map_neg, map_ofNat]
  ring

/-- The constant term of `skewDiscriminantSq σ τ` is `1`. -/
@[simp]
theorem constantCoeff_skewDiscriminantSq {R : Type*} [CommRing R] (σ τ : R) :
    constantCoeff (skewDiscriminantSq σ τ) = 1 := by
  simp [skewDiscriminantSq_def]

/-- The skew square-root series `W` satisfies `W^2 = skewDiscriminantSq σ τ`. -/
theorem skewW_sq {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewW σ τ ^ 2 = skewDiscriminantSq σ τ := by
  rw [skewW_def]
  exact posSqrt_sq (constantCoeff_skewDiscriminantSq σ τ)

/-- The constant term of `skewW σ τ` is `1`. -/
@[simp]
theorem constantCoeff_skewW {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    constantCoeff (skewW σ τ) = 1 := by
  rw [skewW_def]
  exact constantCoeff_posSqrt _

/-- The linear coefficient of `skewW σ τ` is `-1`. -/
@[simp]
theorem coeff_one_skewW {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    coeff 1 (skewW σ τ) = -1 := by
  rw [skewW_def, coeff_one_posSqrt]
  have h1 : coeff 1 (skewDiscriminantSq σ τ) = -2 := by
    simp only [skewDiscriminantSq_def, map_add, map_sub, coeff_one,
      coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 2),
      coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 3),
      coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 4),
      coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 5),
      coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 6)]
    simp
  rw [h1, mul_neg, invOf_mul_self]

/-- Characterization `2 z r_2 = B_skew - W` of the bad skew kernel root `r_2`. -/
theorem two_mul_X_mul_skewR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    2 * X * skewR2 σ τ = skewKernelB σ τ - skewW σ τ := by
  have hc : constantCoeff (skewKernelB σ τ - skewW σ τ) = 0 := by
    simp [skewKernelB_def]
  rw [skewR2_def]
  calc
    2 * X * (C (⅟(2 : R)) * shift (skewKernelB σ τ - skewW σ τ))
        = (2 * C (⅟(2 : R))) * (X * shift (skewKernelB σ τ - skewW σ τ)) := by ring
    _ = 1 * (skewKernelB σ τ - skewW σ τ) := by
          rw [two_mul_C_invOf_two, X_mul_shift_of_constantCoeff_eq_zero hc]
    _ = skewKernelB σ τ - skewW σ τ := one_mul _

/-- Characterization `2 (z r_1) = B_skew + W` of the rescaled root `z r_1`. -/
theorem two_mul_skewZR1 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    2 * skewZR1 σ τ = skewKernelB σ τ + skewW σ τ := by
  rw [skewZR1_def, ← mul_assoc, two_mul_C_invOf_two, one_mul]

/-- The bad skew kernel root `r_2` has vanishing constant term. -/
@[simp]
theorem constantCoeff_skewR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    constantCoeff (skewR2 σ τ) = 0 := by
  rw [skewR2_def, map_mul, constantCoeff_C]
  have hB : coeff 1 (skewKernelB σ τ) = -1 := by
    simp only [skewKernelB_def, map_add, map_sub, coeff_one, coeff_X,
      coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 2),
      coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 3)]
    simp
  have hs : constantCoeff (shift (skewKernelB σ τ - skewW σ τ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_shift, map_sub, hB, coeff_one_skewW, sub_self]
  rw [hs, mul_zero]

/-- Vieta sum identity `z r_1 + z r_2 = B_skew(z)`. -/
theorem skewZR1_add_X_mul_skewR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewZR1 σ τ + X * skewR2 σ τ = skewKernelB σ τ := by
  have h2 : (2 : R⟦X⟧) * (skewZR1 σ τ + X * skewR2 σ τ) = 2 * skewKernelB σ τ := by
    calc
      2 * (skewZR1 σ τ + X * skewR2 σ τ)
          = 2 * skewZR1 σ τ + 2 * X * skewR2 σ τ := by ring
      _ = (skewKernelB σ τ + skewW σ τ) + (skewKernelB σ τ - skewW σ τ) := by
            rw [two_mul_skewZR1, two_mul_X_mul_skewR2]
      _ = 2 * skewKernelB σ τ := by ring
  have h := congrArg (C (⅟(2 : R)) * ·) h2
  simpa only [← mul_assoc, C_invOf_two_mul_two, one_mul] using h

/-- Vieta product identity `(z r_1) r_2 = 2 z - σ τ z^3`. -/
theorem skewZR1_mul_skewR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewZR1 σ τ * skewR2 σ τ = 2 * X - C (σ * τ) * X ^ 3 := by
  have h4 : (4 : R⟦X⟧) * X * (skewZR1 σ τ * skewR2 σ τ) =
      4 * X * (2 * X - C (σ * τ) * X ^ 3) := by
    calc
      4 * X * (skewZR1 σ τ * skewR2 σ τ)
          = (2 * skewZR1 σ τ) * (2 * X * skewR2 σ τ) := by ring
      _ = (skewKernelB σ τ + skewW σ τ) * (skewKernelB σ τ - skewW σ τ) := by
            rw [two_mul_skewZR1, two_mul_X_mul_skewR2]
      _ = skewKernelB σ τ ^ 2 - skewW σ τ ^ 2 := by ring
      _ = skewKernelB σ τ ^ 2 - skewDiscriminantSq σ τ := by rw [skewW_sq]
      _ = 4 * X * (2 * X - C (σ * τ) * X ^ 3) := by
            rw [skewDiscriminantSq_eq]; ring
  have h4' : (2 : R⟦X⟧) * (2 * (X * (skewZR1 σ τ * skewR2 σ τ))) =
      2 * (2 * (X * (2 * X - C (σ * τ) * X ^ 3))) := by
    calc
      2 * (2 * (X * (skewZR1 σ τ * skewR2 σ τ)))
          = 4 * X * (skewZR1 σ τ * skewR2 σ τ) := by ring
      _ = 4 * X * (2 * X - C (σ * τ) * X ^ 3) := h4
      _ = 2 * (2 * (X * (2 * X - C (σ * τ) * X ^ 3))) := by ring
  have h2 := congrArg (C (⅟(2 : R)) * ·) h4'
  simp only [← mul_assoc, C_invOf_two_mul_two, one_mul] at h2
  have h1 := congrArg (C (⅟(2 : R)) * ·) h2
  simp only [← mul_assoc, C_invOf_two_mul_two, one_mul] at h1
  rw [mul_assoc] at h1
  exact mul_left_cancel_X h1

/-- Quadratic root equation `z r_2^2 - B_skew(z) r_2 + (2 z - σ τ z^3) = 0`. -/
theorem skewR2_quadratic {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    X * skewR2 σ τ ^ 2 - skewKernelB σ τ * skewR2 σ τ +
      (2 * X - C (σ * τ) * X ^ 3) = 0 := by
  rw [← skewZR1_add_X_mul_skewR2 σ τ, ← skewZR1_mul_skewR2 σ τ]
  ring

/-- Factorization of the skew kernel denominator `z u^2 - B_skew u + (2 z - σ τ z^3)` into
`(z u - z r_1) (u - r_2)`. -/
theorem skewKernelDenom_eq_mul {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewKernelDenom σ τ =
      (C (X : R⟦X⟧) * X - C (skewZR1 σ τ)) * (X - C (skewR2 σ τ)) := by
  rw [skewKernelDenom_def, ← skewZR1_add_X_mul_skewR2 σ τ, ← skewZR1_mul_skewR2 σ τ]
  simp only [map_add, map_mul]
  ring

/-! ## Section 2: Dividing Out the Bad Factor `u - r_2` -/

/-- Reduced numerator for `F(u)` after dividing out `u - r_2`. -/
noncomputable def skewReducedNumF {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (R⟦X⟧)⟦X⟧ :=
  let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0;
  -(C (skewR2 σ τ - 2 * X ^ 2 * skewKSeries σ τ 0 + X * (X - 1) * C σ * S0 -
      2 * X ^ 2 * skewGSeries σ τ 0 - 2 * X ^ 2 * skewHSeries σ τ 0 +
      X * C σ - 2 * X) + X) * C (X : R⟦X⟧)

theorem skewReducedNumF_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewReducedNumF σ τ =
      (let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0;
      -(C (skewR2 σ τ - 2 * X ^ 2 * skewKSeries σ τ 0 + X * (X - 1) * C σ * S0 -
          2 * X ^ 2 * skewGSeries σ τ 0 - 2 * X ^ 2 * skewHSeries σ τ 0 +
          X * C σ - 2 * X) + X) * C (X : R⟦X⟧)) := by rfl

/-- Reduced numerator for `G(u)` after dividing out `u - r_2`. -/
noncomputable def skewReducedNumG {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (R⟦X⟧)⟦X⟧ :=
  let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0;
  C (skewR2 σ τ * X + X ^ 3 * C (σ - 2) * S0 + X ^ 2 * C (σ * τ) - 2 * X ^ 2 - 1) +
  C (X : R⟦X⟧) * X

theorem skewReducedNumG_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewReducedNumG σ τ =
      (let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0;
      C (skewR2 σ τ * X + X ^ 3 * C (σ - 2) * S0 + X ^ 2 * C (σ * τ) - 2 * X ^ 2 - 1) +
      C (X : R⟦X⟧) * X) := by rfl

/-- Reduced numerator for `H(u)` after dividing out `u - r_2` (with the corrected leading
minus sign). -/
noncomputable def skewReducedNumH {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0;
  -C (X ^ 2 * (-1 + C τ + S0))

theorem skewReducedNumH_def {R : Type*} [CommRing R] (σ τ : R) :
    skewReducedNumH σ τ =
      (let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0;
      -C (X ^ 2 * (-1 + C τ + S0))) := by rfl

/-- Reduced numerator for `K(u)` after dividing out `u - r_2`. -/
noncomputable def skewReducedNumK {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0;
  -C (X ^ 2 * (-1 + S0))

theorem skewReducedNumK_def {R : Type*} [CommRing R] (σ τ : R) :
    skewReducedNumK σ τ =
      (let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0;
      -C (X ^ 2 * (-1 + S0))) := by rfl

/-- Reduced functional equation for `F(u)` after cancelling `u - r_2`:
`z (u - r_1) F(u) = skewReducedNumF σ τ`. -/
theorem skewReducedDenom_mul_skewFGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (C (X : R⟦X⟧) * X - C (skewZR1 σ τ)) * skewFGen σ τ = skewReducedNumF σ τ := by
  have h := skewKernelDenom_mul_skewFGen σ τ
  rw [skewKernelDenom_eq_mul] at h
  let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0
  let cF : R⟦X⟧ :=
    -2 * X ^ 2 * skewKSeries σ τ 0 + X * (X - 1) * C σ * S0 -
    2 * X ^ 2 * skewGSeries σ τ 0 - 2 * X ^ 2 * skewHSeries σ τ 0 +
    X * C σ - 2 * X
  let remF : R⟦X⟧ := -X * skewR2 σ τ * (skewR2 σ τ + cF)
  have hsplit : skewNumF σ τ = (X - C (skewR2 σ τ)) * skewReducedNumF σ τ + C remF := by
    rw [skewNumF_def, skewReducedNumF_def]
    dsimp only [remF, cF, S0]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
    ring
  rw [hsplit] at h
  exact (cancel_bad_factor (constantCoeff_skewR2 σ τ) h).2

/-- Reduced functional equation for `G(u)` after cancelling `u - r_2`:
`z (u - r_1) G(u) = skewReducedNumG σ τ`. -/
theorem skewReducedDenom_mul_skewGGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (C (X : R⟦X⟧) * X - C (skewZR1 σ τ)) * skewGGen σ τ = skewReducedNumG σ τ := by
  have h := skewKernelDenom_mul_skewGGen σ τ
  rw [skewKernelDenom_eq_mul] at h
  let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0
  let bG : R⟦X⟧ :=
    skewR2 σ τ * X + X ^ 3 * C (σ - 2) * S0 + X ^ 2 * C (σ * τ) - 2 * X ^ 2 - 1
  let aG : R⟦X⟧ :=
    -X ^ 3 * C (σ * τ) - X ^ 4 * C (σ * τ) * S0 + 2 * X ^ 2 * S0 + 2 * X
  let remG : R⟦X⟧ := aG + skewR2 σ τ * bG
  have hsplit : skewNumG σ τ = (X - C (skewR2 σ τ)) * skewReducedNumG σ τ + C remG := by
    rw [skewNumG_def, skewReducedNumG_def]
    dsimp only [remG, aG, bG, S0]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
    ring
  rw [hsplit] at h
  exact (cancel_bad_factor (constantCoeff_skewR2 σ τ) h).2

/-- Reduced functional equation for `H(u)` after cancelling `u - r_2`:
`z (u - r_1) H(u) = skewReducedNumH σ τ`. -/
theorem skewReducedDenom_mul_skewHGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (C (X : R⟦X⟧) * X - C (skewZR1 σ τ)) * skewHGen σ τ = skewReducedNumH σ τ := by
  have h := skewKernelDenom_mul_skewHGen σ τ
  rw [skewKernelDenom_eq_mul] at h
  let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0
  let aH : R⟦X⟧ :=
    (C τ * X ^ 2 + X ^ 3 * C τ * S0 + S0 - X * S0 - 1) * X
  let remH : R⟦X⟧ := aH - skewR2 σ τ * (X ^ 2 * (-1 + C τ + S0))
  have hsplit : skewNumH σ τ = (X - C (skewR2 σ τ)) * skewReducedNumH σ τ + C remH := by
    rw [skewNumH_def, skewReducedNumH_def]
    dsimp only [remH, aH, S0]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one]
    ring
  rw [hsplit] at h
  exact (cancel_bad_factor (constantCoeff_skewR2 σ τ) h).2

/-- Reduced functional equation for `K(u)` after cancelling `u - r_2`:
`z (u - r_1) K(u) = skewReducedNumK σ τ`. -/
theorem skewReducedDenom_mul_skewKGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (C (X : R⟦X⟧) * X - C (skewZR1 σ τ)) * skewKGen σ τ = skewReducedNumK σ τ := by
  have h := skewKernelDenom_mul_skewKGen σ τ
  rw [skewKernelDenom_eq_mul] at h
  let S0 : R⟦X⟧ := skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0
  let aK : R⟦X⟧ :=
    X * (X ^ 2 * C (σ * τ) - X ^ 2 * C (σ * τ) * S0 + X ^ 3 * C (σ * τ) * S0 +
      S0 - X * S0 - C τ * X ^ 2 - X ^ 3 * C τ * S0 - 1)
  let remK : R⟦X⟧ := aK - skewR2 σ τ * (X ^ 2 * (-1 + S0))
  have hsplit : skewNumK σ τ = (X - C (skewR2 σ τ)) * skewReducedNumK σ τ + C remK := by
    rw [skewNumK_def, skewReducedNumK_def]
    dsimp only [remK, aK, S0]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one]
    ring
  rw [hsplit] at h
  exact (cancel_bad_factor (constantCoeff_skewR2 σ τ) h).2

/-- Counterexample showing that omitting the leading minus sign in `skewReducedNumH` fails even at
`σ = 1, τ = 1` over `ℚ`. -/
theorem skewReducedNumH_literal_ne :
    (C (X : ℚ⟦X⟧) * X - C (skewZR1 (1 : ℚ) 1)) * skewHGen (1 : ℚ) 1 ≠
      C (X ^ 2 * (-1 + C (1 : ℚ) +
        (skewGSeries (1 : ℚ) 1 0 + skewHSeries (1 : ℚ) 1 0 + skewKSeries (1 : ℚ) 1 0))) := by
  intro hlit
  have htrue := skewReducedDenom_mul_skewHGen (1 : ℚ) 1
  rw [skewReducedNumH_def] at htrue
  have hEq : -C (X ^ 2 * (-1 + C (1 : ℚ) +
      (skewGSeries (1 : ℚ) 1 0 + skewHSeries (1 : ℚ) 1 0 + skewKSeries (1 : ℚ) 1 0))) =
      C (X ^ 2 * (-1 + C (1 : ℚ) +
        (skewGSeries (1 : ℚ) 1 0 + skewHSeries (1 : ℚ) 1 0 + skewKSeries (1 : ℚ) 1 0))) :=
    htrue.symm.trans hlit
  have h2 := congrArg (fun P ↦ coeff 2 (constantCoeff P)) hEq
  simp only [map_neg, constantCoeff_C, coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
    map_add, map_one, coeff_skewGSeries, coeff_skewHSeries, coeff_skewKSeries,
    skewLayerWeight_zero_layerG_zero, skewLayerWeight_zero_layerH,
    skewLayerWeight_zero_layerK] at h2
  norm_num at h2

/-! ## Section 3: Total Skew Generating Function `F(u) + G(u) + H(u) + K(u) = 𝒜 / ℬ` -/

/-- Numerator `𝒜 ∈ R⟦X⟧` of the total skew Motzkin generating function `F(u) + G(u) + H(u) + K(u)`
(independent of `u`). -/
noncomputable def skewTotalNum {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) : R⟦X⟧ :=
  skewR2 σ τ * X ^ 3 * C (σ * τ) - skewR2 σ τ * X ^ 3 * C τ - skewR2 σ τ * X -
  X ^ 5 * C (σ ^ 2 * τ ^ 2) + 2 * X ^ 5 * C τ - X ^ 5 * C (τ ^ 2) -
  3 * X ^ 5 * C (σ * τ) + 2 * X ^ 5 * C (τ ^ 2 * σ) + X ^ 5 * C (σ ^ 2 * τ) -
  X ^ 4 * C (σ * τ) + X ^ 4 * C (σ ^ 2 * τ ^ 2) - X ^ 4 * C (σ * τ ^ 2) +
  2 * X ^ 4 * C τ - 2 * X ^ 3 * C τ + 2 * X ^ 3 + 2 * X ^ 3 * C (σ * τ) -
  X ^ 3 * C σ - 2 * X ^ 2 * C (σ * τ) + C τ * X ^ 2 - X + 1

theorem skewTotalNum_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewTotalNum σ τ =
      skewR2 σ τ * X ^ 3 * C (σ * τ) - skewR2 σ τ * X ^ 3 * C τ - skewR2 σ τ * X -
      X ^ 5 * C (σ ^ 2 * τ ^ 2) + 2 * X ^ 5 * C τ - X ^ 5 * C (τ ^ 2) -
      3 * X ^ 5 * C (σ * τ) + 2 * X ^ 5 * C (τ ^ 2 * σ) + X ^ 5 * C (σ ^ 2 * τ) -
      X ^ 4 * C (σ * τ) + X ^ 4 * C (σ ^ 2 * τ ^ 2) - X ^ 4 * C (σ * τ ^ 2) +
      2 * X ^ 4 * C τ - 2 * X ^ 3 * C τ + 2 * X ^ 3 + 2 * X ^ 3 * C (σ * τ) -
      X ^ 3 * C σ - 2 * X ^ 2 * C (σ * τ) + C τ * X ^ 2 - X + 1 := by rfl

/-- Denominator `ℬ ∈ (R⟦X⟧)⟦X⟧` of the total skew Motzkin generating function
`F(u) + G(u) + H(u) + K(u)`. -/
noncomputable def skewTotalDenom {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (R⟦X⟧)⟦X⟧ :=
  (C (skewR2 σ τ * X + X ^ 3 * C τ + X ^ 3 * C σ - 2 * X ^ 3 - X ^ 3 * C (σ * τ) +
      X ^ 2 * C (σ * τ) - 2 * X ^ 2 + X - 1) + C (X : R⟦X⟧) * X) *
  C (skewR2 σ τ * X + X ^ 3 * C τ - X ^ 3 * C (σ * τ) + X ^ 2 * C (σ * τ) + X - 1)

theorem skewTotalDenom_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    skewTotalDenom σ τ =
      (C (skewR2 σ τ * X + X ^ 3 * C τ + X ^ 3 * C σ - 2 * X ^ 3 - X ^ 3 * C (σ * τ) +
          X ^ 2 * C (σ * τ) - 2 * X ^ 2 + X - 1) + C (X : R⟦X⟧) * X) *
      C (skewR2 σ τ * X + X ^ 3 * C τ - X ^ 3 * C (σ * τ) + X ^ 2 * C (σ * τ) + X - 1) := by
  rfl

/-- Since `f_0(z) = 0`, the skew excursion generating series equals
`g_0(z) + h_0(z) + k_0(z)`. -/
theorem skewExcursionSeries_eq_sum {R : Type*} [Semiring R] (σ τ : R) :
    skewExcursionSeries σ τ =
      skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0 := by
  ext n
  have hf : skewLayerWeight σ τ n .layerF 0 = 0 := by cases n <;> simp
  simp [skewTotalWeight_def, hf]

private theorem neg_skewZR1_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    -skewZR1 σ τ =
      skewR2 σ τ * X + X ^ 3 * C τ + X ^ 3 * C σ - 2 * X ^ 3 - X ^ 3 * C (σ * τ) +
      X ^ 2 * C (σ * τ) - 2 * X ^ 2 + X - 1 := by
  have h := skewZR1_add_X_mul_skewR2 σ τ
  have hsub : -skewZR1 σ τ = X * skewR2 σ τ - skewKernelB σ τ := by
    rw [← h]; ring
  rw [hsub, skewKernelB_def]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

/-- Linear equation determining the skew excursion series `S_0 = G(0) + H(0) + K(0)` from the
bad kernel root `r_2`. -/
theorem skewS0_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (skewR2 σ τ * X + X ^ 3 * C τ - X ^ 3 * C (σ * τ) + X ^ 2 * C (σ * τ) + X - 1) *
      skewExcursionSeries σ τ =
    skewR2 σ τ * X + X ^ 2 * C (σ * τ - τ) - 1 := by
  have hG0 := congrArg constantCoeff (skewReducedDenom_mul_skewGGen σ τ)
  have hH0 := congrArg constantCoeff (skewReducedDenom_mul_skewHGen σ τ)
  have hK0 := congrArg constantCoeff (skewReducedDenom_mul_skewKGen σ τ)
  rw [skewReducedNumG_def] at hG0
  rw [skewReducedNumH_def] at hH0
  rw [skewReducedNumK_def] at hK0
  simp only [map_mul, map_add, map_sub, map_neg, constantCoeff_C, constantCoeff_X, mul_zero,
    zero_sub, add_zero] at hG0 hH0 hK0
  have hG0' : -skewZR1 σ τ * skewGSeries σ τ 0 =
      skewR2 σ τ * X + X ^ 3 * (C σ - C 2) * skewExcursionSeries σ τ +
      X ^ 2 * (C σ * C τ) - 2 * X ^ 2 - 1 := by
    simpa only [← skewExcursionSeries_eq_sum σ τ, ← coeff_zero_eq_constantCoeff,
      coeff_skewGGen] using hG0
  have hH0' : -skewZR1 σ τ * skewHSeries σ τ 0 =
      -(X ^ 2 * (-1 + C τ + skewExcursionSeries σ τ)) := by
    simpa only [← skewExcursionSeries_eq_sum σ τ, ← coeff_zero_eq_constantCoeff,
      coeff_skewHGen] using hH0
  have hK0' : -skewZR1 σ τ * skewKSeries σ τ 0 =
      -(X ^ 2 * (-1 + skewExcursionSeries σ τ)) := by
    simpa only [← skewExcursionSeries_eq_sum σ τ, ← coeff_zero_eq_constantCoeff,
      coeff_skewKGen] using hK0
  have hsum : -skewZR1 σ τ * skewExcursionSeries σ τ =
      (skewR2 σ τ * X + X ^ 3 * (C σ - C 2) * skewExcursionSeries σ τ +
        X ^ 2 * (C σ * C τ) - 2 * X ^ 2 - 1) +
      -(X ^ 2 * (-1 + C τ + skewExcursionSeries σ τ)) +
      -(X ^ 2 * (-1 + skewExcursionSeries σ τ)) := by
    conv_lhs => rw [skewExcursionSeries_eq_sum]
    rw [mul_add, mul_add, hG0', hH0', hK0']
  rw [neg_skewZR1_eq] at hsum
  simp only [map_sub, map_mul, map_ofNat] at hsum ⊢
  apply sub_eq_zero.mp
  have hzero :
      (skewR2 σ τ * X + X ^ 3 * C τ + X ^ 3 * C σ - 2 * X ^ 3 - X ^ 3 * (C σ * C τ) +
        X ^ 2 * (C σ * C τ) - 2 * X ^ 2 + X - 1) * skewExcursionSeries σ τ -
      ((skewR2 σ τ * X + X ^ 3 * (C σ - 2) * skewExcursionSeries σ τ +
          X ^ 2 * (C σ * C τ) - 2 * X ^ 2 - 1) +
        -(X ^ 2 * (-1 + C τ + skewExcursionSeries σ τ)) +
        -(X ^ 2 * (-1 + skewExcursionSeries σ τ))) = 0 :=
    sub_eq_zero.mpr hsum
  rw [← hzero]
  ring

/-- Total skew generating function identity `ℬ * (F(u) + G(u) + H(u) + K(u)) = 𝒜`. -/
theorem skewTotalDenom_mul_sum_eq_skewTotalNum {R : Type*} [CommRing R] [Invertible (2 : R)]
    (σ τ : R) :
    skewTotalDenom σ τ *
      (skewFGen σ τ + skewGGen σ τ + skewHGen σ τ + skewKGen σ τ) =
    C (skewTotalNum σ τ) := by
  let B2 : R⟦X⟧ :=
    skewR2 σ τ * X + X ^ 3 * C τ - X ^ 3 * C (σ * τ) + X ^ 2 * C (σ * τ) + X - 1
  have hDenom : skewTotalDenom σ τ = (C (X : R⟦X⟧) * X - C (skewZR1 σ τ)) * C B2 := by
    rw [skewTotalDenom_def, ← neg_skewZR1_eq]
    simp only [map_neg]
    ring
  have hSum : (C (X : R⟦X⟧) * X - C (skewZR1 σ τ)) *
      (skewFGen σ τ + skewGGen σ τ + skewHGen σ τ + skewKGen σ τ) =
      skewReducedNumF σ τ + skewReducedNumG σ τ + skewReducedNumH σ τ + skewReducedNumK σ τ := by
    rw [mul_add, mul_add, mul_add, skewReducedDenom_mul_skewFGen, skewReducedDenom_mul_skewGGen,
      skewReducedDenom_mul_skewHGen, skewReducedDenom_mul_skewKGen]
  have hRedSum :
      skewReducedNumF σ τ + skewReducedNumG σ τ + skewReducedNumH σ τ + skewReducedNumK σ τ =
      C (X ^ 2 * C (σ - 2) * skewExcursionSeries σ τ +
        X ^ 2 * C (2 - σ - τ + σ * τ) - 1) := by
    rw [skewReducedNumF_def, skewReducedNumG_def, skewReducedNumH_def, skewReducedNumK_def,
      skewExcursionSeries_eq_sum]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
    ring
  rw [hDenom, mul_right_comm, hSum, hRedSum, ← map_mul]
  congr 1
  have hS0 : B2 * skewExcursionSeries σ τ = skewR2 σ τ * X + X ^ 2 * C (σ * τ - τ) - 1 :=
    skewS0_eq σ τ
  calc
    (X ^ 2 * C (σ - 2) * skewExcursionSeries σ τ +
        X ^ 2 * C (2 - σ - τ + σ * τ) - 1) * B2
        = X ^ 2 * C (σ - 2) * (B2 * skewExcursionSeries σ τ) +
          B2 * (X ^ 2 * C (2 - σ - τ + σ * τ) - 1) := by ring
    _ = X ^ 2 * C (σ - 2) * (skewR2 σ τ * X + X ^ 2 * C (σ * τ - τ) - 1) +
          B2 * (X ^ 2 * C (2 - σ - τ + σ * τ) - 1) := by rw [hS0]
    _ = skewTotalNum σ τ := by
          rw [skewTotalNum_def]
          dsimp only [B2]
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
          ring

/-! ## Section 4: Skew Motzkin Series Expansions and OEIS A082582 -/

/-- No skew Motzkin path of length `n` can end at height `i > n`. -/
theorem skewTotalWeight_eq_zero_of_lt {R : Type*} [Semiring R] (σ τ : R)
    {n i : ℕ} (h : n < i) : skewTotalWeight σ τ n i = 0 := by
  rw [skewTotalWeight_def, skewLayerWeight_eq_zero_of_lt σ τ .layerF h,
    skewLayerWeight_eq_zero_of_lt σ τ .layerG h,
    skewLayerWeight_eq_zero_of_lt σ τ .layerH h,
    skewLayerWeight_eq_zero_of_lt σ τ .layerK h]
  simp

/-- Total weight of open skew Motzkin paths of length `n` (ending at any height `0 ≤ i ≤ n`),
giving the `z^n` coefficient of `F(1) + G(1) + H(1) + K(1)`. -/
def skewOpenWeight {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), skewTotalWeight σ τ n i

theorem skewOpenWeight_def {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    skewOpenWeight σ τ n = ∑ i ∈ Finset.range (n + 1), skewTotalWeight σ τ n i := by rfl

/-- Combinatorial expression for `skewOpenWeight σ τ n` as the weighted sum over all admissible
open skew Motzkin paths of length `n`. -/
theorem skewOpenWeight_eq_sum {R : Type*} [CommSemiring R] (σ τ : R) (n : ℕ) :
    skewOpenWeight σ τ n =
      ∑ i ∈ Finset.range (n + 1),
        ∑ ω ∈ (Finset.univ : Finset (SkewMotzkinPath n 0 i)).filter IsSkewAdmissible,
          σ ^ skewCountDU ω * τ ^ skewCountUD ω := by
  rw [skewOpenWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact skewTotalWeight_eq_sum σ τ n i

/-! ### Private Memoized Bivariate Polynomial Evaluator for Exact Expansions -/

private def evalUni {R : Type*} [CommSemiring R] (x : R) : List ℕ → R
  | [] => 0
  | c :: cs => (c : R) + x * evalUni x cs

private def uniAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: uniAdd p q

private theorem evalUni_uniAdd {R : Type*} [CommSemiring R] (x : R) :
    ∀ p q : List ℕ, evalUni x (uniAdd p q) = evalUni x p + evalUni x q
  | [], q => by simp [uniAdd, evalUni]
  | a :: p, [] => by simp [uniAdd, evalUni]
  | a :: p, b :: q => by
    simp only [uniAdd, evalUni, Nat.cast_add, evalUni_uniAdd x p q]
    ring

private def evalBiv {R : Type*} [CommSemiring R] (σ τ : R) : List (List ℕ) → R
  | [] => 0
  | p :: ps => evalUni τ p + σ * evalBiv σ τ ps

private def bivAdd : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => uniAdd a b :: bivAdd p q

private theorem evalBiv_bivAdd {R : Type*} [CommSemiring R] (σ τ : R) :
    ∀ p q : List (List ℕ), evalBiv σ τ (bivAdd p q) = evalBiv σ τ p + evalBiv σ τ q
  | [], q => by simp [bivAdd, evalBiv]
  | a :: p, [] => by simp [bivAdd, evalBiv]
  | a :: p, b :: q => by
    simp only [bivAdd, evalBiv, evalUni_uniAdd, evalBiv_bivAdd σ τ p q]
    ring

private def bivMulS (p : List (List ℕ)) : List (List ℕ) :=
  [] :: p

private theorem evalBiv_bivMulS {R : Type*} [CommSemiring R] (σ τ : R) (p : List (List ℕ)) :
    evalBiv σ τ (bivMulS p) = σ * evalBiv σ τ p := by
  simp [bivMulS, evalBiv, evalUni]

private def bivMulT (p : List (List ℕ)) : List (List ℕ) :=
  p.map (0 :: ·)

private theorem evalBiv_bivMulT {R : Type*} [CommSemiring R] (σ τ : R) :
    ∀ p : List (List ℕ), evalBiv σ τ (bivMulT p) = τ * evalBiv σ τ p
  | [] => by simp [bivMulT, evalBiv]
  | a :: p => by
    simp only [bivMulT, List.map_cons, evalBiv, evalUni, Nat.cast_zero, zero_add]
    rw [show p.map (0 :: ·) = bivMulT p from rfl, evalBiv_bivMulT σ τ p]
    ring

private abbrev SkewCell := List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)

private def getCell (row : List SkewCell) (i : ℕ) : SkewCell :=
  row[i]?.getD ([], [], [], [])

private def skewStepRow (prev : List SkewCell) (n : ℕ) : List SkewCell :=
  (List.range (n + 2)).map fun i ↦
    let f :=
      match i with
      | 0 => []
      | i' + 1 =>
        let c := getCell prev i'
        bivAdd (bivAdd c.1 c.2.1) (bivMulS c.2.2.1)
    let c0 := getCell prev i
    let g := bivAdd (bivAdd (bivAdd c0.1 c0.2.1) c0.2.2.1) c0.2.2.2
    let c1 := getCell prev (i + 1)
    let h := bivAdd (bivAdd (bivAdd (bivMulT c1.1) c1.2.1) c1.2.2.1) c1.2.2.2
    let k := bivAdd (bivAdd c1.2.1 c1.2.2.1) c1.2.2.2
    (f, g, h, k)

private def skewRowBiv : ℕ → List SkewCell
  | 0 => [([], [[1]], [], [])]
  | n + 1 => skewStepRow (skewRowBiv n) n

private theorem evalBiv_getCell_skewRowBiv {R : Type*} [CommSemiring R] (σ τ : R) :
    ∀ n i : ℕ,
      evalBiv σ τ (getCell (skewRowBiv n) i).1 = skewLayerWeight σ τ n .layerF i ∧
      evalBiv σ τ (getCell (skewRowBiv n) i).2.1 = skewLayerWeight σ τ n .layerG i ∧
      evalBiv σ τ (getCell (skewRowBiv n) i).2.2.1 = skewLayerWeight σ τ n .layerH i ∧
      evalBiv σ τ (getCell (skewRowBiv n) i).2.2.2 = skewLayerWeight σ τ n .layerK i
  | 0, i => by
    cases i with
    | zero => simp [skewRowBiv, getCell, evalBiv, evalUni]
    | succ i' => simp [skewRowBiv, getCell, evalBiv]
  | n + 1, i => by
    have ih := evalBiv_getCell_skewRowBiv (R := R) σ τ n
    by_cases hi : i < n + 2
    · have hget : getCell (skewRowBiv (n + 1)) i =
          (match i with
            | 0 => []
            | i' + 1 =>
              let c := getCell (skewRowBiv n) i'
              bivAdd (bivAdd c.1 c.2.1) (bivMulS c.2.2.1),
           let c0 := getCell (skewRowBiv n) i
           bivAdd (bivAdd (bivAdd c0.1 c0.2.1) c0.2.2.1) c0.2.2.2,
           let c1 := getCell (skewRowBiv n) (i + 1)
           bivAdd (bivAdd (bivAdd (bivMulT c1.1) c1.2.1) c1.2.2.1) c1.2.2.2,
           let c1 := getCell (skewRowBiv n) (i + 1)
           bivAdd (bivAdd c1.2.1 c1.2.2.1) c1.2.2.2) := by
        cases i <;> simp [skewRowBiv, skewStepRow, getCell, hi]
      rw [hget]
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases i with
        | zero => simp [evalBiv]
        | succ i' =>
          have h' := ih i'
          simp [evalBiv_bivAdd, evalBiv_bivMulS, h'.1, h'.2.1, h'.2.2.1]
      · have h0 := ih i
        simp [evalBiv_bivAdd, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
      · have h1 := ih (i + 1)
        simp [evalBiv_bivAdd, evalBiv_bivMulT, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
      · have h1 := ih (i + 1)
        simp [evalBiv_bivAdd, h1.2.1, h1.2.2.1, h1.2.2.2]
    · have hgt : n + 1 < i := by omega
      have hget : getCell (skewRowBiv (n + 1)) i = ([], [], [], []) := by
        simp [skewRowBiv, skewStepRow, getCell, hi]
      rw [hget]
      simp [evalBiv, skewLayerWeight_eq_zero_of_lt σ τ _ hgt]

private def skewTotalBiv (n i : ℕ) : List (List ℕ) :=
  let c := getCell (skewRowBiv n) i
  bivAdd (bivAdd (bivAdd c.1 c.2.1) c.2.2.1) c.2.2.2

private theorem evalBiv_skewTotalBiv {R : Type*} [CommSemiring R] (σ τ : R) (n i : ℕ) :
    evalBiv σ τ (skewTotalBiv n i) = skewTotalWeight σ τ n i := by
  have h := evalBiv_getCell_skewRowBiv (R := R) σ τ n i
  simp [skewTotalBiv, skewTotalWeight_def, evalBiv_bivAdd, h.1, h.2.1, h.2.2.1, h.2.2.2]

private def skewOpenBivAux (n : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | m + 1 => bivAdd (skewOpenBivAux n m) (skewTotalBiv n m)

private theorem evalBiv_skewOpenBivAux {R : Type*} [CommSemiring R] (σ τ : R) (n m : ℕ) :
    evalBiv σ τ (skewOpenBivAux n m) = ∑ i ∈ Finset.range m, skewTotalWeight σ τ n i := by
  induction m with
  | zero => simp [skewOpenBivAux, evalBiv]
  | succ m ih =>
    rw [skewOpenBivAux, evalBiv_bivAdd, ih, evalBiv_skewTotalBiv, Finset.sum_range_succ]

private def skewOpenBiv (n : ℕ) : List (List ℕ) :=
  skewOpenBivAux n (n + 1)

private theorem evalBiv_skewOpenBiv {R : Type*} [CommSemiring R] (σ τ : R) (n : ℕ) :
    evalBiv σ τ (skewOpenBiv n) = skewOpenWeight σ τ n := by
  rw [skewOpenBiv, evalBiv_skewOpenBivAux, skewOpenWeight_def]

/-! ### Explicit Skew Excursion Expansions (`n = 0, ..., 8`) -/

/-- Coefficient of `z^0` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_0 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 0 0 = 1 := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 0 0 = [[1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^1` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_1 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 1 0 = 1 := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 1 0 = [[1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^2` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_2 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 2 0 = τ + 1 := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 2 0 = [[1, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^3` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_3 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 3 0 = 3 + 2 * τ := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 3 0 = [[3, 2]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^4` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_4 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 4 0 = τ ^ 2 * σ + 7 + 5 * τ := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 4 0 = [[7, 5], [0, 0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^5` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_5 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 5 0 = τ ^ 2 + 3 * σ * τ + 2 * τ ^ 2 * σ + 17 + 12 * τ := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 5 0 = [[17, 12, 1], [0, 3, 2]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^6` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_6 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 6 0 =
      2 * σ + 3 * τ ^ 2 + 9 * σ * τ + 8 * τ ^ 2 * σ + σ ^ 2 * τ ^ 3 + 41 + 33 * τ := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 6 0 = [[41, 33, 3], [2, 9, 8], [0, 0, 0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^7` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_7 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 7 0 =
      8 * σ + 12 * τ ^ 2 + 34 * σ * τ + 24 * τ ^ 2 * σ + 2 * σ ^ 2 * τ ^ 3 +
      2 * σ * τ ^ 3 + 4 * σ ^ 2 * τ ^ 2 + 103 + 86 * τ := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 7 0 = [[103, 86, 12], [8, 34, 24, 2], [0, 0, 4, 2]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^8` in the skew excursion series `F(0) + G(0) + H(0) + K(0)`. -/
theorem skewTotalWeight_excursion_8 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewTotalWeight σ τ 8 0 =
      32 * σ + 40 * τ ^ 2 + 110 * σ * τ + 83 * τ ^ 2 * σ + 12 * σ ^ 2 * τ ^ 3 +
      6 * σ * τ ^ 3 + 12 * σ ^ 2 * τ ^ 2 + 5 * σ ^ 2 * τ + τ ^ 3 + σ ^ 3 * τ ^ 4 +
      259 + 233 * τ := by
  rw [← evalBiv_skewTotalBiv]
  have h : skewTotalBiv 8 0 =
      [[259, 233, 40, 1], [32, 110, 83, 6], [0, 5, 12, 12], [0, 0, 0, 0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-! ### Explicit Open Skew Motzkin Expansions (`n = 0, ..., 7`) -/

/-- Coefficient of `z^0` in the open skew Motzkin series `F(1) + G(1) + H(1) + K(1)`. -/
theorem skewOpenWeight_0 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewOpenWeight σ τ 0 = 1 := by
  rw [← evalBiv_skewOpenBiv]
  have h : skewOpenBiv 0 = [[1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^1` in the open skew Motzkin series `F(1) + G(1) + H(1) + K(1)`. -/
theorem skewOpenWeight_1 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewOpenWeight σ τ 1 = 2 := by
  rw [← evalBiv_skewOpenBiv]
  have h : skewOpenBiv 1 = [[2]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^2` in the open skew Motzkin series `F(1) + G(1) + H(1) + K(1)`. -/
theorem skewOpenWeight_2 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewOpenWeight σ τ 2 = 4 + τ := by
  rw [← evalBiv_skewOpenBiv]
  have h : skewOpenBiv 2 = [[4, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^3` in the open skew Motzkin series `F(1) + G(1) + H(1) + K(1)`. -/
theorem skewOpenWeight_3 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewOpenWeight σ τ 3 = 3 * τ + τ * σ + 10 := by
  rw [← evalBiv_skewOpenBiv]
  have h : skewOpenBiv 3 = [[10, 3], [0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^4` in the open skew Motzkin series `F(1) + G(1) + H(1) + K(1)`. -/
theorem skewOpenWeight_4 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewOpenWeight σ τ 4 = 24 + 4 * τ * σ + 10 * τ + σ * τ ^ 2 + σ := by
  rw [← evalBiv_skewOpenBiv]
  have h : skewOpenBiv 4 = [[24, 10], [1, 4, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^5` in the open skew Motzkin series `F(1) + G(1) + H(1) + K(1)`. -/
theorem skewOpenWeight_5 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewOpenWeight σ τ 5 =
      16 * τ * σ + 5 * σ + 30 * τ + 60 + 4 * σ * τ ^ 2 + τ ^ 2 + σ ^ 2 * τ ^ 2 := by
  rw [← evalBiv_skewOpenBiv]
  have h : skewOpenBiv 5 = [[60, 30, 1], [5, 16, 4], [0, 0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^6` in the open skew Motzkin series `F(1) + G(1) + H(1) + K(1)`. -/
theorem skewOpenWeight_6 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewOpenWeight σ τ 6 =
      5 * σ ^ 2 * τ ^ 2 + 53 * τ * σ + 152 + 21 * σ + 5 * τ ^ 2 + 90 * τ +
      19 * σ * τ ^ 2 + 2 * σ ^ 2 * τ + τ ^ 3 * σ ^ 2 := by
  rw [← evalBiv_skewOpenBiv]
  have h : skewOpenBiv 6 = [[152, 90, 5], [21, 53, 19], [0, 2, 5, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^7` in the open skew Motzkin series `F(1) + G(1) + H(1) + K(1)`. -/
theorem skewOpenWeight_7 {R : Type*} [CommSemiring R] (σ τ : R) :
    skewOpenWeight σ τ 7 =
      392 + τ ^ 3 * σ ^ 3 + 5 * τ ^ 3 * σ ^ 2 + 2 * τ ^ 3 * σ + 24 * τ ^ 2 +
      12 * σ ^ 2 * τ + 75 * σ + σ ^ 2 + 72 * σ * τ ^ 2 + 25 * σ ^ 2 * τ ^ 2 +
      178 * τ * σ + 262 * τ := by
  rw [← evalBiv_skewOpenBiv]
  have h : skewOpenBiv 7 =
      [[392, 262, 24], [75, 178, 72, 2], [1, 12, 25, 5], [0, 0, 0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-! ### OEIS A082582 Specialization (`σ = τ = 1`) -/

/-- At `σ = τ = 1`, the skew Motzkin excursion counts reproduce OEIS A082582:
`1, 1, 2, 5, 13, 35, 97, 275, 794`. -/
theorem skewExcursion_oeis_A082582 :
    [0, 1, 2, 3, 4, 5, 6, 7, 8].map (fun n ↦ skewTotalWeight (1 : ℕ) 1 n 0) =
      [1, 1, 2, 5, 13, 35, 97, 275, 794] := by
  simp only [List.map_cons, List.map_nil, skewTotalWeight_excursion_0,
    skewTotalWeight_excursion_1, skewTotalWeight_excursion_2, skewTotalWeight_excursion_3,
    skewTotalWeight_excursion_4, skewTotalWeight_excursion_5, skewTotalWeight_excursion_6,
    skewTotalWeight_excursion_7, skewTotalWeight_excursion_8]
  norm_num

end Papers.arxiv_2501_13645
