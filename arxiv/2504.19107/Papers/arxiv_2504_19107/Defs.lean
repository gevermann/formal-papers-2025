module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takiko Sasaki, Kerun Shao, Hiroyuki Takamura, "Slicing method for nonlinear integral inequalities
related to critical nonlinear wave equations", arXiv:2504.19107 (published in AIMS Mathematics,
10(7) (2025), 16796-16803, DOI: 10.3934/math.2025754), https://arxiv.org/abs/2504.19107.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Definitions for the Slicing Method on Nonlinear Integral Inequalities

Defines the system of nonlinear integral inequalities, exponent constraints, and lifespan-bound
constants studied in Takiko Sasaki, Kerun Shao, and Hiroyuki Takamura, *Slicing method for
nonlinear integral inequalities related to critical nonlinear wave equations*
(`arXiv:2504.19107`, AIMS Mathematics 10(7) (2025), 16796–16803).

All definitions live directly on canonical real-valued functions `H : ℝ → ℝ`, continuous on
`Set.Ico R T`, using Mathlib's `intervalIntegral` and `tprod`.

## Main declarations

- `Papers.arxiv_2504_19107.SatisfiesNII`: the system of two integral inequalities on
  `[R, T)`.
- `Papers.arxiv_2504_19107.ExponentCond`: the exponent conditions from the paper.
- `Papers.arxiv_2504_19107.slicingProd`: the convergent infinite product
  `∏' k : ℕ, (1 + (2 : ℝ) ^ (-(k + 1 : ℤ)))` (`∏_{k=1}^∞ (1 + 2^{-k})`).
- `Papers.arxiv_2504_19107.slicingRadius`: `R_∞ = R * ∏_{k=1}^∞ (1 + 2^{-k})`.
- `Papers.arxiv_2504_19107.slicingConstC`,
  `Papers.arxiv_2504_19107.slicingConstD`: the constants `C` and `D` in the lifespan
  bound.
- `Papers.arxiv_2504_19107.lifespanExponent`: the denominator
  `x + z + 1 + (c - b) * (p - 1)` in the exponent of `(A⁻¹ * D)`.
- `Papers.arxiv_2504_19107.lifespanBound`: the upper bound
  `exp (max (2 * log R_∞) ((A⁻¹ * D) ^ ((p - 1) / (x + z + 1 + (c - b) * (p - 1)))))`.
- `Papers.arxiv_2504_19107.glasseyExponent`,
  `Papers.arxiv_2504_19107.straussExponent`: the Glassey and Strauss critical exponents
  `p_G(n)` and `p_S(n)` for `n ≥ 2`.

## Source correspondence

All references are to `arXiv:2504.19107`:
- System Eq. (1.1): `SatisfiesNII`.
- Exponent assumptions Eq. (1.2): `ExponentCond`.
- Glassey and Strauss exponents (Section 1): `glasseyExponent`, `straussExponent`.
- Constants `R_∞`, `D`, and bound Eq. (2.1) (Theorem 2.1):
  `slicingProd`, `slicingRadius`, `slicingConstC`, `slicingConstD`, `lifespanExponent`,
  `lifespanBound`.

See `README.md#formalization-notes` for the two additional hypotheses (`0 ≤ z` and
`0 < lifespanExponent b c x z p`) needed for the main theorem, together with counterexamples.
-/

open scoped Topology
open MeasureTheory Set Real

namespace Papers.arxiv_2504_19107

@[expose] public section

/-- The system of nonlinear integral inequalities on `[R, T)` for a continuous function
`H : ℝ → ℝ`:
1. `H(t) ≥ A * t^a * (log t)^{-b} * (log (t / R))^c` for all `t ∈ [R, T)`,
2. `H(t) ≥ B * (log t)^x * ∫_R^t (∫_R^s r^y * (log (r / R))^z * |H(r)|^p dr) ds`
   for all `t ∈ [R, T)`,
together with the standing continuity and integrability conditions ensuring that the iterated
integral is well defined on `[R, s]` and `[R, t]` for every `R ≤ s ≤ t < T`. -/
def SatisfiesNII (H : ℝ → ℝ) (A B R T a b c x y z p : ℝ) : Prop :=
  ContinuousOn H (Ico R T) ∧
  (∀ t ∈ Ico R T,
    A * t ^ a * (log t) ^ (-b) * (log (t / R)) ^ c ≤ H t) ∧
  (∀ t ∈ Ico R T,
    (∀ s ∈ Icc R t, IntervalIntegrable
      (fun r ↦ r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R s) ∧
    IntervalIntegrable
      (fun s ↦ ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R t ∧
    B * (log t) ^ x *
      (∫ s in R..t, ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) ≤ H t)

/-- Unfolding lemma for `SatisfiesNII`. -/
lemma satisfiesNII_def (H : ℝ → ℝ) (A B R T a b c x y z p : ℝ) :
    SatisfiesNII H A B R T a b c x y z p ↔
      ContinuousOn H (Ico R T) ∧
      (∀ t ∈ Ico R T,
        A * t ^ a * (log t) ^ (-b) * (log (t / R)) ^ c ≤ H t) ∧
      (∀ t ∈ Ico R T,
        (∀ s ∈ Icc R t, IntervalIntegrable
          (fun r ↦ r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R s) ∧
        IntervalIntegrable
          (fun s ↦ ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R t ∧
        B * (log t) ^ x *
          (∫ s in R..t, ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) ≤ H t) :=
  Iff.rfl

/-- The exponent conditions on `(a, b, c, x, y, z, p)`:
`1 < p`, `a ≤ 1`, `max 0 (x / (p - 1)) ≤ b`, `y + p * a = -1`, `-1 < z + c * p`, and
`c - 1 ≤ z + c * p`. -/
def ExponentCond (a b c x y z p : ℝ) : Prop :=
  1 < p ∧ a ≤ 1 ∧ max 0 (x / (p - 1)) ≤ b ∧
    y + p * a = -1 ∧ -1 < z + c * p ∧ c - 1 ≤ z + c * p

/-- Unfolding lemma for `ExponentCond`. -/
lemma exponentCond_def (a b c x y z p : ℝ) :
    ExponentCond a b c x y z p ↔
      1 < p ∧ a ≤ 1 ∧ max 0 (x / (p - 1)) ≤ b ∧
        y + p * a = -1 ∧ -1 < z + c * p ∧ c - 1 ≤ z + c * p :=
  Iff.rfl

/-- The convergent infinite product `∏_{k=1}^∞ (1 + 2^{-k})`, indexed over `ℕ` via `k + 1`. -/
noncomputable def slicingProd : ℝ :=
  ∏' k : ℕ, (1 + (2 : ℝ) ^ (-(k + 1 : ℤ)))

/-- Unfolding lemma for `slicingProd`. -/
lemma slicingProd_def :
    slicingProd = ∏' k : ℕ, (1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) :=
  rfl

/-- The limiting radius `R_∞ = R * ∏_{k=1}^∞ (1 + 2^{-k})`. -/
noncomputable def slicingRadius (R : ℝ) : ℝ :=
  R * slicingProd

/-- Unfolding lemma for `slicingRadius`. -/
lemma slicingRadius_def (R : ℝ) : slicingRadius R = R * slicingProd :=
  rfl

/-- The intermediate constant `C = B⁻¹ * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p)`. -/
noncomputable def slicingConstC (B c z p : ℝ) : ℝ :=
  B⁻¹ * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p)

/-- Unfolding lemma for `slicingConstC`. -/
lemma slicingConstC_def (B c z p : ℝ) :
    slicingConstC B c z p = B⁻¹ * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p) :=
  rfl

/-- The constant
`D = 2 ^ (c + (p + (z + 1) * (p - 1)) / (p - 1)^2) * p ^ (p / (p - 1)^2) * C ^ (1 / (p - 1))`. -/
noncomputable def slicingConstD (B c z p : ℝ) : ℝ :=
  (2 : ℝ) ^ (c + (p + (z + 1) * (p - 1)) / (p - 1) ^ 2) *
    p ^ (p / (p - 1) ^ 2) *
    (slicingConstC B c z p) ^ (1 / (p - 1))

/-- Unfolding lemma for `slicingConstD`. -/
lemma slicingConstD_def (B c z p : ℝ) :
    slicingConstD B c z p =
      (2 : ℝ) ^ (c + (p + (z + 1) * (p - 1)) / (p - 1) ^ 2) *
        p ^ (p / (p - 1) ^ 2) *
        (slicingConstC B c z p) ^ (1 / (p - 1)) :=
  rfl

/-- The effective logarithmic exponent `x + z + 1 + (c - b) * (p - 1)` appearing in the
denominator of the lifespan bound. -/
def lifespanExponent (b c x z p : ℝ) : ℝ :=
  x + z + 1 + (c - b) * (p - 1)

/-- Unfolding lemma for `lifespanExponent`. -/
lemma lifespanExponent_def (b c x z p : ℝ) :
    lifespanExponent b c x z p = x + z + 1 + (c - b) * (p - 1) :=
  rfl

/-- The upper bound on the lifespan `T`:
`exp (max (2 * log R_∞) ((A⁻¹ * D) ^ ((p - 1) / (x + z + 1 + (c - b) * (p - 1)))))`. -/
noncomputable def lifespanBound (A B R b c x z p : ℝ) : ℝ :=
  exp (max (2 * log (slicingRadius R))
    ((A⁻¹ * slicingConstD B c z p) ^ ((p - 1) / lifespanExponent b c x z p)))

/-- Unfolding lemma for `lifespanBound`. -/
lemma lifespanBound_def (A B R b c x z p : ℝ) :
    lifespanBound A B R b c x z p =
      exp (max (2 * log (slicingRadius R))
        ((A⁻¹ * slicingConstD B c z p) ^ ((p - 1) / lifespanExponent b c x z p))) :=
  rfl

/-- The Glassey critical exponent `((n : ℝ) + 1) / ((n : ℝ) - 1)` as a total function of
`n : ℕ` (intended for spatial dimensions `n ≥ 2`, as guarded in `one_lt_glasseyExponent`). -/
noncomputable def glasseyExponent (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / ((n : ℝ) - 1)

/-- Unfolding lemma for `glasseyExponent`. -/
lemma glasseyExponent_def (n : ℕ) :
    glasseyExponent n = ((n : ℝ) + 1) / ((n : ℝ) - 1) :=
  rfl

/-- The Strauss critical exponent `((n : ℝ) + 1 + √(n^2 + 10n - 7)) / (2(n - 1))` as a total
function of `n : ℕ` (intended for spatial dimensions `n ≥ 2`, as guarded in
`one_lt_straussExponent`). -/
noncomputable def straussExponent (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 + √((n : ℝ) ^ 2 + 10 * (n : ℝ) - 7)) / (2 * ((n : ℝ) - 1))

/-- Unfolding lemma for `straussExponent`. -/
lemma straussExponent_def (n : ℕ) :
    straussExponent n =
      ((n : ℝ) + 1 + √((n : ℝ) ^ 2 + 10 * (n : ℝ) - 7)) / (2 * ((n : ℝ) - 1)) :=
  rfl

private lemma two_zpow_neg_succ_eq (k : ℕ) :
    (2 : ℝ) ^ (-(k + 1 : ℤ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hcast : (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) := by omega
  rw [hcast, zpow_neg, zpow_natCast, pow_succ', mul_inv, one_div, inv_pow]

private lemma summable_two_zpow_neg_succ :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))) := by
  simp_rw [two_zpow_neg_succ_eq]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma tsum_two_zpow_neg_succ :
    ∑' k : ℕ, (2 : ℝ) ^ (-(k + 1 : ℤ)) = 1 := by
  simp_rw [two_zpow_neg_succ_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma summable_log_one_add_two_zpow_neg_succ :
    Summable (fun k : ℕ ↦ log (1 + (2 : ℝ) ^ (-(k + 1 : ℤ)))) :=
  Real.summable_log_one_add_of_summable summable_two_zpow_neg_succ

/-- The infinite product defining `slicingProd` converges to `slicingProd`. -/
lemma hasProd_slicingProd :
    HasProd (fun k : ℕ ↦ 1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) slicingProd := by
  rw [slicingProd_def]
  exact (Real.multipliable_one_add_of_summable summable_two_zpow_neg_succ).hasProd

/-- Exponential-sum representation `slicingProd = exp (∑' k, log (1 + 2^{-(k+1)}))`. -/
lemma slicingProd_eq_exp_tsum :
    slicingProd = exp (∑' k : ℕ, log (1 + (2 : ℝ) ^ (-(k + 1 : ℤ)))) := by
  rw [slicingProd_def]
  exact (Real.rexp_tsum_eq_tprod (fun k ↦ by positivity)
    summable_log_one_add_two_zpow_neg_succ).symm

/-- `slicingProd` is strictly greater than `1`. -/
lemma one_lt_slicingProd : 1 < slicingProd := by
  rw [slicingProd_eq_exp_tsum, Real.one_lt_exp_iff]
  have h0 : 0 < log (1 + (2 : ℝ) ^ (-((0 : ℕ) + 1 : ℤ))) := by
    apply Real.log_pos
    norm_num
  have hnonneg : ∀ k : ℕ, 0 ≤ log (1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) := fun k ↦
    Real.log_nonneg (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k + 1 : ℤ))])
  have hle := summable_log_one_add_two_zpow_neg_succ.le_tsum 0 (fun k _ ↦ hnonneg k)
  exact lt_of_lt_of_le h0 hle

/-- `slicingProd` is strictly positive. -/
lemma slicingProd_pos : 0 < slicingProd :=
  zero_lt_one.trans one_lt_slicingProd

/-- `slicingProd ≤ exp 1` (since `log (1 + 2^{-(k+1)}) ≤ 2^{-(k+1)}` and `∑ 2^{-(k+1)} = 1`). -/
lemma slicingProd_le_exp_one : slicingProd ≤ exp 1 := by
  rw [slicingProd_eq_exp_tsum]
  apply Real.exp_le_exp.mpr
  calc
    ∑' k : ℕ, log (1 + (2 : ℝ) ^ (-(k + 1 : ℤ)))
        ≤ ∑' k : ℕ, (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
          apply summable_log_one_add_two_zpow_neg_succ.tsum_le_tsum _ summable_two_zpow_neg_succ
          intro k
          have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
          linarith [Real.log_le_sub_one_of_pos hpos]
    _ = 1 := tsum_two_zpow_neg_succ

/-- Every finite partial product `∏ k ∈ Finset.range n, (1 + 2^{-(k+1)})` is bounded above by
`slicingProd`. -/
lemma prod_range_le_slicingProd (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) ≤ slicingProd := by
  rw [slicingProd_eq_exp_tsum]
  have hprod : ∏ k ∈ Finset.range n, (1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) =
      exp (∑ k ∈ Finset.range n, log (1 + (2 : ℝ) ^ (-(k + 1 : ℤ)))) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    rw [Real.exp_log (by positivity)]
  rw [hprod]
  apply Real.exp_le_exp.mpr
  exact summable_log_one_add_two_zpow_neg_succ.sum_le_tsum (Finset.range n) (fun k _ ↦
    Real.log_nonneg (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k + 1 : ℤ))]))

/-- For `R > 1`, `R < slicingRadius R`. -/
lemma lt_slicingRadius {R : ℝ} (hR : 1 < R) : R < slicingRadius R := by
  rw [slicingRadius_def]
  nlinarith [one_lt_slicingProd]

/-- For `R > 1`, `1 < slicingRadius R`. -/
lemma one_lt_slicingRadius {R : ℝ} (hR : 1 < R) : 1 < slicingRadius R :=
  hR.trans (lt_slicingRadius hR)

/-- For `R > 1`, `0 < slicingRadius R`. -/
lemma slicingRadius_pos {R : ℝ} (hR : 1 < R) : 0 < slicingRadius R :=
  zero_lt_one.trans (one_lt_slicingRadius hR)

/-- Under `0 < B`, `1 < p`, and `-1 < z + c * p`, the constant `slicingConstC B c z p` is
strictly positive. -/
lemma slicingConstC_pos {B c z p : ℝ} (hB : 0 < B) (hp : 1 < p) (hzcp : -1 < z + c * p) :
    0 < slicingConstC B c z p := by
  rw [slicingConstC_def]
  have hterm : 0 < c + (z + 1) / p := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    rw [show c + (z + 1) / p = (z + c * p + 1) / p by field_simp; ring]
    exact div_pos (by linarith) hp0
  exact mul_pos (inv_pos.mpr hB) (lt_of_lt_of_le hterm (le_max_right _ _))

/-- Under `0 < B`, `1 < p`, and `-1 < z + c * p`, the constant `slicingConstD B c z p` is
strictly positive. -/
lemma slicingConstD_pos {B c z p : ℝ} (hB : 0 < B) (hp : 1 < p) (hzcp : -1 < z + c * p) :
    0 < slicingConstD B c z p := by
  rw [slicingConstD_def]
  have hC : 0 < slicingConstC B c z p := slicingConstC_pos hB hp hzcp
  have hp0 : 0 < p := zero_lt_one.trans hp
  positivity

/-- For `n ≥ 2`, the Glassey exponent `p_G(n)` satisfies `1 < p_G(n)`. -/
lemma one_lt_glasseyExponent {n : ℕ} (hn : 2 ≤ n) : 1 < glasseyExponent n := by
  rw [glasseyExponent_def]
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  rw [one_lt_div (by linarith)]
  linarith

/-- For `n ≥ 2`, the Strauss exponent `p_S(n)` satisfies `1 < p_S(n)`. -/
lemma one_lt_straussExponent {n : ℕ} (hn : 2 ≤ n) : 1 < straussExponent n := by
  rw [straussExponent_def]
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hdisc : (n : ℝ) ^ 2 + 10 * (n : ℝ) - 7 ≥ ((n : ℝ) - 3) ^ 2 := by nlinarith
  have hsq : (n : ℝ) - 3 ≤ √((n : ℝ) ^ 2 + 10 * (n : ℝ) - 7) := by
    by_cases h3 : (n : ℝ) - 3 ≤ 0
    · exact h3.trans (Real.sqrt_nonneg _)
    · push Not at h3
      exact (Real.le_sqrt (by linarith) (by nlinarith)).mpr (by nlinarith)
  rw [one_lt_div (by linarith)]
  have hstrict : (n : ℝ) - 3 < √((n : ℝ) ^ 2 + 10 * (n : ℝ) - 7) := by
    by_cases h3 : (n : ℝ) - 3 < 0
    · exact lt_of_lt_of_le h3 (Real.sqrt_nonneg _)
    · push Not at h3
      exact (Real.lt_sqrt h3).mpr (by nlinarith)
  linarith

end

end Papers.arxiv_2504_19107
