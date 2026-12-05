module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Relaxation Bounds and Eigenvector Guesses

This module formalizes the asymptotic comparison characterizations, univariate spectrahedral
relaxation bound, previous sign-pattern guess vector and optimized bound, and new structured
dyadic guess vector and suboptimal-parameter bound for extreme roots of univariate Eulerian
polynomials. All declarations are proved from standard Lean axioms.

## Source correspondence

- Section 8, Notation 8.3: `isEquivalent_atTop_iff_tendsto_div_one` and
  `isLittleO_atTop_iff_tendsto_div_zero`.
- Sections 9 and 13: `univEulerianCoeff1`, `univEulerianCoeff2`, `univEulerianCoeff3`,
  `univL0`, `univL1`, `univL2`, `univL3`, `univariateRelaxationBound`,
  `isGreatest_univRayleigh_univariateRelaxationBound`, and
  `iSup_univRayleigh_eq_univariateRelaxationBound`.
- Section 9, Lemma 9.1: `prevGuessVector`, `prevD`, `prevN`, `prevOptA`, `prevOptB`,
  `prevOptC`, `deriv_prevN_mul_prevD_sub`, `prevOptY`, and `prevMultBound`.
- Sections 10, 12, and 13, Proposition 12.1: `structuredGuessVector`, `newD`, `newN`,
  `suboptY`, `suboptY_eq_neg_prevOptY`, and `newMultBound`.
-/

namespace Papers.arxiv_2507_18434

open Asymptotics Filter

public section

noncomputable section

/-! ### Asymptotic comparison characterizations -/

/-- Two eventually nonvanishing real sequences are asymptotically equivalent at infinity if and
only if their ratio tends to `1`. -/
theorem isEquivalent_atTop_iff_tendsto_div_one {f g : ℕ → ℝ}
    (hg : ∀ᶠ n in Filter.atTop, g n ≠ 0) :
    Asymptotics.IsEquivalent Filter.atTop f g ↔
      Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop (nhds 1) :=
  Asymptotics.isEquivalent_iff_tendsto_one hg

/-- A real sequence `f` is little-o of an eventually nonvanishing sequence `g` at infinity if and
only if `f n / g n` tends to `0`. -/
theorem isLittleO_atTop_iff_tendsto_div_zero {f g : ℕ → ℝ}
    (hg : ∀ᶠ n in Filter.atTop, g n ≠ 0) :
    f =o[Filter.atTop] g ↔
      Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop (nhds 0) :=
  Asymptotics.isLittleO_iff_tendsto' (hg.mono fun _ hn h0 ↦ absurd h0 hn)

/-! ### Univariate Eulerian degree-3 L-form values and relaxation bound -/

/-- Linear coefficient `A(n + 1, 1) = 2^(n + 1) - (n + 2)` of the `n`-th univariate Eulerian
polynomial. -/
def univEulerianCoeff1 (n : ℕ) : ℝ := (2 : ℝ) ^ (n + 1) - ((n : ℝ) + 2)

/-- Evaluation formula for `univEulerianCoeff1`. -/
@[simp]
theorem univEulerianCoeff1_apply (n : ℕ) :
    univEulerianCoeff1 n = (2 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) := by rfl

/-- Quadratic coefficient `A(n + 1, 2)` of the `n`-th univariate Eulerian polynomial. -/
def univEulerianCoeff2 (n : ℕ) : ℝ :=
  if n < 2 then 0
  else (3 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) +
    ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2

/-- Unapplied function equation for `univEulerianCoeff2`. -/
theorem univEulerianCoeff2_def :
    univEulerianCoeff2 = fun n : ℕ ↦
      if n < 2 then 0
      else (3 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by rfl

/-- Worpitzky closed-form identity for `univEulerianCoeff2` valid for every `n : ℕ`. -/
@[simp]
theorem univEulerianCoeff2_apply (n : ℕ) :
    univEulerianCoeff2 n =
      (3 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
  rw [univEulerianCoeff2]
  split_ifs with h
  · rcases n with _ | _ | n <;> [norm_num; norm_num; omega]
  · rfl

/-- Cubic coefficient `A(n + 1, 3)` of the `n`-th univariate Eulerian polynomial. -/
def univEulerianCoeff3 (n : ℕ) : ℝ :=
  if n < 3 then 0
  else (4 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) * (3 : ℝ) ^ (n + 1) +
    ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 * (2 : ℝ) ^ (n + 1) -
    ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) / 6

/-- Unapplied function equation for `univEulerianCoeff3`. -/
theorem univEulerianCoeff3_def :
    univEulerianCoeff3 = fun n : ℕ ↦
      if n < 3 then 0
      else (4 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) * (3 : ℝ) ^ (n + 1) +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 * (2 : ℝ) ^ (n + 1) -
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) / 6 := by rfl

/-- Worpitzky closed-form identity for `univEulerianCoeff3` valid for every `n : ℕ`. -/
@[simp]
theorem univEulerianCoeff3_apply (n : ℕ) :
    univEulerianCoeff3 n =
      (4 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) * (3 : ℝ) ^ (n + 1) +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 * (2 : ℝ) ^ (n + 1) -
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) / 6 := by
  rw [univEulerianCoeff3]
  split_ifs with h
  · rcases n with _ | _ | _ | n <;> [norm_num; norm_num; norm_num; omega]
  · rfl

/-- Degree-`0` univariate `L`-form value `L(1) = n`. -/
def univL0 (n : ℕ) : ℝ := (n : ℝ)

/-- Evaluation formula for `univL0`. -/
@[simp]
theorem univL0_apply (n : ℕ) : univL0 n = (n : ℝ) := by rfl

/-- Degree-`1` univariate `L`-form value `L(x) = A(n + 1, 1)`. -/
def univL1 (n : ℕ) : ℝ := univEulerianCoeff1 n

/-- Evaluation formula for `univL1`. -/
@[simp]
theorem univL1_apply (n : ℕ) : univL1 n = univEulerianCoeff1 n := by rfl

/-- Degree-`2` univariate `L`-form value `L(x^2) = -2 A(n + 1, 2) + A(n + 1, 1)^2`. -/
def univL2 (n : ℕ) : ℝ := -2 * univEulerianCoeff2 n + (univEulerianCoeff1 n) ^ 2

/-- Evaluation formula for `univL2`. -/
@[simp]
theorem univL2_apply (n : ℕ) :
    univL2 n = -2 * univEulerianCoeff2 n + (univEulerianCoeff1 n) ^ 2 := by rfl

/-- Degree-`3` univariate `L`-form value `L(x^3)`. -/
def univL3 (n : ℕ) : ℝ :=
  3 * univEulerianCoeff3 n - 3 * univEulerianCoeff1 n * univEulerianCoeff2 n +
    (univEulerianCoeff1 n) ^ 3

/-- Evaluation formula for `univL3`. -/
@[simp]
theorem univL3_apply (n : ℕ) :
    univL3 n =
      3 * univEulerianCoeff3 n - 3 * univEulerianCoeff1 n * univEulerianCoeff2 n +
        (univEulerianCoeff1 n) ^ 3 := by rfl

/-- Optimal root-magnitude lower bound `un(n)` extracted from the `2 × 2` univariate
spectrahedral relaxation of the `n`-th Eulerian polynomial. -/
def univariateRelaxationBound (n : ℕ) : ℝ :=
  let d0 := univL0 n * univL2 n - (univL1 n) ^ 2
  let d1 := univL1 n * univL3 n - (univL2 n) ^ 2
  let p := univL0 n * univL3 n - univL1 n * univL2 n
  (p + Real.sqrt (p ^ 2 - 4 * d0 * d1)) / (2 * d0)

/-- Unapplied function equation for `univariateRelaxationBound`. -/
theorem univariateRelaxationBound_def :
    univariateRelaxationBound = fun n : ℕ ↦
      let d0 := univL0 n * univL2 n - (univL1 n) ^ 2
      let d1 := univL1 n * univL3 n - (univL2 n) ^ 2
      let p := univL0 n * univL3 n - univL1 n * univL2 n
      (p + Real.sqrt (p ^ 2 - 4 * d0 * d1)) / (2 * d0) := by rfl

/-- Evaluation formula for `univariateRelaxationBound`. -/
@[simp]
theorem univariateRelaxationBound_apply (n : ℕ) :
    univariateRelaxationBound n =
      let d0 := univL0 n * univL2 n - (univL1 n) ^ 2
      let d1 := univL1 n * univL3 n - (univL2 n) ^ 2
      let p := univL0 n * univL3 n - univL1 n * univL2 n
      (p + Real.sqrt (p ^ 2 - 4 * d0 * d1)) / (2 * d0) := by
  rfl

private theorem four_mul_pred_four_pow_gt_six_mul_three_pow :
    ∀ {n : ℕ}, 3 ≤ n → (6 : ℝ) * (n : ℝ) * (3 : ℝ) ^ n < 4 * ((n : ℝ) - 1) * (4 : ℝ) ^ n
  | 0, hn | 1, hn | 2, hn => by omega
  | 3, _ => by norm_num
  | n + 4, _ => by
    have ih := four_mul_pred_four_pow_gt_six_mul_three_pow (n := n + 3) (by omega)
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (n + 3) := by positivity
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at ih ⊢
    have hstep1 :
        (4 : ℝ) * ((n : ℝ) + 3 + 1 - 1) * (4 : ℝ) ^ (n + 4) =
          4 * (((n : ℝ) + 3) / ((n : ℝ) + 2)) *
            (4 * ((n : ℝ) + 3 - 1) * (4 : ℝ) ^ (n + 3)) := by
      have hden : ((n : ℝ) + 2) ≠ 0 := by linarith
      rw [pow_succ]
      field_simp [hden]
      ring
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 3) / ((n : ℝ) + 2) := by
      rw [one_le_div (by linarith)]
      linarith
    have hpos_rhs : (0 : ℝ) < 4 * ((n : ℝ) + 3 - 1) * (4 : ℝ) ^ (n + 3) :=
      mul_pos (by linarith) (by positivity)
    have h1 :
        4 * (6 * ((n : ℝ) + 3) * (3 : ℝ) ^ (n + 3)) <
          4 * ((n : ℝ) + 3 + 1 - 1) * (4 : ℝ) ^ (n + 4) := by
      rw [hstep1]
      nlinarith
    have h2 :
        (6 : ℝ) * ((n : ℝ) + 3 + 1) * (3 : ℝ) ^ (n + 4) ≤
          4 * (6 * ((n : ℝ) + 3) * (3 : ℝ) ^ (n + 3)) := by
      rw [pow_succ]
      nlinarith
    linarith

/-- Positivity of the constant-matrix determinant `L_0 L_2 - L_1^2` of the `2 × 2` univariate
Eulerian relaxation for `2 ≤ n`. -/
theorem univDet0_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < univL0 n * univL2 n - (univL1 n) ^ 2 := by
  have hclosed :
      univL0 n * univL2 n - (univL1 n) ^ 2 =
        4 * ((n : ℝ) - 1) * (4 : ℝ) ^ n - 6 * (n : ℝ) * (3 : ℝ) ^ n +
          4 * ((n : ℝ) + 2) * (2 : ℝ) ^ n - 2 * ((n : ℝ) + 2) := by
    simp only [univL0_apply, univL1_apply, univL2_apply, univEulerianCoeff1_apply,
      univEulerianCoeff2_apply, pow_succ]
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [h4]
    ring
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [hclosed]; norm_num
  · rw [hclosed]
    have hmain := four_mul_pred_four_pow_gt_six_mul_three_pow hn3
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

/-- Positivity of the discriminant `p^2 - 4 d_0 d_1` in `univariateRelaxationBound n` for
`2 ≤ n`. -/
theorem univDisc_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (univL0 n * univL3 n - univL1 n * univL2 n) ^ 2 -
      4 * (univL0 n * univL2 n - (univL1 n) ^ 2) *
        (univL1 n * univL3 n - (univL2 n) ^ 2) := by
  set L0 := univL0 n
  set L1 := univL1 n
  set L2 := univL2 n
  set L3 := univL3 n
  set d0 := L0 * L2 - L1 ^ 2
  set d1 := L1 * L3 - L2 ^ 2
  set p := L0 * L3 - L1 * L2
  have hd0 : 0 < d0 := univDet0_pos hn
  have hL0 : 0 < L0 := by change 0 < univL0 n; rw [univL0_apply]; exact Nat.cast_pos.mpr (by omega)
  have hid : L0 ^ 2 * (p ^ 2 - 4 * d0 * d1) = (2 * d0 * L1 - L0 * p) ^ 2 + 4 * d0 ^ 3 := by
    dsimp [d0, d1, p]; ring
  have hpos : 0 < L0 ^ 2 * (p ^ 2 - 4 * d0 * d1) := by rw [hid]; positivity
  exact pos_of_mul_pos_right hpos (sq_nonneg L0)

/-- Strict positivity of the denominator quadratic form `L_0 y^2 + 2 L_1 y + L_2` for `2 ≤ n`
and all `y : ℝ`. -/
theorem univDenom_pos {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    0 < univL0 n * y ^ 2 + 2 * univL1 n * y + univL2 n := by
  have hd0 : 0 < univL0 n * univL2 n - (univL1 n) ^ 2 := univDet0_pos hn
  have hL0 : 0 < univL0 n := by rw [univL0_apply]; exact Nat.cast_pos.mpr (by omega)
  have hid :
      univL0 n * (univL0 n * y ^ 2 + 2 * univL1 n * y + univL2 n) =
        (univL0 n * y + univL1 n) ^ 2 + (univL0 n * univL2 n - (univL1 n) ^ 2) := by
    ring
  have hpos : 0 < univL0 n * (univL0 n * y ^ 2 + 2 * univL1 n * y + univL2 n) := by
    rw [hid]; nlinarith [sq_nonneg (univL0 n * y + univL1 n)]
  exact pos_of_mul_pos_right hpos hL0.le

private theorem quad_root_cancel {d0 d1 p s : ℝ} (hd0 : d0 ≠ 0)
    (hs : s ^ 2 = p ^ 2 - 4 * d0 * d1) :
    d0 * ((p + s) / (2 * d0)) ^ 2 - p * ((p + s) / (2 * d0)) + d1 = 0 := by
  have hd02 : (2 : ℝ) * d0 ≠ 0 := mul_ne_zero two_ne_zero hd0
  field_simp [hd02]
  linear_combination hs

/-- For `2 ≤ n`, `univariateRelaxationBound n` is the exact maximum over `y : ℝ` of the
univariate Rayleigh quotient `(L_1 y^2 + 2 L_2 y + L_3) / (L_0 y^2 + 2 L_1 y + L_2)`. -/
theorem isGreatest_univRayleigh_univariateRelaxationBound {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest
      (Set.range fun y : ℝ ↦
        (univL1 n * y ^ 2 + 2 * univL2 n * y + univL3 n) /
          (univL0 n * y ^ 2 + 2 * univL1 n * y + univL2 n))
      (univariateRelaxationBound n) := by
  set L0 := univL0 n
  set L1 := univL1 n
  set L2 := univL2 n
  set L3 := univL3 n
  set d0 := L0 * L2 - L1 ^ 2
  set d1 := L1 * L3 - L2 ^ 2
  set p := L0 * L3 - L1 * L2
  set lam := univariateRelaxationBound n
  have hd0 : 0 < d0 := univDet0_pos hn
  have hdisc : 0 < p ^ 2 - 4 * d0 * d1 := univDisc_pos hn
  have hL0 : 0 < L0 := by change 0 < univL0 n; rw [univL0_apply]; exact Nat.cast_pos.mpr (by omega)
  have hlam : lam = (p + Real.sqrt (p ^ 2 - 4 * d0 * d1)) / (2 * d0) := by
    change univariateRelaxationBound n = _; rw [univariateRelaxationBound_apply]
  have hsq : (Real.sqrt (p ^ 2 - 4 * d0 * d1)) ^ 2 = p ^ 2 - 4 * d0 * d1 := Real.sq_sqrt hdisc.le
  have hquad_lam : d0 * lam ^ 2 - p * lam + d1 = 0 := by
    rw [hlam]
    exact quad_root_cancel hd0.ne' hsq
  have hid_disc : L0 ^ 2 * (p ^ 2 - 4 * d0 * d1) = (2 * d0 * L1 - L0 * p) ^ 2 + 4 * d0 ^ 3 := by
    dsimp [d0, d1, p]; ring
  have ha_pos : 0 < lam * L0 - L1 := by
    have hlt_sq : (2 * d0 * L1 - L0 * p) ^ 2 < (L0 * Real.sqrt (p ^ 2 - 4 * d0 * d1)) ^ 2 := by
      rw [mul_pow, hsq, hid_disc]; linarith [pow_pos hd0 3]
    have hsqrt_nn : 0 ≤ L0 * Real.sqrt (p ^ 2 - 4 * d0 * d1) := by positivity
    have habs : |2 * d0 * L1 - L0 * p| < L0 * Real.sqrt (p ^ 2 - 4 * d0 * d1) := by
      have hsr := Real.sqrt_lt_sqrt (sq_nonneg (2 * d0 * L1 - L0 * p)) hlt_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hsqrt_nn] at hsr
    have hlin : 2 * d0 * L1 - L0 * p < L0 * Real.sqrt (p ^ 2 - 4 * d0 * d1) :=
      lt_of_le_of_lt (le_abs_self _) habs
    have hd0_pos2 : 0 < 2 * d0 := by positivity
    have hmul : 2 * d0 * (lam * L0 - L1) = L0 * Real.sqrt (p ^ 2 - 4 * d0 * d1) -
        (2 * d0 * L1 - L0 * p) := by
      rw [hlam]
      have hd0_ne : (2 : ℝ) * d0 ≠ 0 := hd0_pos2.ne'
      field_simp [hd0_ne]
      ring
    exact pos_of_mul_pos_right (by linarith) hd0_pos2.le
  set aq := lam * L0 - L1
  set bq := lam * L1 - L2
  set cq := lam * L2 - L3
  have hac_eq : aq * cq - bq ^ 2 = 0 := by
    have h1 : aq * cq - bq ^ 2 = d0 * lam ^ 2 - p * lam + d1 := by
      dsimp [aq, bq, cq, d0, d1, p]; ring
    rw [h1, hquad_lam]
  have hfact : ∀ y : ℝ,
      aq * (lam * (L0 * y ^ 2 + 2 * L1 * y + L2) - (L1 * y ^ 2 + 2 * L2 * y + L3)) =
        (aq * y + bq) ^ 2 := by
    intro y
    have h1 :
        aq * (lam * (L0 * y ^ 2 + 2 * L1 * y + L2) - (L1 * y ^ 2 + 2 * L2 * y + L3)) -
          (aq * y + bq) ^ 2 = aq * cq - bq ^ 2 := by
      dsimp [aq, bq, cq]; ring
    linarith
  refine ⟨⟨-bq / aq, ?_⟩, ?_⟩
  · have hden : 0 < L0 * (-bq / aq) ^ 2 + 2 * L1 * (-bq / aq) + L2 :=
      univDenom_pos hn (-bq / aq)
    have ha_ne : aq ≠ 0 := ha_pos.ne'
    have hzero : aq * (-bq / aq) + bq = 0 := by field_simp [ha_ne]; ring
    have hnum_eq :
        aq * (lam * (L0 * (-bq / aq) ^ 2 + 2 * L1 * (-bq / aq) + L2) -
          (L1 * (-bq / aq) ^ 2 + 2 * L2 * (-bq / aq) + L3)) = 0 := by
      rw [hfact, hzero, sq, mul_zero]
    have hdiff :
        lam * (L0 * (-bq / aq) ^ 2 + 2 * L1 * (-bq / aq) + L2) -
          (L1 * (-bq / aq) ^ 2 + 2 * L2 * (-bq / aq) + L3) = 0 :=
      (mul_eq_zero.mp hnum_eq).resolve_left ha_ne
    rw [div_eq_iff hden.ne']
    linarith
  · rintro _ ⟨y, rfl⟩
    have hden : 0 < L0 * y ^ 2 + 2 * L1 * y + L2 := univDenom_pos hn y
    rw [div_le_iff₀ hden]
    have hnn : 0 ≤ aq * (lam * (L0 * y ^ 2 + 2 * L1 * y + L2) -
        (L1 * y ^ 2 + 2 * L2 * y + L3)) := by
      rw [hfact]; exact sq_nonneg _
    have hnn2 := nonneg_of_mul_nonneg_right hnn ha_pos
    linarith

/-- Supremum formulation of `isGreatest_univRayleigh_univariateRelaxationBound` for `2 ≤ n`. -/
theorem iSup_univRayleigh_eq_univariateRelaxationBound {n : ℕ} (hn : 2 ≤ n) :
    (⨆ y : ℝ,
      (univL1 n * y ^ 2 + 2 * univL2 n * y + univL3 n) /
        (univL0 n * y ^ 2 + 2 * univL1 n * y + univL2 n)) =
      univariateRelaxationBound n := by
  rcases isGreatest_univRayleigh_univariateRelaxationBound hn with ⟨⟨y0, hy0⟩, hub⟩
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      (univL1 n * y ^ 2 + 2 * univL2 n * y + univL3 n) /
        (univL0 n * y ^ 2 + 2 * univL1 n * y + univL2 n)) := ⟨_, hub⟩
  exact le_antisymm (ciSup_le fun y ↦ hub ⟨y, rfl⟩) (hy0 ▸ le_ciSup hbdd y0)

/-! ### Previous sign-pattern eigenvector guess and optimized bound -/

/-- Previous sequence of linearizing vectors `(y, 1, -1, ..., -1)` indexed by `Option (Fin n)`,
where `none` corresponds to the homogeneous coordinate `0` and `some i` corresponds to `i + 1`. -/
def prevGuessVector (n : ℕ) (y : ℝ) (k : Option (Fin n)) : ℝ :=
  match k with
  | none => y
  | some i => if (i : ℕ) = 0 then 1 else -1

/-- Unapplied function equation for `prevGuessVector`. -/
theorem prevGuessVector_def :
    prevGuessVector = fun (n : ℕ) (y : ℝ) (k : Option (Fin n)) ↦
      match k with
      | none => y
      | some i => if (i : ℕ) = 0 then 1 else -1 := by
  rfl

/-- Coordinate `none` of `prevGuessVector`. -/
@[simp]
theorem prevGuessVector_none (n : ℕ) (y : ℝ) : prevGuessVector n y none = y := by rfl

/-- Coordinate `some i` of `prevGuessVector`. -/
@[simp]
theorem prevGuessVector_some (n : ℕ) (y : ℝ) (i : Fin n) :
    prevGuessVector n y (some i) = if (i : ℕ) = 0 then 1 else -1 := by
  rfl

/-- Denominator quadratic expression `D(n, y)` for the previous guess vector `(y, 1, -1)`. -/
def prevD (n : ℕ) (y : ℝ) : ℝ :=
  10 - (2 : ℝ) ^ (2 + n) + (2 : ℝ) ^ (2 + 2 * n) - 2 * (3 : ℝ) ^ (1 + n) + (n : ℝ) +
    4 * y - (2 : ℝ) ^ (1 + n) * y + (n : ℝ) * y +
    y * (4 - (2 : ℝ) ^ (1 + n) + (n : ℝ) + (n : ℝ) * y)

/-- Unapplied function equation for `prevD`. -/
theorem prevD_def :
    prevD = fun (n : ℕ) (y : ℝ) ↦
      10 - (2 : ℝ) ^ (2 + n) + (2 : ℝ) ^ (2 + 2 * n) - 2 * (3 : ℝ) ^ (1 + n) + (n : ℝ) +
        4 * y - (2 : ℝ) ^ (1 + n) * y + (n : ℝ) * y +
        y * (4 - (2 : ℝ) ^ (1 + n) + (n : ℝ) + (n : ℝ) * y) := by
  rfl

/-- Evaluation formula for `prevD`. -/
@[simp]
theorem prevD_apply (n : ℕ) (y : ℝ) :
    prevD n y =
      10 - (2 : ℝ) ^ (2 + n) + (2 : ℝ) ^ (2 + 2 * n) - 2 * (3 : ℝ) ^ (1 + n) + (n : ℝ) +
        4 * y - (2 : ℝ) ^ (1 + n) * y + (n : ℝ) * y +
        y * (4 - (2 : ℝ) ^ (1 + n) + (n : ℝ) + (n : ℝ) * y) := by
  rfl

/-- Numerator quadratic expression `N(n, y)` for the previous guess vector `(y, 1, -1)`. -/
def prevN (n : ℕ) (y : ℝ) : ℝ :=
  -10 + (2 : ℝ) ^ (3 + n) - (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 2 * n) -
    (1 / 3 : ℝ) * (2 : ℝ) ^ (4 + 2 * n) + (1 / 7 : ℝ) * (2 : ℝ) ^ (4 + 3 * n) +
    (1 / 7 : ℝ) * (2 : ℝ) ^ (5 + 3 * n) + 2 * (3 : ℝ) ^ n - 4 * (3 : ℝ) ^ (1 + n) +
    2 * (3 : ℝ) ^ (2 + n) - (1 / 5 : ℝ) * (2 : ℝ) ^ (1 + n) * (3 : ℝ) ^ (3 + n) -
    (4 : ℝ) ^ (1 + n) + (4 : ℝ) ^ (2 + n) - (6 : ℝ) ^ (2 + n) / 5 + (8 : ℝ) ^ (1 + n) / 7 -
    (n : ℝ) - 8 * y - (2 : ℝ) ^ (2 + n) * y + (2 : ℝ) ^ (3 + n) * y -
    (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 2 * n) * y - (1 / 3 : ℝ) * (2 : ℝ) ^ (4 + 2 * n) * y +
    4 * (3 : ℝ) ^ (1 + n) * y - 2 * (n : ℝ) * y - 2 * y ^ 2 + (2 : ℝ) ^ (1 + n) * y ^ 2 -
    (n : ℝ) * y ^ 2

/-- Evaluation formula for `prevN`. -/
@[simp]
theorem prevN_apply (n : ℕ) (y : ℝ) :
    prevN n y =
      -10 + (2 : ℝ) ^ (3 + n) - (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 2 * n) -
        (1 / 3 : ℝ) * (2 : ℝ) ^ (4 + 2 * n) + (1 / 7 : ℝ) * (2 : ℝ) ^ (4 + 3 * n) +
        (1 / 7 : ℝ) * (2 : ℝ) ^ (5 + 3 * n) + 2 * (3 : ℝ) ^ n - 4 * (3 : ℝ) ^ (1 + n) +
        2 * (3 : ℝ) ^ (2 + n) - (1 / 5 : ℝ) * (2 : ℝ) ^ (1 + n) * (3 : ℝ) ^ (3 + n) -
        (4 : ℝ) ^ (1 + n) + (4 : ℝ) ^ (2 + n) - (6 : ℝ) ^ (2 + n) / 5 + (8 : ℝ) ^ (1 + n) / 7 -
        (n : ℝ) - 8 * y - (2 : ℝ) ^ (2 + n) * y + (2 : ℝ) ^ (3 + n) * y -
        (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 2 * n) * y - (1 / 3 : ℝ) * (2 : ℝ) ^ (4 + 2 * n) * y +
        4 * (3 : ℝ) ^ (1 + n) * y - 2 * (n : ℝ) * y - 2 * y ^ 2 + (2 : ℝ) ^ (1 + n) * y ^ 2 -
        (n : ℝ) * y ^ 2 := by
  rfl

/-- Linear coefficient in `y` of `prevD n y`. -/
def prevD1 (n : ℕ) : ℝ := 8 - (2 : ℝ) ^ (2 + n) + 2 * (n : ℝ)

/-- Evaluation formula for `prevD1`. -/
@[simp]
theorem prevD1_apply (n : ℕ) : prevD1 n = 8 - (2 : ℝ) ^ (2 + n) + 2 * (n : ℝ) := by rfl

/-- Linear coefficient in `y` of `prevN n y`. -/
def prevN1 (n : ℕ) : ℝ :=
  -8 - (2 : ℝ) ^ (2 + n) + (2 : ℝ) ^ (3 + n) - (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 2 * n) -
    (1 / 3 : ℝ) * (2 : ℝ) ^ (4 + 2 * n) + 4 * (3 : ℝ) ^ (1 + n) - 2 * (n : ℝ)

/-- Evaluation formula for `prevN1`. -/
@[simp]
theorem prevN1_apply (n : ℕ) :
    prevN1 n =
      -8 - (2 : ℝ) ^ (2 + n) + (2 : ℝ) ^ (3 + n) - (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 2 * n) -
        (1 / 3 : ℝ) * (2 : ℝ) ^ (4 + 2 * n) + 4 * (3 : ℝ) ^ (1 + n) - 2 * (n : ℝ) := by rfl

/-- Quadratic coefficient in `y^2` of `prevN n y`. -/
def prevN2 (n : ℕ) : ℝ := -2 + (2 : ℝ) ^ (1 + n) - (n : ℝ)

/-- Evaluation formula for `prevN2`. -/
@[simp]
theorem prevN2_apply (n : ℕ) : prevN2 n = -2 + (2 : ℝ) ^ (1 + n) - (n : ℝ) := by rfl

/-- Decomposition of `prevD n y` as a quadratic polynomial in `y`. -/
theorem prevD_eq_quad (n : ℕ) (y : ℝ) :
    prevD n y = prevD n 0 + prevD1 n * y + (n : ℝ) * y ^ 2 := by
  simp only [prevD_apply, prevD1_apply]
  have h2 : (2 : ℝ) ^ (2 + n) = 2 * (2 : ℝ) ^ (1 + n) := by
    rw [show 2 + n = (1 + n) + 1 by omega, pow_succ]; ring
  rw [h2]; ring

/-- Decomposition of `prevN n y` as a quadratic polynomial in `y`. -/
theorem prevN_eq_quad (n : ℕ) (y : ℝ) :
    prevN n y = prevN n 0 + prevN1 n * y + prevN2 n * y ^ 2 := by
  simp only [prevN_apply, prevN1_apply, prevN2_apply]; ring

/-- Quadratic coefficient `a` of `N'(y) D(y) - N(y) D'(y) = a y^2 + b y + c`. -/
def prevOptA (n : ℕ) : ℝ := prevN2 n * prevD1 n - prevN1 n * (n : ℝ)

/-- Evaluation formula for `prevOptA`. -/
@[simp]
theorem prevOptA_apply (n : ℕ) : prevOptA n = prevN2 n * prevD1 n - prevN1 n * (n : ℝ) := by rfl

/-- Linear coefficient `b` of `N'(y) D(y) - N(y) D'(y) = a y^2 + b y + c`. -/
def prevOptB (n : ℕ) : ℝ := 2 * (prevN2 n * prevD n 0 - prevN n 0 * (n : ℝ))

/-- Evaluation formula for `prevOptB`. -/
@[simp]
theorem prevOptB_apply (n : ℕ) :
    prevOptB n = 2 * (prevN2 n * prevD n 0 - prevN n 0 * (n : ℝ)) := by rfl

/-- Constant coefficient `c` of `N'(y) D(y) - N(y) D'(y) = a y^2 + b y + c`. -/
def prevOptC (n : ℕ) : ℝ := prevN1 n * prevD n 0 - prevN n 0 * prevD1 n

/-- Evaluation formula for `prevOptC`. -/
@[simp]
theorem prevOptC_apply (n : ℕ) : prevOptC n = prevN1 n * prevD n 0 - prevN n 0 * prevD1 n := by rfl

private theorem deriv_quad (c0 c1 c2 y : ℝ) :
    deriv (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2) y = c1 + 2 * c2 * y := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ c0) 0 y := hasDerivAt_const y c0
  have h2 : HasDerivAt (fun t : ℝ ↦ c1 * t) (c1 * 1) y := (hasDerivAt_id y).const_mul c1
  have h3 : HasDerivAt (fun t : ℝ ↦ c2 * t ^ 2) (c2 * ((2 : ℕ) * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_mul c2
  rw [((h1.fun_add h2).fun_add h3).deriv]
  norm_num
  ring

/-- Derivative of `prevD n` with respect to `y`. -/
theorem deriv_prevD (n : ℕ) (y : ℝ) : deriv (prevD n) y = prevD1 n + 2 * (n : ℝ) * y := by
  have hfun : prevD n = fun t : ℝ ↦ prevD n 0 + prevD1 n * t + (n : ℝ) * t ^ 2 := by
    funext t; exact prevD_eq_quad n t
  rw [hfun, deriv_quad]

/-- Derivative of `prevN n` with respect to `y`. -/
theorem deriv_prevN (n : ℕ) (y : ℝ) : deriv (prevN n) y = prevN1 n + 2 * prevN2 n * y := by
  have hfun : prevN n = fun t : ℝ ↦ prevN n 0 + prevN1 n * t + prevN2 n * t ^ 2 := by
    funext t; exact prevN_eq_quad n t
  rw [hfun, deriv_quad]

/-- Quotient-numerator derivative identity `N'(y) D(y) - N(y) D'(y) = a y^2 + b y + c`. -/
theorem deriv_prevN_mul_prevD_sub (n : ℕ) (y : ℝ) :
    deriv (prevN n) y * prevD n y - prevN n y * deriv (prevD n) y =
      prevOptA n * y ^ 2 + prevOptB n * y + prevOptC n := by
  rw [deriv_prevD, deriv_prevN, prevD_eq_quad n y, prevN_eq_quad n y, prevOptA_apply,
    prevOptB_apply, prevOptC_apply]
  ring

/-- Optimal parameter `y = (-b - sqrt(b^2 - 4 a c)) / (2 a)` for the previous guess vector. -/
def prevOptY (n : ℕ) : ℝ :=
  (-prevOptB n - Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n)) /
    (2 * prevOptA n)

/-- Unapplied function equation for `prevOptY`. -/
theorem prevOptY_def :
    prevOptY = fun n : ℕ ↦
      (-prevOptB n - Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n)) /
        (2 * prevOptA n) := by rfl

/-- Evaluation formula for `prevOptY`. -/
@[simp]
theorem prevOptY_apply (n : ℕ) :
    prevOptY n =
      (-prevOptB n - Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n)) /
        (2 * prevOptA n) := by rfl

/-- Multivariate root-magnitude lower bound `N(n, y) / D(n, y)` obtained from the previous
sequence of guess vectors `(y, 1, -1)`. -/
def prevMultBound (n : ℕ) : ℝ := prevN n (prevOptY n) / prevD n (prevOptY n)

/-- Unapplied function equation for `prevMultBound`. -/
theorem prevMultBound_def :
    prevMultBound = fun n : ℕ ↦ prevN n (prevOptY n) / prevD n (prevOptY n) := by rfl

/-- Evaluation formula for `prevMultBound`. -/
@[simp]
theorem prevMultBound_apply (n : ℕ) :
    prevMultBound n = prevN n (prevOptY n) / prevD n (prevOptY n) := by rfl

/-! ### Structured dyadic eigenvector guess and even-degree bound -/

/-- Structured sequence of linearizing vectors
`(y, (-2^(m - i))_{i = 3}^m, (0, 1/2), (1)_{i = 1}^m) ∈ ℝ^(2 m + 1)` for even degree `n = 2 m`,
indexed by `Option (Fin (2 * m))`. -/
def structuredGuessVector (m : ℕ) (y : ℝ) (k : Option (Fin (2 * m))) : ℝ :=
  match k with
  | none => y
  | some j =>
    if (j : ℕ) + 2 < m then -((2 : ℝ) ^ ((m : ℤ) - (((j : ℕ) : ℤ) + 3)))
    else if (j : ℕ) + 2 = m then 0
    else if (j : ℕ) + 1 = m then (1 / 2 : ℝ)
    else 1

/-- Unapplied function equation for `structuredGuessVector`. -/
theorem structuredGuessVector_def :
    structuredGuessVector = fun (m : ℕ) (y : ℝ) (k : Option (Fin (2 * m))) ↦
      match k with
      | none => y
      | some j =>
        if (j : ℕ) + 2 < m then -((2 : ℝ) ^ ((m : ℤ) - (((j : ℕ) : ℤ) + 3)))
        else if (j : ℕ) + 2 = m then 0
        else if (j : ℕ) + 1 = m then (1 / 2 : ℝ)
        else 1 := by rfl

/-- Coordinate `none` of `structuredGuessVector`. -/
@[simp]
theorem structuredGuessVector_none (m : ℕ) (y : ℝ) : structuredGuessVector m y none = y := by rfl

/-- Coordinate `some j` of `structuredGuessVector`. -/
@[simp]
theorem structuredGuessVector_some (m : ℕ) (y : ℝ) (j : Fin (2 * m)) :
    structuredGuessVector m y (some j) =
      if (j : ℕ) + 2 < m then -((2 : ℝ) ^ ((m : ℤ) - (((j : ℕ) : ℤ) + 3)))
      else if (j : ℕ) + 2 = m then 0
      else if (j : ℕ) + 1 = m then (1 / 2 : ℝ)
      else 1 := by rfl

/-- Natural-exponent simplification for the dyadic head entries of `structuredGuessVector`. -/
theorem structuredGuessVector_some_lt {m : ℕ} (y : ℝ) {j : Fin (2 * m)}
    (hj : (j : ℕ) + 2 < m) :
    structuredGuessVector m y (some j) = -((2 : ℝ) ^ (m - 3 - (j : ℕ))) := by
  rw [structuredGuessVector_some, ite_eq_left_iff.mpr fun h' ↦ absurd hj h']
  have hexp : (m : ℤ) - (((j : ℕ) : ℤ) + 3) = ((m - 3 - (j : ℕ) : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- Denominator quadratic expression `D(m, y)` for the structured dyadic guess vector at even
degree `n = 2 m`. -/
def newD (m : ℕ) (y : ℝ) : ℝ :=
  -(1 / 12 : ℝ) + (2 : ℝ) ^ (3 * (m : ℤ)) + (2 : ℝ) ^ (2 + (m : ℤ)) +
    5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) - 7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) +
    3 * (2 : ℝ) ^ (1 + 3 * (m : ℤ)) - (2 : ℝ) ^ (3 + 3 * (m : ℤ)) +
    (1 / 3 : ℝ) * (2 : ℝ) ^ (2 + 4 * (m : ℤ)) + (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
    2 * (3 : ℝ) ^ (-1 + (m : ℤ)) - (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
    (3 : ℝ) ^ (m : ℤ) - (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (1 + (m : ℤ)) +
    (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) - 2 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) -
    11 * (4 : ℝ) ^ (-2 + (m : ℤ)) / 3 + (m : ℝ) - (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ) -
    5 * (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) * (m : ℝ) +
    (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (m : ℝ) + (4 : ℝ) ^ (-2 + (m : ℤ)) * (m : ℝ) +
    (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 +
    (-3 + (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + (m : ℤ)) +
      (2 : ℝ) ^ (2 + 2 * (m : ℤ)) - 2 * (m : ℝ) - (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ)) * y +
    2 * (m : ℝ) * y ^ 2

/-- Evaluation formula for `newD`. -/
@[simp]
theorem newD_apply (m : ℕ) (y : ℝ) :
    newD m y =
      -(1 / 12 : ℝ) + (2 : ℝ) ^ (3 * (m : ℤ)) + (2 : ℝ) ^ (2 + (m : ℤ)) +
        5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) - 7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) +
        3 * (2 : ℝ) ^ (1 + 3 * (m : ℤ)) - (2 : ℝ) ^ (3 + 3 * (m : ℤ)) +
        (1 / 3 : ℝ) * (2 : ℝ) ^ (2 + 4 * (m : ℤ)) + (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
        2 * (3 : ℝ) ^ (-1 + (m : ℤ)) - (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
        (3 : ℝ) ^ (m : ℤ) - (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) -
        (3 : ℝ) ^ (1 + (m : ℤ)) + (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) -
        2 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) - 11 * (4 : ℝ) ^ (-2 + (m : ℤ)) / 3 + (m : ℝ) -
        (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ) - 5 * (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) -
        (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) * (m : ℝ) + (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (m : ℝ) +
        (4 : ℝ) ^ (-2 + (m : ℤ)) * (m : ℝ) + (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 +
        (-3 + (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + (m : ℤ)) +
          (2 : ℝ) ^ (2 + 2 * (m : ℤ)) - 2 * (m : ℝ) - (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ)) * y +
        2 * (m : ℝ) * y ^ 2 := by rfl

/-- Numerator quadratic expression `N(m, y)` for the structured dyadic guess vector at even
degree `n = 2 m`. -/
def newN (m : ℕ) (y : ℝ) : ℝ :=
  (1 / 12 : ℝ) + (2 : ℝ) ^ (2 * (m : ℤ)) - (2 : ℝ) ^ (3 * (m : ℤ)) + 5 * (2 : ℝ) ^ (4 * (m : ℤ)) -
    (2 : ℝ) ^ (2 + (m : ℤ)) + (11 / 3 : ℝ) * (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) -
    5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) - 7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) +
    3 * (2 : ℝ) ^ (1 + 2 * (m : ℤ)) + 9 * (2 : ℝ) ^ (-3 + 3 * (m : ℤ)) -
    47 * (2 : ℝ) ^ (-2 + 3 * (m : ℤ)) + 3 * (2 : ℝ) ^ (-1 + 3 * (m : ℤ)) -
    (2 : ℝ) ^ (2 + 3 * (m : ℤ)) - (1 / 7 : ℝ) * (2 : ℝ) ^ (3 + 3 * (m : ℤ)) +
    (1 / 7 : ℝ) * (2 : ℝ) ^ (4 + 3 * (m : ℤ)) + (5 / 7 : ℝ) * (2 : ℝ) ^ (5 + 3 * (m : ℤ)) -
    (27 / 5 : ℝ) * (2 : ℝ) ^ (-3 + 4 * (m : ℤ)) + 5 * (2 : ℝ) ^ (-1 + 4 * (m : ℤ)) -
    (2 : ℝ) ^ (1 + 4 * (m : ℤ)) + (2 : ℝ) ^ (1 + 5 * (m : ℤ)) + 3 * (2 : ℝ) ^ (2 + 5 * (m : ℤ)) -
    (2 : ℝ) ^ (4 + 5 * (m : ℤ)) + (1 / 7 : ℝ) * (2 : ℝ) ^ (3 + 6 * (m : ℤ)) +
    (1 / 3 : ℝ) * (2 : ℝ) ^ (4 + 6 * (m : ℤ)) + (1 / 21 : ℝ) * (2 : ℝ) ^ (5 + 6 * (m : ℤ)) +
    2 * (3 : ℝ) ^ (-1 + (m : ℤ)) - 11 * (2 : ℝ) ^ (2 * (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) -
    (1 / 5 : ℝ) * (2 : ℝ) ^ (3 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
    (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
    13 * (2 : ℝ) ^ (2 + 2 * (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) -
    (2 : ℝ) ^ (5 + 3 * (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) - (3 : ℝ) ^ (m : ℤ) -
    (2 : ℝ) ^ (-1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) + (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) +
    7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) -
    (2 : ℝ) ^ (2 + 3 * (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) + (3 : ℝ) ^ (1 + (m : ℤ)) -
    (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) -
    (2 : ℝ) ^ (3 + 2 * (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) +
    (2 : ℝ) ^ (3 + 3 * (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) -
    (2 : ℝ) ^ (1 + 2 * (m : ℤ)) * (3 : ℝ) ^ (2 + (m : ℤ)) +
    (2 : ℝ) ^ (-2 + 2 * (m : ℤ)) * (3 : ℝ) ^ (3 + (m : ℤ)) + 4 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) -
    (2 : ℝ) ^ (m : ℤ) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) -
    (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) +
    (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) -
    (1 / 5 : ℝ) * (2 : ℝ) ^ (2 + 2 * (m : ℤ)) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) +
    (6 : ℝ) ^ (m : ℤ) - (6 : ℝ) ^ (1 + (m : ℤ)) - (13 / 5 : ℝ) * (6 : ℝ) ^ (1 + 2 * (m : ℤ)) -
    (m : ℝ) - (2 : ℝ) ^ (2 * (m : ℤ)) * (m : ℝ) + (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ) +
    5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) * (m : ℝ) + (2 : ℝ) ^ (-2 + 2 * (m : ℤ)) * (m : ℝ) -
    5 * (2 : ℝ) ^ (-2 + 4 * (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (-1 + 4 * (m : ℤ)) * (m : ℝ) +
    (2 : ℝ) ^ (1 + 4 * (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (1 + 5 * (m : ℤ)) * (m : ℝ) +
    (2 : ℝ) ^ (1 + 2 * (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ) +
    (2 : ℝ) ^ (-2 + 2 * (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) * (m : ℝ) -
    (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) * (m : ℝ) +
    (2 : ℝ) ^ (-1 + (m : ℤ)) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) * (m : ℝ) -
    (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 + (2 : ℝ) ^ (-3 + 4 * (m : ℤ)) * (m : ℝ) ^ 2 +
    y * (3 - 3 * (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (m : ℤ) + 5 * (2 : ℝ) ^ (3 * (m : ℤ)) +
      (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + 2 * (m : ℤ)) + (2 : ℝ) ^ (1 + 3 * (m : ℤ)) -
      (2 : ℝ) ^ (3 + 3 * (m : ℤ)) + (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
      (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) -
      (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) +
      (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) - 4 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) +
      2 * (m : ℝ) + (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ)) +
    y ^ 2 * (-2 + (2 : ℝ) ^ (1 + 2 * (m : ℤ)) - 2 * (m : ℝ))

/-- Evaluation formula for `newN`. -/
@[simp]
theorem newN_apply (m : ℕ) (y : ℝ) :
    newN m y =
      (1 / 12 : ℝ) + (2 : ℝ) ^ (2 * (m : ℤ)) - (2 : ℝ) ^ (3 * (m : ℤ)) +
        5 * (2 : ℝ) ^ (4 * (m : ℤ)) - (2 : ℝ) ^ (2 + (m : ℤ)) +
        (11 / 3 : ℝ) * (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) - 5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) -
        7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) + 3 * (2 : ℝ) ^ (1 + 2 * (m : ℤ)) +
        9 * (2 : ℝ) ^ (-3 + 3 * (m : ℤ)) - 47 * (2 : ℝ) ^ (-2 + 3 * (m : ℤ)) +
        3 * (2 : ℝ) ^ (-1 + 3 * (m : ℤ)) - (2 : ℝ) ^ (2 + 3 * (m : ℤ)) -
        (1 / 7 : ℝ) * (2 : ℝ) ^ (3 + 3 * (m : ℤ)) + (1 / 7 : ℝ) * (2 : ℝ) ^ (4 + 3 * (m : ℤ)) +
        (5 / 7 : ℝ) * (2 : ℝ) ^ (5 + 3 * (m : ℤ)) - (27 / 5 : ℝ) * (2 : ℝ) ^ (-3 + 4 * (m : ℤ)) +
        5 * (2 : ℝ) ^ (-1 + 4 * (m : ℤ)) - (2 : ℝ) ^ (1 + 4 * (m : ℤ)) +
        (2 : ℝ) ^ (1 + 5 * (m : ℤ)) + 3 * (2 : ℝ) ^ (2 + 5 * (m : ℤ)) -
        (2 : ℝ) ^ (4 + 5 * (m : ℤ)) + (1 / 7 : ℝ) * (2 : ℝ) ^ (3 + 6 * (m : ℤ)) +
        (1 / 3 : ℝ) * (2 : ℝ) ^ (4 + 6 * (m : ℤ)) + (1 / 21 : ℝ) * (2 : ℝ) ^ (5 + 6 * (m : ℤ)) +
        2 * (3 : ℝ) ^ (-1 + (m : ℤ)) - 11 * (2 : ℝ) ^ (2 * (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) -
        (1 / 5 : ℝ) * (2 : ℝ) ^ (3 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
        (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
        13 * (2 : ℝ) ^ (2 + 2 * (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) -
        (2 : ℝ) ^ (5 + 3 * (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) - (3 : ℝ) ^ (m : ℤ) -
        (2 : ℝ) ^ (-1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) +
        (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) +
        7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) -
        (2 : ℝ) ^ (2 + 3 * (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) + (3 : ℝ) ^ (1 + (m : ℤ)) -
        (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) -
        (2 : ℝ) ^ (3 + 2 * (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) +
        (2 : ℝ) ^ (3 + 3 * (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) -
        (2 : ℝ) ^ (1 + 2 * (m : ℤ)) * (3 : ℝ) ^ (2 + (m : ℤ)) +
        (2 : ℝ) ^ (-2 + 2 * (m : ℤ)) * (3 : ℝ) ^ (3 + (m : ℤ)) + 4 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) -
        (2 : ℝ) ^ (m : ℤ) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) -
        (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) +
        (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) -
        (1 / 5 : ℝ) * (2 : ℝ) ^ (2 + 2 * (m : ℤ)) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) +
        (6 : ℝ) ^ (m : ℤ) - (6 : ℝ) ^ (1 + (m : ℤ)) - (13 / 5 : ℝ) * (6 : ℝ) ^ (1 + 2 * (m : ℤ)) -
        (m : ℝ) - (2 : ℝ) ^ (2 * (m : ℤ)) * (m : ℝ) + (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ) +
        5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) * (m : ℝ) + (2 : ℝ) ^ (-2 + 2 * (m : ℤ)) * (m : ℝ) -
        5 * (2 : ℝ) ^ (-2 + 4 * (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (-1 + 4 * (m : ℤ)) * (m : ℝ) +
        (2 : ℝ) ^ (1 + 4 * (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (1 + 5 * (m : ℤ)) * (m : ℝ) +
        (2 : ℝ) ^ (1 + 2 * (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ) +
        (2 : ℝ) ^ (-2 + 2 * (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) * (m : ℝ) -
        (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) * (m : ℝ) +
        (2 : ℝ) ^ (-1 + (m : ℤ)) * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) * (m : ℝ) -
        (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 + (2 : ℝ) ^ (-3 + 4 * (m : ℤ)) * (m : ℝ) ^ 2 +
        y * (3 - 3 * (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (m : ℤ) + 5 * (2 : ℝ) ^ (3 * (m : ℤ)) +
          (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + 2 * (m : ℤ)) + (2 : ℝ) ^ (1 + 3 * (m : ℤ)) -
          (2 : ℝ) ^ (3 + 3 * (m : ℤ)) + (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
          (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) -
          (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) +
          (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) - 4 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) +
          2 * (m : ℝ) + (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ)) +
        y ^ 2 * (-2 + (2 : ℝ) ^ (1 + 2 * (m : ℤ)) - 2 * (m : ℝ)) := by rfl

/-- Linear coefficient in `y` of `newD m y`. -/
def newD1 (m : ℕ) : ℝ :=
  -3 + (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + (m : ℤ)) +
    (2 : ℝ) ^ (2 + 2 * (m : ℤ)) - 2 * (m : ℝ) - (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ)

/-- Evaluation formula for `newD1`. -/
@[simp]
theorem newD1_apply (m : ℕ) :
    newD1 m =
      -3 + (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + (m : ℤ)) +
        (2 : ℝ) ^ (2 + 2 * (m : ℤ)) - 2 * (m : ℝ) - (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ) := by rfl

/-- Linear coefficient in `y` of `newN m y`. -/
def newN1 (m : ℕ) : ℝ :=
  3 - 3 * (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (m : ℤ) + 5 * (2 : ℝ) ^ (3 * (m : ℤ)) +
    (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + 2 * (m : ℤ)) + (2 : ℝ) ^ (1 + 3 * (m : ℤ)) -
    (2 : ℝ) ^ (3 + 3 * (m : ℤ)) + (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
    (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) -
    (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) +
    (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) - 4 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) +
    2 * (m : ℝ) + (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ)

/-- Evaluation formula for `newN1`. -/
@[simp]
theorem newN1_apply (m : ℕ) :
    newN1 m =
      3 - 3 * (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (m : ℤ) + 5 * (2 : ℝ) ^ (3 * (m : ℤ)) +
        (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + 2 * (m : ℤ)) + (2 : ℝ) ^ (1 + 3 * (m : ℤ)) -
        (2 : ℝ) ^ (3 + 3 * (m : ℤ)) + (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
        (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) -
        (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) +
        (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) - 4 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) +
        2 * (m : ℝ) + (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ) -
        (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ) := by rfl

/-- Quadratic coefficient in `y^2` of `newN m y`. -/
def newN2 (m : ℕ) : ℝ := -2 + (2 : ℝ) ^ (1 + 2 * (m : ℤ)) - 2 * (m : ℝ)

/-- Evaluation formula for `newN2`. -/
@[simp]
theorem newN2_apply (m : ℕ) : newN2 m = -2 + (2 : ℝ) ^ (1 + 2 * (m : ℤ)) - 2 * (m : ℝ) := by rfl

/-- Decomposition of `newD m y` as a quadratic polynomial in `y`. -/
theorem newD_eq_quad (m : ℕ) (y : ℝ) :
    newD m y = newD m 0 + newD1 m * y + 2 * (m : ℝ) * y ^ 2 := by
  simp only [newD_apply, newD1_apply]; ring

/-- Decomposition of `newN m y` as a quadratic polynomial in `y`. -/
theorem newN_eq_quad (m : ℕ) (y : ℝ) :
    newN m y = newN m 0 + newN1 m * y + newN2 m * y ^ 2 := by
  simp only [newN_apply, newN1_apply, newN2_apply]; ring

/-- Suboptimal parameter `y(m) = (b + sqrt(b^2 - 4 a c)) / (2 a)` reused (with opposite sign)
from the previous optimization at `n = 2 m`. -/
def suboptY (m : ℕ) : ℝ :=
  (prevOptB (2 * m) +
      Real.sqrt ((prevOptB (2 * m)) ^ 2 - 4 * prevOptA (2 * m) * prevOptC (2 * m))) /
    (2 * prevOptA (2 * m))

/-- Unapplied function equation for `suboptY`. -/
theorem suboptY_def :
    suboptY = fun m : ℕ ↦
      (prevOptB (2 * m) +
          Real.sqrt ((prevOptB (2 * m)) ^ 2 - 4 * prevOptA (2 * m) * prevOptC (2 * m))) /
        (2 * prevOptA (2 * m)) := by
  rfl

/-- Evaluation formula for `suboptY`. -/
theorem suboptY_apply (m : ℕ) :
    suboptY m =
      (prevOptB (2 * m) +
          Real.sqrt ((prevOptB (2 * m)) ^ 2 - 4 * prevOptA (2 * m) * prevOptC (2 * m))) /
        (2 * prevOptA (2 * m)) := by
  rfl

/-- The parameter `suboptY m` equals `-prevOptY (2 * m)`. -/
@[simp]
theorem suboptY_eq_neg_prevOptY (m : ℕ) : suboptY m = -prevOptY (2 * m) := by
  rw [suboptY_apply, prevOptY_apply]
  ring

/-- Multivariate root-magnitude lower bound `N(m, y(m)) / D(m, y(m))` obtained from the
structured dyadic guess vector at even degree `n = 2 m`. -/
def newMultBound (m : ℕ) : ℝ := newN m (suboptY m) / newD m (suboptY m)

/-- Unapplied function equation for `newMultBound`. -/
theorem newMultBound_def :
    newMultBound = fun m : ℕ ↦ newN m (suboptY m) / newD m (suboptY m) := by
  rfl

/-- Evaluation formula for `newMultBound`. -/
@[simp]
theorem newMultBound_apply (m : ℕ) :
    newMultBound m = newN m (suboptY m) / newD m (suboptY m) := by
  rfl

end

end

end Papers.arxiv_2507_18434
