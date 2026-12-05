module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem M. Ponomarenko, "Generalization of
   Jamet's test for convergence of number series and its new modifications", arXiv:2502.15753
   (v1), https://arxiv.org/abs/2502.15753. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15753.Section2JametAndMod

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 2 Divergence Counterexamples via `dipPhi` (`arXiv:2502.15753`)

Constructs the explicit smooth weight function
`dipPhi x = x / 2 - Real.sin (2 * Real.pi * x) / (4 * Real.pi) + 2 - 1 / (x + 2)`,
proves `IsClassPhi dipPhi` and `dipPhi n / (dipPhi (n + 1) - dipPhi n) → +∞`, and exhibits
summable positive series refuting the literal divergence statements of `Theorem 6(2)`,
`Theorem 7(2)`, `Theorem 7*(2)`, `Theorem 8(2)`, `Theorem 8.1(2)`, `Theorem 8.2`, `Theorem 9(2)`,
`Theorem 9.1(2)`, `Theorem 9.2`, `Theorem 10(2)`, `Theorem 10.1(2)`, `Theorem 10.2`, and the
divergence parts of `Remark 2` when `HasPhiLowerDeriv` is omitted.

## Main declarations

* `Papers.arxiv_2502_15753.dipPhi`, `Papers.arxiv_2502_15753.isClassPhi_dipPhi`,
  `Papers.arxiv_2502_15753.tendsto_dipPhi_ratio_atTop`: weight function in `Φ` with vanishing
  relative step size.
* `Papers.arxiv_2502_15753.dipSeq`: comparison sequence `1 / (n + 2) ^ 2`.
* `Papers.arxiv_2502_15753.counterexample_theorem6_diverges`,
  `Papers.arxiv_2502_15753.counterexample_theorem7_diverges`,
  `Papers.arxiv_2502_15753.counterexample_theorem7Star_diverges`: counterexamples to
  unrepaired divergence tests in `Section2LogSchlomilch`.
* `Papers.arxiv_2502_15753.counterexample_theorem8_and_8_2_diverges`,
  `Papers.arxiv_2502_15753.counterexample_theorem8_1_diverges`,
  `Papers.arxiv_2502_15753.counterexample_theorem9_and_10_diverges`,
  `Papers.arxiv_2502_15753.counterexample_theorem9_1_and_10_1_diverges`: counterexamples to
  unrepaired weighted Jamet, modification, and `Remark 2` divergence statements.

## Source correspondence

* `aaaa.tex` (`arXiv:2502.15753v1`, Section 2, `Theorem 6(2)`–
  `Theorem 10.2` and `Remark 2`, lines 590–923).

## Formalization Notes

Supports `README.md#formalization-notes` (Section 2 missing lower derivative-to-increment
bound `HasPhiLowerDeriv`).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2502_15753

/-- Smooth weight function `dipPhi x = x / 2 - sin(2πx) / (4π) + 2 - 1 / (x + 2)` belonging to
class `Φ` while having `deriv dipPhi n = 1 / (n + 2)^2` at natural numbers `n`. -/
def dipPhi (x : ℝ) : ℝ :=
  x / 2 - Real.sin (2 * Real.pi * x) / (4 * Real.pi) + 2 - 1 / (x + 2)

/-- Definitional expansion of `dipPhi`. -/
theorem dipPhi_def (x : ℝ) :
    dipPhi x = x / 2 - Real.sin (2 * Real.pi * x) / (4 * Real.pi) + 2 - 1 / (x + 2) := by rfl

private lemma hasDerivAt_dipPhi {x : ℝ} (hx : x + 2 ≠ 0) :
    HasDerivAt dipPhi ((Real.sin (Real.pi * x)) ^ 2 + 1 / (x + 2) ^ 2) x := by
  have heq_fn : dipPhi = fun t ↦
      t / 2 - Real.sin (2 * Real.pi * t) / (4 * Real.pi) + 2 - 1 / (t + 2) := funext dipPhi_def
  rw [heq_fn]
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (4 * Real.pi))
      (Real.cos (2 * Real.pi * x) / 2) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
      (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin
    have hdiv := hsin.div_const (4 * Real.pi)
    convert hdiv using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have h3 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / (t + 2)) (-(1 / (x + 2) ^ 2)) x := by
    have hadd : HasDerivAt (fun t : ℝ ↦ t + 2) 1 x := (hasDerivAt_id x).add_const 2
    have hinv : HasDerivAt (fun t : ℝ ↦ (t + 2)⁻¹) (-(1 : ℝ) / (x + 2) ^ 2) x := hadd.inv hx
    convert hinv using 1
    · ext t; simp [one_div]
    · ring
  have hcomb := ((h1.sub h2).add_const 2).sub h3
  convert hcomb using 1
  have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * x)) ^ 2 := by
    have h1 := Real.cos_two_mul (Real.pi * x)
    have h2 := Real.cos_sq_add_sin_sq (Real.pi * x)
    have harg : 2 * (Real.pi * x) = 2 * Real.pi * x := by ring
    rw [harg] at h1
    linarith
  linarith

/-- Derivative of `dipPhi` at any `x ≥ 0`. -/
theorem deriv_dipPhi {x : ℝ} (hx : 0 ≤ x) :
    deriv dipPhi x = (Real.sin (Real.pi * x)) ^ 2 + 1 / (x + 2) ^ 2 :=
  (hasDerivAt_dipPhi (by linarith)).deriv

/-- Evaluation of `deriv dipPhi` at natural numbers: `deriv dipPhi n = 1 / (n + 2) ^ 2`. -/
theorem deriv_dipPhi_nat (n : ℕ) :
    deriv dipPhi (n : ℝ) = 1 / ((n : ℝ) + 2) ^ 2 := by
  rw [deriv_dipPhi (Nat.cast_nonneg n), mul_comm, Real.sin_nat_mul_pi, sq, zero_mul, zero_add]

/-- Evaluation of `dipPhi` at natural numbers: `dipPhi n = n / 2 + 2 - 1 / (n + 2)`. -/
theorem dipPhi_nat (n : ℕ) :
    dipPhi (n : ℝ) = (n : ℝ) / 2 + 2 - 1 / ((n : ℝ) + 2) := by
  rw [dipPhi_def]
  have hsin : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
    have harg : 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [harg, Real.sin_nat_mul_pi]
  rw [hsin, zero_div, sub_zero]

/-- `dipPhi` belongs to class `Φ` (witnessed on `[1, ∞)`). -/
theorem isClassPhi_dipPhi : IsClassPhi dipPhi := by
  refine IsClassPhi.of_deriv one_pos (fun x hx ↦ ?_)
    (fun x hx ↦ (hasDerivAt_dipPhi (by linarith)).differentiableAt) ?_ (fun x hx ↦ ?_) ?_
  · rw [dipPhi_def]
    have hsin : Real.sin (2 * Real.pi * x) / (4 * Real.pi) ≤ 1 / (4 * Real.pi) :=
      div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    have hsin_lt : Real.sin (2 * Real.pi * x) / (4 * Real.pi) < 1 / 4 :=
      hsin.trans_lt (div_lt_div_of_pos_left one_pos (by positivity) (by linarith))
    have hinv : 1 / (x + 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · have heq : Set.EqOn (deriv dipPhi)
        (fun t ↦ (Real.sin (Real.pi * t)) ^ 2 + 1 / (t + 2) ^ 2) (Set.Ici 1) :=
      fun t ht ↦ deriv_dipPhi (by linarith [Set.mem_Ici.mp ht])
    refine ContinuousOn.congr ?_ heq
    refine ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn.add
      (continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn
        fun t ht ↦ by have : 1 ≤ t := Set.mem_Ici.mp ht; positivity)
  · rw [deriv_dipPhi (by linarith)]
    have hsq : 0 ≤ (Real.sin (Real.pi * x)) ^ 2 := sq_nonneg _
    have hinv : 0 < 1 / (x + 2) ^ 2 := by positivity
    linarith
  · refine tendsto_atTop_mono' atTop (f₁ := fun x : ℝ ↦ x / 2 + 1) ?_
      ((tendsto_id.atTop_div_const zero_lt_two).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [dipPhi_def]
    have hsin : Real.sin (2 * Real.pi * x) / (4 * Real.pi) ≤ 1 / 4 := by
      have h1 : Real.sin (2 * Real.pi * x) / (4 * Real.pi) ≤ 1 / (4 * Real.pi) :=
        div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)
      have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
      exact h1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
    have hinv : 1 / (x + 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

/-- Asymptotic condition of Theorem 7* (`lim dipPhi n / (dipPhi (n+1) - dipPhi n) = +∞`) also
holds for `dipPhi`. -/
theorem tendsto_dipPhi_ratio_atTop :
    Tendsto (fun n : ℕ ↦ dipPhi n / (dipPhi (n + 1) - dipPhi n)) atTop atTop := by
  have hdiff : ∀ n : ℕ, 0 < dipPhi (n + 1) - dipPhi n ∧ dipPhi (n + 1) - dipPhi n ≤ 1 := by
    intro n
    have hn0 : dipPhi (n : ℝ) = (n : ℝ) / 2 + 2 - 1 / ((n : ℝ) + 2) := dipPhi_nat n
    have hn1 : dipPhi ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) / 2 + 2 - 1 / (((n + 1 : ℕ) : ℝ) + 2) :=
      dipPhi_nat (n + 1)
    push_cast at hn1
    rw [hn0, hn1]
    have hinv_diff : 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1 + 2) =
        1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
      field_simp [h2, h3]
      ring
    have hpos_diff : 0 < 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by positivity
    have hle_diff : 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    constructor <;> linarith
  have htop : Tendsto (fun n : ℕ ↦ dipPhi n) atTop atTop :=
    isClassPhi_dipPhi.exists_tail_deriv.choose_spec.2.2.2.2.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ htop
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos_phi : 0 ≤ dipPhi n := by
    have h := dipPhi_nat n
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hd := hdiff n
  exact (le_div_iff₀ hd.1).mpr (mul_le_of_le_one_right hpos_phi hd.2)

/-- Comparison sequence `dipSeq n = 1 / (n + 2) ^ 2` used in the Section 2 divergence
counterexamples. -/
def dipSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2) ^ 2

/-- Definitional expansion of `dipSeq`. -/
theorem dipSeq_def (n : ℕ) : dipSeq n = 1 / ((n : ℝ) + 2) ^ 2 := by rfl

private lemma isPosSeq_dipSeq : IsPosSeq dipSeq := isPosSeq_iff.mpr fun _ _ ↦ by
  dsimp [dipSeq]
  positivity

private lemma summable_dipSeq : Summable dipSeq := by
  have hs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ (2 : ℝ))) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hs2 := (_root_.summable_nat_add_iff 2).mpr hs
  refine hs2.congr fun n ↦ ?_
  dsimp [dipSeq]
  norm_cast

private lemma dipPhi_nat_lt_add_two (n : ℕ) : dipPhi (n : ℝ) ≤ (n : ℝ) + 2 := by
  rw [dipPhi_nat]
  have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma two_le_dipPhi_nat {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ≤ dipPhi (n : ℝ) := by
  rw [dipPhi_nat]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma dipPhi_aux_seq_props :
    IsPosSeq (fun n : ℕ ↦ (n : ℝ)) ∧
      IsStrictIncSeq (fun n : ℕ ↦ (n : ℝ)) ∧
      IsUnboundedSeq (fun n : ℕ ↦ (n : ℝ)) ∧
      IsPosSeq (fun _ : ℕ ↦ (1 : ℝ)) ∧
      IsNondecSeq (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine ⟨isPosSeq_iff.mpr fun n hn ↦ by exact_mod_cast (by omega : 0 < n),
    isStrictIncSeq_iff.mpr fun n _ ↦ by exact_mod_cast Nat.lt_succ_self n,
    isUnboundedSeq_iff.mpr fun A ↦ ?_, isPosSeq_iff.mpr fun _ _ ↦ one_pos,
    isNondecSeq_iff.mpr fun _ _ ↦ le_rfl⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max A 1)
  refine ⟨M, by exact_mod_cast ((le_max_right A 1).trans_lt hM).le, ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg M)]
  exact ((le_max_left A 1).trans_lt hM).le

/-- Counterexample to the literal divergence conclusion of `Theorem 6(2)` without
`HasPhiLowerDeriv`: `phiLogTestExpr dipSeq dipPhi 0 n = 0 ≤ 1 - 1/2` for all `n ≥ 1`, yet
`Summable dipSeq`. -/
theorem counterexample_theorem6_diverges :
    IsClassPhi dipPhi ∧ IsPosSeq dipSeq ∧
      (∀ n : ℕ, 1 ≤ n → phiLogTestExpr dipSeq dipPhi 0 n ≤ 1 - 1 / 2) ∧
      Summable dipSeq := by
  refine ⟨isClassPhi_dipPhi, isPosSeq_dipSeq, fun n hn ↦ ?_, summable_dipSeq⟩
  have heq : deriv dipPhi (n : ℝ) / (dipSeq n * iterLogProd 0 (dipPhi (n : ℝ))) = 1 := by
    rw [deriv_dipPhi_nat, iterLogProd_zero, mul_one]
    dsimp [dipSeq]
    exact div_self (by positivity)
  rw [phiLogTestExpr_apply, heq, Real.log_one, zero_div]
  norm_num

/-- Counterexample to the literal divergence conclusion of `Theorem 7(2)` without
`HasPhiLowerDeriv`: `phiSchlomilchTestExpr dipSeq dipPhi 0 n = 0 ≤ 1 - 1/2` for all `n ≥ 1`,
yet `Summable dipSeq`. -/
theorem counterexample_theorem7_diverges :
    IsClassPhi dipPhi ∧ IsPosSeq dipSeq ∧
      (∀ n : ℕ, 1 ≤ n → phiSchlomilchTestExpr dipSeq dipPhi 0 n ≤ 1 - 1 / 2) ∧
      Summable dipSeq := by
  refine ⟨isClassPhi_dipPhi, isPosSeq_dipSeq, fun n hn ↦ ?_, summable_dipSeq⟩
  have hlog : phiSchlomilchLogRatio dipSeq dipPhi 0 n = 0 := by
    rw [phiSchlomilchLogRatio_apply, iterLogProd_zero, iterLogProd_zero, div_one, mul_one,
      deriv_dipPhi_nat, deriv_dipPhi_nat]
    dsimp [dipSeq]
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have heq : (1 / ((n : ℝ) + 2) ^ 2 / (1 / (((n + 1 : ℕ) : ℝ) + 2) ^ 2)) *
        (1 / (((n + 1 : ℕ) : ℝ) + 2) ^ 2 / (1 / ((n : ℝ) + 2) ^ 2)) = 1 := by
      field_simp [h2, h3]
    rw [heq, Real.log_one]
  rw [phiSchlomilchTestExpr_apply, hlog, zero_div]
  norm_num

/-- Counterexample to the literal divergence conclusion of `Theorem 7*(2)` without
`HasPhiLowerDeriv`: `tendsto_dipPhi_ratio_atTop` holds and
`phiSchlomilchAltExpr dipSeq dipPhi 0 n = 0 ≤ 1 - 1/2` for all `n ≥ 1`, yet `Summable dipSeq`. -/
theorem counterexample_theorem7Star_diverges :
    IsClassPhi dipPhi ∧
      Tendsto (fun n : ℕ ↦ dipPhi n / (dipPhi (n + 1) - dipPhi n)) atTop atTop ∧
      IsPosSeq dipSeq ∧
      (∀ n : ℕ, 1 ≤ n → phiSchlomilchAltExpr dipSeq dipPhi 0 n ≤ 1 - 1 / 2) ∧
      Summable dipSeq := by
  refine ⟨isClassPhi_dipPhi, tendsto_dipPhi_ratio_atTop, isPosSeq_dipSeq, fun n hn ↦ ?_,
    summable_dipSeq⟩
  have hlog : phiSchlomilchLogRatio dipSeq dipPhi 0 n = 0 := by
    rw [phiSchlomilchLogRatio_apply, iterLogProd_zero, iterLogProd_zero, div_one, mul_one,
      deriv_dipPhi_nat, deriv_dipPhi_nat]
    dsimp [dipSeq]
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have heq : (1 / ((n : ℝ) + 2) ^ 2 / (1 / (((n + 1 : ℕ) : ℝ) + 2) ^ 2)) *
        (1 / (((n + 1 : ℕ) : ℝ) + 2) ^ 2 / (1 / ((n : ℝ) + 2) ^ 2)) = 1 := by
      field_simp [h2, h3]
    rw [heq, Real.log_one]
  rw [phiSchlomilchAltExpr_apply, hlog, zero_mul]
  norm_num

private lemma tendsto_log_dipPhi_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log (dipPhi (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hle : (1 : ℝ) ≤ dipPhi (n : ℝ) := by linarith [two_le_dipPhi_nat hn]
    exact div_nonneg (Real.log_nonneg hle) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdp_pos : 0 < dipPhi (n : ℝ) := by linarith [two_le_dipPhi_nat (by omega : 1 ≤ n)]
    have hdp_le : dipPhi (n : ℝ) ≤ 2 * (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [dipPhi_nat_lt_add_two n]
    have hlog_le : Real.log (dipPhi (n : ℝ)) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log hdp_pos hdp_le
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_2n : Real.log (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlogn : Real.log (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - 1) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          calc
            Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
            _ = Real.log (Real.sqrt (n : ℝ)) + Real.log (Real.sqrt (n : ℝ)) :=
                Real.log_mul hsq_pos.ne' hsq_pos.ne'
            _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by ring
        linarith [Real.log_le_sub_one_of_pos hsq_pos]
      rw [Real.log_mul (by norm_num) hn_pos.ne']
      linarith
    have hle_div : Real.log (dipPhi (n : ℝ)) / (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (hlog_le.trans hlog_2n) hn_pos.le
    refine hle_div.trans_eq ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc
      2 * Real.sqrt (n : ℝ) / (n : ℝ)
        = 2 * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
      _ = 2 / Real.sqrt (n : ℝ) := by field_simp [hsq_pos.ne']

/-- Counterexample to literal `Theorem 8(2)` (`Q = 1`) and `Theorem 8.2` (`Q = 0`) without
`HasPhiLowerDeriv`: all regularity, positivity, monotonicity, unboundedness, and limit
hypotheses hold, yet `Summable dipSeq`. -/
theorem counterexample_theorem8_and_8_2_diverges :
    let f : ℕ → ℝ := fun n ↦ (n : ℝ)
    let φ : ℕ → ℝ := fun n ↦ (n : ℝ)
    let g₁ : ℕ → ℝ := fun n ↦ Real.log (dipPhi n)
    let g₂ : ℕ → ℝ := fun _ ↦ 1
    IsClassPhi dipPhi ∧ IsPosSeq dipSeq ∧
      IsPosSeq f ∧ IsStrictIncSeq f ∧ IsUnboundedSeq f ∧
      IsPosSeq φ ∧ IsStrictIncSeq φ ∧ IsUnboundedSeq φ ∧
      IsPosSeq g₁ ∧ IsPosSeq g₂ ∧
      Tendsto (fun n : ℕ ↦ g₁ n / f n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ φ n * g₁ n / (f n * Real.iteratedLog 1 (dipPhi n))) atTop (𝓝 1) ∧
      (∀ n : ℕ, 1 ≤ n → phiJametExpr dipSeq f g₁ φ dipPhi 0 n ≤ 0) ∧
      Tendsto (fun n : ℕ ↦ g₂ n / f n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ φ n * g₂ n / (f n * Real.iteratedLog 1 (dipPhi n))) atTop (𝓝 0) ∧
      (∀ n : ℕ, 1 ≤ n → phiJametExpr dipSeq f g₂ φ dipPhi 0 n ≤ 0) ∧
      Summable dipSeq := by
  intro f φ g₁ g₂
  obtain ⟨hf_pos, hf_inc, hf_ub, hg2_pos, _⟩ := dipPhi_aux_seq_props
  have hg1_pos : IsPosSeq g₁ := isPosSeq_iff.mpr fun n hn ↦
    Real.log_pos (by linarith [two_le_dipPhi_nat hn])
  have hlim1 : Tendsto (fun n : ℕ ↦ φ n * g₁ n / (f n * Real.iteratedLog 1 (dipPhi n)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlog_ne : Real.log (dipPhi (n : ℝ)) ≠ 0 := (isPosSeq_iff.mp hg1_pos n hn).ne'
    dsimp [f, φ, g₁]
    field_simp [hn_ne, hlog_ne]
  have hrat2 : Tendsto (fun n : ℕ ↦ g₂ n / f n) atTop (𝓝 0) := by
    simpa only [g₂, f, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ ↦ φ n * g₂ n / (f n * Real.iteratedLog 1 (dipPhi n)))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ Real.iteratedLog 1 (dipPhi n)) atTop atTop :=
      (Real.tendsto_iteratedLog_atTop 1).comp
        (isClassPhi_dipPhi.exists_tail_deriv.choose_spec.2.2.2.2.comp tendsto_natCast_atTop_atTop)
    refine (tendsto_inv_atTop_zero.comp htop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp [f, φ, g₂]
    field_simp [hn_ne]
  have hJ1 : ∀ n : ℕ, 1 ≤ n → phiJametExpr dipSeq f g₁ φ dipPhi 0 n ≤ 0 := fun n _ ↦ by
    have h1 : dipSeq n / deriv dipPhi (n : ℝ) * iterLogProd 0 (dipPhi (n : ℝ)) = 1 := by
      rw [deriv_dipPhi_nat, iterLogProd_zero, mul_one]
      dsimp [dipSeq]
      exact div_self (by positivity)
    rw [phiJametExpr_apply, h1, Real.one_rpow, sub_self, zero_mul]
  have hJ2 : ∀ n : ℕ, 1 ≤ n → phiJametExpr dipSeq f g₂ φ dipPhi 0 n ≤ 0 := fun n _ ↦ by
    have h1 : dipSeq n / deriv dipPhi (n : ℝ) * iterLogProd 0 (dipPhi (n : ℝ)) = 1 := by
      rw [deriv_dipPhi_nat, iterLogProd_zero, mul_one]
      dsimp [dipSeq]
      exact div_self (by positivity)
    rw [phiJametExpr_apply, h1, Real.one_rpow, sub_self, zero_mul]
  exact ⟨isClassPhi_dipPhi, isPosSeq_dipSeq, hf_pos, hf_inc, hf_ub, hf_pos, hf_inc, hf_ub,
    hg1_pos, hg2_pos, tendsto_log_dipPhi_div_nat, hlim1, hJ1, hrat2, hlim2, hJ2, summable_dipSeq⟩

/-- Counterexample to literal `Theorem 8.1(2)` (`Q = +∞`) without `HasPhiLowerDeriv`: with
`a n = 2 / (n + 2)^2`, `phiJametExpr < 0` strictly for all `n ≥ 1`, yet `Summable a`. -/
theorem counterexample_theorem8_1_diverges :
    let a : ℕ → ℝ := fun n ↦ 2 * dipSeq n
    let f : ℕ → ℝ := fun n ↦ (n : ℝ)
    let φ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2
    let g : ℕ → ℝ := fun n ↦ Real.log (dipPhi n)
    IsClassPhi dipPhi ∧ IsPosSeq a ∧
      IsPosSeq f ∧ IsStrictIncSeq f ∧ IsUnboundedSeq f ∧
      IsPosSeq φ ∧ IsStrictIncSeq φ ∧ IsUnboundedSeq φ ∧
      IsPosSeq g ∧
      Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog 1 (dipPhi n))) atTop atTop ∧
      (∀ n : ℕ, 1 ≤ n → phiJametExpr a f g φ dipPhi 0 n < 0) ∧
      Summable a := by
  intro a f φ g
  obtain ⟨hf_pos, hf_inc, hf_ub, _, _⟩ := dipPhi_aux_seq_props
  have ha_pos : IsPosSeq a := isPosSeq_iff.mpr fun n hn ↦
    mul_pos two_pos (isPosSeq_iff.mp isPosSeq_dipSeq n hn)
  have hφ_pos : IsPosSeq φ := isPosSeq_iff.mpr fun n hn ↦
    pow_pos (isPosSeq_iff.mp hf_pos n hn) 2
  have hφ_inc : IsStrictIncSeq φ := isStrictIncSeq_iff.mpr fun n hn ↦ by
    have hlt := isStrictIncSeq_iff.mp hf_inc n hn
    have hnn := (isPosSeq_iff.mp hf_pos n hn).le
    dsimp [φ]
    nlinarith
  have hφ_ub : IsUnboundedSeq φ := isUnboundedSeq_iff.mpr fun A ↦ by
    obtain ⟨M, hM1, hMA⟩ := isUnboundedSeq_iff.mp hf_ub A
    refine ⟨M, hM1, ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg M)] at hMA
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    nlinarith
  have hg_pos : IsPosSeq g := isPosSeq_iff.mpr fun n hn ↦
    Real.log_pos (by linarith [two_le_dipPhi_nat hn])
  have hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog 1 (dipPhi n)))
      atTop atTop := by
    refine tendsto_natCast_atTop_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlog_ne : Real.log (dipPhi (n : ℝ)) ≠ 0 := (isPosSeq_iff.mp hg_pos n hn).ne'
    dsimp [f, φ, g]
    field_simp [hn_ne, hlog_ne]
  have hJ : ∀ n : ℕ, 1 ≤ n → phiJametExpr a f g φ dipPhi 0 n < 0 := fun n hn ↦ by
    have h2 : a n / deriv dipPhi (n : ℝ) * iterLogProd 0 (dipPhi (n : ℝ)) = 2 := by
      rw [deriv_dipPhi_nat, iterLogProd_zero, mul_one]
      dsimp [a, dipSeq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) ^ 2 := by positivity
      field_simp [hpos.ne']
    rw [phiJametExpr_apply, h2]
    have hexp_pos : 0 < 1 / φ n := div_pos one_pos (isPosSeq_iff.mp hφ_pos n hn)
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (1 / φ n) := Real.one_lt_rpow one_lt_two hexp_pos
    have hfg : 0 < f n / g n :=
      div_pos (isPosSeq_iff.mp hf_pos n hn) (isPosSeq_iff.mp hg_pos n hn)
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hpow) hfg
  exact ⟨isClassPhi_dipPhi, ha_pos, hf_pos, hf_inc, hf_ub, hφ_pos, hφ_inc, hφ_ub, hg_pos,
    tendsto_log_dipPhi_div_nat, hlim, hJ, summable_dipSeq.mul_left 2⟩

private lemma dipPhi_diff_lim :
    Tendsto (fun n : ℕ ↦ dipPhi (n + 1) - dipPhi n) atTop (𝓝 (1 / 2)) := by
  have heq : (fun n : ℕ ↦ dipPhi (n + 1) - dipPhi n) = fun n : ℕ ↦
      1 / 2 + 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    ext n
    have h0 := dipPhi_nat n
    have h1 := dipPhi_nat (n + 1)
    push_cast at h1
    rw [h0, h1]
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp [h2, h3]
    ring
  rw [heq]
  have hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * ((n : ℝ) + 3)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n _
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  simpa only [add_zero, one_div, Function.comp_def] using
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hden)

private lemma dipPhi_div_nat_lim :
    Tendsto (fun n : ℕ ↦ dipPhi n / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hinv_lim : Tendsto (fun n : ℕ ↦ (2 - 1 / ((n : ℝ) + 2)) / (n : ℝ)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ 2 - 1 / ((n : ℝ) + 2)) atTop (𝓝 2) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub h1
    simpa only [zero_div] using hnum.div_atTop tendsto_natCast_atTop_atTop
  have hadd := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv_lim
  simp only [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [dipPhi_nat]
  field_simp [hn_ne]
  ring

private lemma dipPhi_step_equiv :
    Tendsto (fun n : ℕ ↦ dipPhi n / ((n : ℝ) * (dipPhi (n + 1) - dipPhi n))) atTop (𝓝 1) := by
  have hquot : Tendsto (fun n : ℕ ↦ (dipPhi n / (n : ℝ)) / (dipPhi (n + 1) - dipPhi n))
      atTop (𝓝 1) := by
    have hdiv := dipPhi_div_nat_lim.div dipPhi_diff_lim (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hdiv
    exact hdiv
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [div_div]

private lemma dipPhi_div_diff_nhds {u : ℕ → ℝ} {S : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦
      u n * (iterLogProd 1 (dipPhi n) / (dipPhi (n + 1) - dipPhi n))) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ ↦ u n /
      (Real.iteratedLog 1 (dipPhi (n + 1 : ℕ)) - Real.iteratedLog 1 (dipPhi n)))
      atTop (𝓝 S) := by
  let r : ℕ → ℝ := fun n ↦
    (Real.iteratedLog 1 (dipPhi (n + 1)) - Real.iteratedLog 1 (dipPhi n)) *
      (iterLogProd 1 (dipPhi n) / (dipPhi (n + 1) - dipPhi n))
  have hr : Tendsto r atTop (𝓝 1) :=
    tendsto_iteratedLog_sub_mul_iterLogProd_div isClassPhi_dipPhi 0 tendsto_dipPhi_ratio_atTop
  have hdiv : Tendsto (fun n ↦
      (u n * (iterLogProd 1 (dipPhi n) / (dipPhi (n + 1) - dipPhi n))) / r n) atTop (𝓝 S) := by
    have h := hlim.div hr one_ne_zero
    rw [div_one] at h
    exact h.congr fun _ ↦ rfl
  refine hdiv.congr' ?_
  have htop : Tendsto (fun n : ℕ ↦ dipPhi n) atTop atTop :=
    isClassPhi_dipPhi.exists_tail_deriv.choose_spec.2.2.2.2.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, htop.eventually_gt_atTop 0] with n hn hdp
  have hdiff_ne : dipPhi (n + 1) - dipPhi n ≠ 0 := by
    have hn0 := dipPhi_nat n
    have hn1 := dipPhi_nat (n + 1)
    push_cast at hn1
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    have hpos : 0 < dipPhi (n + 1) - dipPhi n := by
      rw [hn0, hn1]
      have hinv : 1 / ((n : ℝ) + 1 + 2) < 1 / ((n : ℝ) + 2) :=
        div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
      linarith
    exact hpos.ne'
  have hprod_ne : iterLogProd 1 (dipPhi n) ≠ 0 := by
    rw [iterLogProd_one]
    exact hdp.ne'
  simp only [r, Nat.cast_add, Nat.cast_one]
  field_simp [hprod_ne, hdiff_ne]

/-- Counterexample to literal `Theorem 9(2)`, `Theorem 9.2`, `Theorem 10(2)`, `Theorem 10.2`,
and `Remark 2` divergence statements (`S = ω = 1` and `S = ω = 0`) without `HasPhiLowerDeriv`. -/
theorem counterexample_theorem9_and_10_diverges :
    let f₁ : ℕ → ℝ := fun n ↦ (n : ℝ)
    let f₂ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2
    let g : ℕ → ℝ := fun _ ↦ 1
    let ζ : ℕ → ℝ := fun _ ↦ 1
    IsClassPhi dipPhi ∧ IsPosSeq dipSeq ∧
      IsPosSeq f₁ ∧ IsStrictIncSeq f₁ ∧ IsUnboundedSeq f₁ ∧
      IsPosSeq f₂ ∧ IsStrictIncSeq f₂ ∧ IsUnboundedSeq f₂ ∧
      IsPosSeq g ∧ IsPosSeq ζ ∧ IsNondecSeq ζ ∧
      Tendsto (fun n : ℕ ↦ dipPhi n / (dipPhi (n + 1) - dipPhi n)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ g n / f₁ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / f₁ n * (iterLogProd 1 (dipPhi n) /
        (dipPhi (n + 1) - dipPhi n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / (f₁ n * (Real.iteratedLog 1 (dipPhi (n + 1 : ℕ)) -
        Real.iteratedLog 1 (dipPhi n)))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ g n / f₂ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / f₂ n * (iterLogProd 1 (dipPhi n) /
        (dipPhi (n + 1) - dipPhi n))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / (f₂ n * (Real.iteratedLog 1 (dipPhi (n + 1 : ℕ)) -
        Real.iteratedLog 1 (dipPhi n)))) atTop (𝓝 0) ∧
      (∀ n : ℕ, 1 ≤ n → phiModTestExpr dipSeq f₁ g ζ dipPhi 0 n = 0 ∧
        phiModOneTestExpr dipSeq f₁ g dipPhi 0 n = 0 ∧
        phiModTestExpr dipSeq f₂ g ζ dipPhi 0 n = 0 ∧
        phiModOneTestExpr dipSeq f₂ g dipPhi 0 n = 0) ∧
      Summable dipSeq := by
  intro f₁ f₂ g ζ
  obtain ⟨hf1_pos, hf1_inc, hf1_ub, hg_pos, hζ_nondec⟩ := dipPhi_aux_seq_props
  have hf2_pos : IsPosSeq f₂ := isPosSeq_iff.mpr fun n hn ↦
    pow_pos (isPosSeq_iff.mp hf1_pos n hn) 2
  have hf2_inc : IsStrictIncSeq f₂ := isStrictIncSeq_iff.mpr fun n hn ↦ by
    have hlt := isStrictIncSeq_iff.mp hf1_inc n hn
    have hnn := (isPosSeq_iff.mp hf1_pos n hn).le
    dsimp [f₂]
    nlinarith
  have hf2_ub : IsUnboundedSeq f₂ := isUnboundedSeq_iff.mpr fun A ↦ by
    obtain ⟨M, hM1, hMA⟩ := isUnboundedSeq_iff.mp hf1_ub A
    refine ⟨M, hM1, ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg M)] at hMA
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    nlinarith
  have hrat1 : Tendsto (fun n : ℕ ↦ g n / f₁ n) atTop (𝓝 0) := by
    simpa only [g, f₁, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrat2 : Tendsto (fun n : ℕ ↦ g n / f₂ n) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa only [g, f₂, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq
  have hlim1_rem : Tendsto (fun n : ℕ ↦ ζ n * g n / f₁ n *
      (iterLogProd 1 (dipPhi n) / (dipPhi (n + 1) - dipPhi n))) atTop (𝓝 1) := by
    refine dipPhi_step_equiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp [ζ, g, f₁]
    rw [iterLogProd_one, div_eq_mul_inv, mul_inv]
    ring
  have hlim1_diff : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f₁ n * (Real.iteratedLog 1 (dipPhi (n + 1 : ℕ)) - Real.iteratedLog 1 (dipPhi n))))
      atTop (𝓝 1) := by
    have h := dipPhi_div_diff_nhds (u := fun n ↦ ζ n * g n / f₁ n) hlim1_rem
    refine h.congr fun n ↦ ?_
    rw [div_div]
  have hlim2_rem : Tendsto (fun n : ℕ ↦ ζ n * g n / f₂ n *
      (iterLogProd 1 (dipPhi n) / (dipPhi (n + 1) - dipPhi n))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) *
        (dipPhi n / ((n : ℝ) * (dipPhi (n + 1) - dipPhi n)))) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using hr.mul dipPhi_step_equiv
    refine hzero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [ζ, g, f₂, iterLogProd_one, one_mul]
    field_simp [hn_ne]
  have hlim2_diff : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f₂ n * (Real.iteratedLog 1 (dipPhi (n + 1 : ℕ)) - Real.iteratedLog 1 (dipPhi n))))
      atTop (𝓝 0) := by
    have h := dipPhi_div_diff_nhds (u := fun n ↦ ζ n * g n / f₂ n) hlim2_rem
    refine h.congr fun n ↦ ?_
    rw [div_div]
  have hP : ∀ n : ℕ, 1 ≤ n → phiModTestExpr dipSeq f₁ g ζ dipPhi 0 n = 0 ∧
      phiModOneTestExpr dipSeq f₁ g dipPhi 0 n = 0 ∧
      phiModTestExpr dipSeq f₂ g ζ dipPhi 0 n = 0 ∧
      phiModOneTestExpr dipSeq f₂ g dipPhi 0 n = 0 := fun n _ ↦ by
    have hprod1 : (dipSeq (n + 1) / dipSeq n) * (deriv dipPhi (n : ℝ) / deriv dipPhi (n + 1 : ℕ)) *
        (iterLogProd 0 (dipPhi (n + 1 : ℕ)) / iterLogProd 0 (dipPhi (n : ℝ))) = 1 := by
      rw [iterLogProd_zero, iterLogProd_zero, div_one, mul_one, deriv_dipPhi_nat, deriv_dipPhi_nat]
      dsimp [dipSeq]
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h2, h3]
    simp only [phiModTestExpr_apply, phiModOneTestExpr_apply, hprod1, Real.one_rpow,
      sub_self, zero_mul, and_self]
  exact ⟨isClassPhi_dipPhi, isPosSeq_dipSeq, hf1_pos, hf1_inc, hf1_ub, hf2_pos, hf2_inc, hf2_ub,
    hg_pos, hg_pos, hζ_nondec, tendsto_dipPhi_ratio_atTop, hrat1, hlim1_rem, hlim1_diff,
    hrat2, hlim2_rem, hlim2_diff, hP, summable_dipSeq⟩

/-- Counterexample to literal `Theorem 9.1(2)` and `Theorem 10.1(2)` (`S = ω = +∞`) without
`HasPhiLowerDeriv`: with `a n = (2 - 1 / (n + 1)) / (n + 2)^2`, the modification test quantities
are strictly negative for all `n ≥ 1`, yet `Summable a`. -/
theorem counterexample_theorem9_1_and_10_1_diverges :
    let a : ℕ → ℝ := fun n ↦ (2 - 1 / ((n : ℝ) + 1)) * dipSeq n
    let f : ℕ → ℝ := fun n ↦ (n : ℝ)
    let g : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
    let ζ : ℕ → ℝ := fun _ ↦ 1
    IsClassPhi dipPhi ∧ IsPosSeq a ∧
      IsPosSeq f ∧ IsStrictIncSeq f ∧ IsUnboundedSeq f ∧
      IsPosSeq g ∧ IsPosSeq ζ ∧ IsNondecSeq ζ ∧
      Tendsto (fun n : ℕ ↦ dipPhi n / (dipPhi (n + 1) - dipPhi n)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / f n * (iterLogProd 1 (dipPhi n) /
        (dipPhi (n + 1) - dipPhi n))) atTop atTop ∧
      (∀ n : ℕ, 1 ≤ n → phiModTestExpr a f g ζ dipPhi 0 n < 0 ∧
        phiModOneTestExpr a f g dipPhi 0 n < 0) ∧
      Summable a := by
  intro a f g ζ
  obtain ⟨hf_pos, hf_inc, hf_ub, hζ_pos, hζ_nondec⟩ := dipPhi_aux_seq_props
  have ha_pos : IsPosSeq a := isPosSeq_iff.mpr fun n hn ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact mul_pos (by linarith) (isPosSeq_iff.mp isPosSeq_dipSeq n hn)
  have hg_pos : IsPosSeq g := isPosSeq_iff.mpr fun n hn ↦
    Real.sqrt_pos.mpr (isPosSeq_iff.mp hf_pos n hn)
  have ha_sum : Summable a := by
    refine (summable_dipSeq.mul_left 2).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_nonneg (by linarith) (div_nonneg zero_le_one (sq_nonneg _))
    · have hpos : 0 ≤ dipSeq n := div_nonneg zero_le_one (sq_nonneg _)
      have hle : 2 - 1 / ((n : ℝ) + 1) ≤ 2 := by
        linarith [show 0 ≤ 1 / ((n : ℝ) + 1) by positivity]
      exact mul_le_mul_of_nonneg_right hle hpos
  have hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine (tendsto_inv_atTop_zero.comp hs).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    dsimp [g, f]
    calc
      (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          field_simp [hsq_pos.ne']
      _ = Real.sqrt (n : ℝ) / (n : ℝ) := by rw [hsq]
  have hlim : Tendsto (fun n : ℕ ↦ ζ n * g n / f n * (iterLogProd 1 (dipPhi n) /
      (dipPhi (n + 1) - dipPhi n))) atTop atTop := by
    have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) *
        (dipPhi n / ((n : ℝ) * (dipPhi (n + 1) - dipPhi n)))) atTop atTop :=
      Filter.Tendsto.atTop_mul_pos one_pos hs dipPhi_step_equiv
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp [ζ, g, f]
    rw [iterLogProd_one, div_eq_mul_inv, mul_inv]
    ring
  have hP : ∀ n : ℕ, 1 ≤ n → phiModTestExpr a f g ζ dipPhi 0 n < 0 ∧
      phiModOneTestExpr a f g dipPhi 0 n < 0 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2n1 : (2 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) > 2 - 1 / ((n : ℝ) + 1) := by
      push_cast
      have hlt : 1 / ((n : ℝ) + 1 + 1) < 1 / ((n : ℝ) + 1) :=
        div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
      linarith
    have hc0 : 0 < 2 - 1 / ((n : ℝ) + 1) := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
      linarith
    have hprod_gt : 1 < (a (n + 1) / a n) * (deriv dipPhi (n : ℝ) / deriv dipPhi (n + 1 : ℕ)) *
        (iterLogProd 0 (dipPhi (n + 1 : ℕ)) / iterLogProd 0 (dipPhi (n : ℝ))) := by
      rw [iterLogProd_zero, iterLogProd_zero, div_one, mul_one, deriv_dipPhi_nat, deriv_dipPhi_nat]
      dsimp [a, dipSeq]
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      have heq : ((2 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) * (1 / (((n + 1 : ℕ) : ℝ) + 2) ^ 2) /
          ((2 - 1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 2) ^ 2))) *
          (1 / ((n : ℝ) + 2) ^ 2 / (1 / (((n + 1 : ℕ) : ℝ) + 2) ^ 2)) =
          (2 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + 1)) := by
        field_simp [h2, h3, hc0.ne']
      rw [heq, one_lt_div hc0]
      exact h2n1
    have hfg : 0 < f n / g n := div_pos hn_pos (Real.sqrt_pos.mpr hn_pos)
    have hneg : 1 - (a (n + 1) / a n) * (deriv dipPhi (n : ℝ) / deriv dipPhi (n + 1 : ℕ)) *
        (iterLogProd 0 (dipPhi (n + 1 : ℕ)) / iterLogProd 0 (dipPhi (n : ℝ))) < 0 := by linarith
    refine ⟨?_, ?_⟩
    · simp only [phiModTestExpr_apply, ζ, div_one, Real.rpow_one]
      exact mul_neg_of_neg_of_pos hneg hfg
    · simp only [phiModOneTestExpr_apply]
      exact mul_neg_of_neg_of_pos hneg hfg
  exact ⟨isClassPhi_dipPhi, ha_pos, hf_pos, hf_inc, hf_ub, hg_pos, hζ_pos, hζ_nondec,
    tendsto_dipPhi_ratio_atTop, hrat, hlim, hP, ha_sum⟩

end Papers.arxiv_2502_15753
