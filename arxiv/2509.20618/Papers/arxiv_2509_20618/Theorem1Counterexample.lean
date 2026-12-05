module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.OffsetLowerBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 `p = 0` Boundary Counterexample

Formal counterexample proving that Theorem 1 (`\label{thm: offset-lower-bound-2}`,
`natarajan.tex:220-226`) fails at `p = 0`: on `X = Unit` with `F = {fun _ ↦ -1, fun _ ↦ 1}`,
`nonseqRealGappedDim` satisfies `TildeOmegaScale · 0`, yet
`sup_{x, μ} expectedNonseqOffsetRademacher F 2 μ x` decays exponentially (`≤ 4 * (19 / 20)^n`)
for `n ≥ 256` and therefore is not `TildeOmegaNat · 0`.

## Main declarations

- `Papers.arxiv_2509_20618.thm1_p_eq_zero_counterexample`

## Source correspondence

- `natarajan.tex` (`arXiv:2509.20618v1`):
  `\label{thm: offset-lower-bound-2}` (`L220-226`, proof Appendix A.5 `L640-642, 675`).

## Formalization Notes

Documents `README.md#formalization-notes` item 1: `\label{thm: offset-lower-bound-2}`
(`natarajan.tex:220-226`) is
stated for `p ≥ 0`, which fails at `p = 0` because the non-sequential proof (`L640-642, 675`)
drops block `d` to absorb fixed `μ`, yielding `(d - 1) / 50 - 4 < 0` when `d = 1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

private lemma two_lt_exp_one_reg : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-! ### 1. Theorem 1 `p = 0` Boundary Counterexample -/

section ErrataCounterexample

private lemma avg_exp_rad_eq_cosh_pow (n : ℕ) :
    (∑ ε : Fin n → Bool, Real.exp (∑ t : Fin n, rademacherPM (ε t))) / (2 : ℝ) ^ n =
      ((Real.exp 1 + Real.exp (-1)) / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv fun _ ↦ Bool
    have hsplit : (∑ ε : Fin (n + 1) → Bool, Real.exp (∑ t : Fin (n + 1), rademacherPM (ε t))) =
        (Real.exp 1 + Real.exp (-1)) *
          ∑ ε' : Fin n → Bool, Real.exp (∑ t : Fin n, rademacherPM (ε' t)) := by
      rw [← Fintype.sum_equiv e (fun p ↦ Real.exp (∑ t : Fin (n + 1), rademacherPM (e p t)))
        (fun ε ↦ Real.exp (∑ t : Fin (n + 1), rademacherPM (ε t))) fun _ ↦ rfl,
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ b : Bool,
          (∑ ε' : Fin n → Bool, Real.exp (∑ t : Fin (n + 1), rademacherPM (e (b, ε') t))) =
          Real.exp (rademacherPM b) *
            ∑ ε' : Fin n → Bool, Real.exp (∑ t : Fin n, rademacherPM (ε' t)) := fun b ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε' _ ↦ ?_
        rw [Fin.sum_univ_succ]
        have h0 : e (b, ε') 0 = b := rfl
        have hs : ∀ j : Fin n, e (b, ε') j.succ = ε' j := fun _ ↦ rfl
        simp only [h0, hs, Real.exp_add]
      rw [hterm true, hterm false, rademacherPM_true, rademacherPM_false]
      ring
    rw [hsplit, pow_succ', ← div_mul_div_comm, ih, pow_succ']

private lemma cosh_one_div_sqrt_exp_lt :
    ((Real.exp 1 + Real.exp (-1)) / 2) / Real.exp (1 / 2) < 19 / 20 := by
  have hexp_lo : (271 / 100 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hexp_hi : Real.exp 1 < 272 / 100 := by
    have := Real.exp_one_lt_d9; linarith
  have hinv_hi : Real.exp (-1) < 37 / 100 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith
  have hnum : (Real.exp 1 + Real.exp (-1)) / 2 < 1545 / 1000 := by linarith
  have hsqrt : Real.exp (1 / 2) = Real.sqrt (Real.exp 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
  have hden_lo : 1646 / 1000 < Real.exp (1 / 2) := by
    rw [hsqrt, Real.lt_sqrt (by norm_num)]
    linarith [hexp_lo, show ((1646 : ℝ) / 1000) ^ 2 < 271 / 100 by norm_num]
  rw [div_lt_iff₀ (Real.exp_pos (1 / 2))]
  linarith

private lemma rad_sum_sq_avg_eq {n : ℕ} :
    (∑ ε : Fin n → Bool, (∑ t : Fin n, rademacherPM (ε t)) ^ 2) / (2 : ℝ) ^ n = n := by
  have hsq : ∑ ε : Fin n → Bool, (∑ t : Fin n, rademacherPM (ε t)) ^ 2 = (n : ℝ) * (2 : ℝ) ^ n := by
    have hexp : ∑ ε : Fin n → Bool, (∑ t : Fin n, rademacherPM (ε t)) ^ 2 =
        ∑ ε : Fin n → Bool, ∑ x : Fin n, ∑ y : Fin n, rademacherPM (ε x) * rademacherPM (ε y) := by
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
    have hdiag : ∀ s t : Fin n,
        (∑ ε : Fin n → Bool, rademacherPM (ε s) * rademacherPM (ε t)) =
        if s = t then (2 : ℝ) ^ n else 0 := fun s t ↦ by
      by_cases hst : s = t
      · subst hst
        simp only [↓reduceIte, rademacherPM_mul_self, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, mul_one]
      · simp only [hst, ↓reduceIte]
        let flipS : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun ε i ↦ if i = s then !(ε i) else ε i
            invFun := fun ε i ↦ if i = s then !(ε i) else ε i
            left_inv := fun ε ↦ funext fun i ↦ by by_cases hi : i = s <;> simp [hi]
            right_inv := fun ε ↦ funext fun i ↦ by by_cases hi : i = s <;> simp [hi] }
        have hneg : (∑ ε : Fin n → Bool, rademacherPM (ε s) * rademacherPM (ε t)) =
            -(∑ ε : Fin n → Bool, rademacherPM (ε s) * rademacherPM (ε t)) := by
          have h1 : (∑ ε : Fin n → Bool, rademacherPM (ε s) * rademacherPM (ε t)) =
              ∑ ε : Fin n → Bool, rademacherPM (flipS ε s) * rademacherPM (flipS ε t) :=
            (Fintype.sum_equiv flipS (fun ε ↦ rademacherPM (flipS ε s) * rademacherPM (flipS ε t))
              (fun ε ↦ rademacherPM (ε s) * rademacherPM (ε t)) (fun _ ↦ rfl)).symm
          have h2 : (∑ ε : Fin n → Bool, rademacherPM (flipS ε s) * rademacherPM (flipS ε t)) =
              ∑ ε : Fin n → Bool, -(rademacherPM (ε s) * rademacherPM (ε t)) :=
            Finset.sum_congr rfl fun ε _ ↦ by
              have hts : t ≠ s := Ne.symm hst
              cases hεs : ε s <;> simp [flipS, hts, hεs]
          exact h1.trans (h2.trans (Finset.sum_neg_distrib (s := Finset.univ)
            (f := fun ε : Fin n → Bool ↦ rademacherPM (ε s) * rademacherPM (ε t))))
        linarith
    have hinner : ∑ x : Fin n, ∑ y : Fin n,
        ∑ ε : Fin n → Bool, rademacherPM (ε x) * rademacherPM (ε y) =
        ∑ x : Fin n, ∑ y : Fin n, (if x = y then (2 : ℝ) ^ n else 0) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hdiag x y
    have hcomm : ∑ ε : Fin n → Bool, ∑ x : Fin n, ∑ y : Fin n,
        rademacherPM (ε x) * rademacherPM (ε y) = ∑ x : Fin n, ∑ y : Fin n,
          ∑ ε : Fin n → Bool, rademacherPM (ε x) * rademacherPM (ε y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    rw [hexp, hcomm, hinner]
    simp
  rw [hsq, mul_div_cancel_right₀ _ (by positivity)]

private lemma avg_abs_rad_sum_le_sqrt (n : ℕ) :
    (∑ ε : Fin n → Bool, |∑ t : Fin n, rademacherPM (ε t)|) / (2 : ℝ) ^ n ≤ Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))]
  refine Real.sqrt_le_sqrt ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := fun ε ↦ |∑ t : Fin n, rademacherPM (ε t)|)
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    simp [Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  simp_rw [sq_abs] at hcs
  have h2pow : (2 : ℝ) ^ n * (∑ ε : Fin n → Bool, (∑ t : Fin n, rademacherPM (ε t)) ^ 2) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (n : ℝ)) := by
    have := rad_sum_sq_avg_eq (n := n)
    rw [div_eq_iff (by positivity)] at this
    rw [this]; ring
  rw [hcard] at hcs
  have hpow2 : ((2 : ℝ) ^ n) ^ 2 ≠ 0 := by positivity
  rw [div_pow, div_le_iff₀ (by positivity)]
  nlinarith [hcs, h2pow]

/-- **Non-Sequential Offset Rademacher `p = 0` Boundary Counterexample**: for `X = Unit` and
`F = {fun _ ↦ -1, fun _ ↦ 1}` (`F ⊆ [-1, 1]^X`), `nonseqRealGappedDim` satisfies
`TildeOmegaScale · 0` (witnessed with `C = 2`, `α₀ = 2`, `c = 1`, `r = 1`), yet
`sup_{x, μ} expectedNonseqOffsetRademacher F 2 μ x` is NOT `TildeOmegaNat · (0 / (0 + 2))`
because for `n ≥ 256` it decays exponentially (`≤ 4 * (19 / 20)^n`). -/
theorem thm1_p_eq_zero_counterexample :
    ∃ (X : Type) (F : Set (X → ℝ)),
      (∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) ∧
      TildeOmegaScale (fun α n ↦
        ((nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * (n : ℝ) * 2))).toNat : ℝ)) 0 ∧
      ¬ TildeOmegaNat (fun n ↦ sSup { v : ℝ | ∃ (x : Fin n → X) (μ : Fin n → ℝ),
        (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedNonseqOffsetRademacher F 2 μ x })
        ((0 : ℝ) / ((0 : ℝ) + 2)) := by
  let fNeg : Unit → ℝ := fun _ ↦ -1
  let fPos : Unit → ℝ := fun _ ↦ 1
  let F : Set (Unit → ℝ) := {fNeg, fPos}
  have hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro f (rfl | rfl) _ <;> norm_num
  have hdim_ge1 : ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) 2,
      1 ≤ (nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * (n : ℝ) * 2))).toNat := by
    intro n hn α hα
    let β : ℝ := α / (20 * (n : ℝ) * 2)
    have hβ_pos : 0 ≤ β := div_nonneg hα.1.le (by positivity)
    have hshat1 : HasNonseqRealGappedDimGe (fun a b ↦ |a - b|) F α β 1 := by
      refine hasNonseqRealGappedDimGe_iff.mpr ⟨fun _ ↦ (), nonseqRealGappedShatters_iff.mpr
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ (-1, 1),
          fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
          fun _ ↦ by norm_num; exact hα.2, fun ε ↦ ?_⟩⟩
      cases hε : ε 0
      · refine ⟨fNeg, Set.mem_insert _ _, fun t ↦ ?_⟩
        obtain rfl : t = 0 := Subsingleton.elim _ _
        simp [fNeg, hε, hβ_pos]
      · refine ⟨fPos, Set.mem_insert_of_mem _ (Set.mem_singleton _), fun t ↦ ?_⟩
        obtain rfl : t = 0 := Subsingleton.elim _ _
        simp [fPos, hε, hβ_pos]
    have hle1 : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ 1 := by
      refine nonseqRealGappedDim_le_nat_iff.mpr ?_
      rw [hasNonseqRealGappedDimGe_iff]
      rintro ⟨x, hx⟩
      have hinj := (nonseqRealGappedShatters_iff.mp hx).1
      exact (show (0 : Fin 2) ≠ 1 by decide) (hinj (Subsingleton.elim (x 0) (x 1)))
    have heq1 : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β = 1 :=
      le_antisymm hle1 ((natCast_le_nonseqRealGappedDim_iff le_rfl).mpr hshat1)
    rw [heq1]; norm_num
  have hscale : TildeOmegaScale (fun α n ↦
      ((nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * (n : ℝ) * 2))).toNat : ℝ)) 0 := by
    refine tildeOmegaScale_iff.mpr ⟨2, ⟨zero_lt_two, le_rfl⟩, 1, zero_lt_one, 1, zero_lt_one,
      fun n hn α hα ↦ ?_⟩
    have hexp2 := two_lt_exp_one_reg
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog1 : 1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
      have h1 : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) / α := by
        rw [le_div_iff₀ hα.1]
        have hα2 : α ≤ 2 * (n : ℝ) := by linarith [hα.2]
        nlinarith [Real.exp_pos 1]
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) h1]
    rw [neg_zero, Real.rpow_zero, Real.rpow_one, mul_one, one_div]
    exact (inv_le_one_of_one_le₀ hlog1).trans (by exact_mod_cast hdim_ge1 n hn α hα)
  have hexp_decay : ∀ n : ℕ, 256 ≤ n → ∀ (μ : Fin n → ℝ) (x : Fin n → Unit),
      (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) →
      expectedNonseqOffsetRademacher F 2 μ x ≤ 4 * (19 / 20 : ℝ) ^ n := by
    intro n hn μ x hμ
    have hmain : ∀ (μ' : Fin n → ℝ), (∀ t, μ' t ∈ Set.Icc (-1 : ℝ) 1) → 0 ≤ ∑ t : Fin n, μ' t →
        expectedNonseqOffsetRademacher F 2 μ' x ≤ 4 * (19 / 20 : ℝ) ^ n := by
      intro μ' hμ' hM0
      let A : (Fin n → Bool) → ℝ := fun ε ↦
        ∑ t : Fin n, (2 * rademacherPM (ε t) * (1 - μ' t) - (1 - μ' t) ^ 2)
      let B : (Fin n → Bool) → ℝ := fun ε ↦
        ∑ t : Fin n, (2 * rademacherPM (ε t) * (-1 - μ' t) - (-1 - μ' t) ^ 2)
      have hsup_eq : ∀ ε : Fin n → Bool,
          nonseqOffsetRademacher F 2 μ' x ε = max (A ε) (B ε) := fun ε ↦ by
        rw [nonseqOffsetRademacher_def]
        have hS : { r : ℝ | ∃ f ∈ F, r =
            ∑ t : Fin n, (2 * rademacherPM (ε t) * (f (x t) - μ' t) - (f (x t) - μ' t) ^ 2) } =
            {A ε, B ε} := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨f, rfl | rfl, rfl⟩
            · right; rfl
            · left; rfl
          · rintro (rfl | rfl)
            · exact ⟨fPos, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
            · exact ⟨fNeg, Set.mem_insert _ _, rfl⟩
        rw [hS, csSup_pair, max_comm]
      have hmax_le : ∀ ε : Fin n → Bool,
          max (A ε) (B ε) = A ε + max 0 (B ε - A ε) := fun ε ↦ by
        rcases le_total (A ε) (B ε) with h | h
        · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
      have hdiff_eq : ∀ ε : Fin n → Bool,
          B ε - A ε = 4 * ((-∑ t : Fin n, rademacherPM (ε t)) - ∑ t : Fin n, μ' t) := fun ε ↦ by
        dsimp [A, B]
        rw [← Finset.sum_sub_distrib]
        have hrhs : 4 * ((-∑ t : Fin n, rademacherPM (ε t)) - ∑ t : Fin n, μ' t) =
            ∑ t : Fin n, (-4 * rademacherPM (ε t) - 4 * μ' t) := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        rw [hrhs]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      have havg_A : (∑ ε : Fin n → Bool, A ε) / (2 : ℝ) ^ n = -∑ t : Fin n, (1 - μ' t) ^ 2 := by
        have hsumA : ∑ ε : Fin n → Bool, A ε =
            (2 : ℝ) ^ n * (-∑ t : Fin n, (1 - μ' t) ^ 2) := by
          have hsplitA : ∑ ε : Fin n → Bool, A ε =
              (∑ ε : Fin n → Bool, ∑ t : Fin n, 2 * rademacherPM (ε t) * (1 - μ' t)) -
                ∑ ε : Fin n → Bool, ∑ t : Fin n, (1 - μ' t) ^ 2 := by
            dsimp [A]
            simp_rw [Finset.sum_sub_distrib]
          have hrad0 : ∑ ε : Fin n → Bool,
              ∑ t : Fin n, 2 * rademacherPM (ε t) * (1 - μ' t) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            let flipT : (Fin n → Bool) ≃ (Fin n → Bool) :=
              { toFun := fun ε i ↦ if i = t then !(ε i) else ε i
                invFun := fun ε i ↦ if i = t then !(ε i) else ε i
                left_inv := fun ε ↦ funext fun i ↦ by by_cases hi : i = t <;> simp [hi]
                right_inv := fun ε ↦ funext fun i ↦ by by_cases hi : i = t <;> simp [hi] }
            have hneg : (∑ ε : Fin n → Bool, 2 * rademacherPM (ε t) * (1 - μ' t)) =
                -(∑ ε : Fin n → Bool, 2 * rademacherPM (ε t) * (1 - μ' t)) := by
              have h1 : (∑ ε : Fin n → Bool, 2 * rademacherPM (ε t) * (1 - μ' t)) =
                  ∑ ε : Fin n → Bool, 2 * rademacherPM (flipT ε t) * (1 - μ' t) :=
                (Fintype.sum_equiv flipT
                  (fun ε ↦ 2 * rademacherPM (flipT ε t) * (1 - μ' t))
                  (fun ε ↦ 2 * rademacherPM (ε t) * (1 - μ' t)) (fun _ ↦ rfl)).symm
              have h2 : (∑ ε : Fin n → Bool, 2 * rademacherPM (flipT ε t) * (1 - μ' t)) =
                  ∑ ε : Fin n → Bool, -(2 * rademacherPM (ε t) * (1 - μ' t)) :=
                Finset.sum_congr rfl fun ε _ ↦ by cases hεt : ε t <;> simp [flipT, hεt]
              exact h1.trans (h2.trans (Finset.sum_neg_distrib (s := Finset.univ)
                (f := fun ε : Fin n → Bool ↦ 2 * rademacherPM (ε t) * (1 - μ' t))))
            linarith
          have hconst : ∑ _ε : Fin n → Bool, ∑ t : Fin n, (1 - μ' t) ^ 2 =
              (2 : ℝ) ^ n * ∑ t : Fin n, (1 - μ' t) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hsplitA, hrad0, zero_sub, hconst]
          ring
        rw [hsumA, mul_div_cancel_left₀ _ (by positivity)]
      have havg_diff : (∑ ε : Fin n → Bool, max 0 (B ε - A ε)) / (2 : ℝ) ^ n =
          4 * ((∑ ε : Fin n → Bool, max 0 ((∑ t : Fin n, rademacherPM (ε t)) - ∑ t : Fin n, μ' t)) /
            (2 : ℝ) ^ n) := by
        let negE : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun ε t ↦ !(ε t)
            invFun := fun ε t ↦ !(ε t)
            left_inv := fun ε ↦ funext fun t ↦ Bool.not_not (ε t)
            right_inv := fun ε ↦ funext fun t ↦ Bool.not_not (ε t) }
        have hsum_eq : ∑ ε : Fin n → Bool, max 0 (B ε - A ε) = 4 *
            ∑ ε : Fin n → Bool, max 0 ((∑ t : Fin n, rademacherPM (ε t)) - ∑ t : Fin n, μ' t) := by
          have h1 : ∑ ε : Fin n → Bool, max 0 (B ε - A ε) =
              ∑ ε : Fin n → Bool,
                4 * max 0 ((-∑ t : Fin n, rademacherPM (ε t)) - ∑ t : Fin n, μ' t) := by
            refine Finset.sum_congr rfl fun ε _ ↦ ?_
            rw [hdiff_eq ε, ← mul_zero (4 : ℝ), ← mul_max_of_nonneg _ _ (by norm_num), mul_zero]
          rw [h1, ← Finset.mul_sum]
          congr 1
          refine Fintype.sum_equiv negE
            (fun ε ↦ max 0 ((-∑ t : Fin n, rademacherPM (ε t)) - ∑ t : Fin n, μ' t))
            (fun ε ↦ max 0 ((∑ t : Fin n, rademacherPM (ε t)) - ∑ t : Fin n, μ' t)) fun ε ↦ ?_
          have hneg : ∑ t : Fin n, rademacherPM (negE ε t) = -∑ t : Fin n, rademacherPM (ε t) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ by cases hεt : ε t <;> simp [negE, hεt]
          rw [hneg]
        rw [hsum_eq, mul_div_assoc]
      rw [expectedNonseqOffsetRademacher_def]
      simp_rw [hsup_eq, hmax_le, Finset.sum_add_distrib, add_div, havg_A, havg_diff]
      let M : ℝ := ∑ t : Fin n, μ' t
      have hM_le_n : M ≤ n := by
        have := Finset.sum_le_sum (s := Finset.univ) (f := μ') (g := fun _ ↦ (1 : ℝ))
          fun t _ ↦ (hμ' t).2
        simpa [M] using this
      by_cases hM_half : M ≤ (n : ℝ) / 2
      · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hcs : ((n : ℝ) - M) ^ 2 ≤ (n : ℝ) * ∑ t : Fin n, (1 - μ' t) ^ 2 := by
          have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
            (f := fun t ↦ 1 - μ' t)
          have hsum_eq : ∑ t : Fin n, (1 - μ' t) = (n : ℝ) - M := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
          simpa [hsum_eq] using h1
        have hA_bound : -∑ t : Fin n, (1 - μ' t) ^ 2 ≤ -((n : ℝ) / 4) := by
          have hnM : (n : ℝ) / 2 ≤ (n : ℝ) - M := by linarith
          have hsq : ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) - M) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hnM 2
          have hdiv : ((n : ℝ) / 2) ^ 2 / (n : ℝ) ≤ ∑ t : Fin n, (1 - μ' t) ^ 2 := by
            rw [div_le_iff₀ hn_pos]; linarith
          linarith [show ((n : ℝ) / 2) ^ 2 / (n : ℝ) = (n : ℝ) / 4 by field_simp [hn_pos.ne']; ring]
        have hpos_le_abs : (∑ ε : Fin n → Bool,
            max 0 ((∑ t : Fin n, rademacherPM (ε t)) - M)) / (2 : ℝ) ^ n ≤
            Real.sqrt (n : ℝ) := by
          have h1 : ∑ ε : Fin n → Bool, max 0 ((∑ t : Fin n, rademacherPM (ε t)) - M) ≤
              ∑ ε : Fin n → Bool, |∑ t : Fin n, rademacherPM (ε t)| := by
            refine Finset.sum_le_sum fun ε _ ↦ max_le (abs_nonneg _) ?_
            linarith [le_abs_self (∑ t : Fin n, rademacherPM (ε t)), hM0]
          exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (avg_abs_rad_sum_le_sqrt n)
        have hsqrt_le : 16 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 256 ≤ n)
        have hn_sqrt : 4 * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 4 := by
          have hsq_r : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          nlinarith
        have htot0 : -∑ t : Fin n, (1 - μ' t) ^ 2 + 4 * ((∑ ε : Fin n → Bool,
            max 0 ((∑ t : Fin n, rademacherPM (ε t)) - M)) / (2 : ℝ) ^ n) ≤ 0 := by linarith
        exact htot0.trans (by positivity)
      · have hM_gt : (n : ℝ) / 2 < M := not_le.mp hM_half
        have hA_nonpos : -∑ t : Fin n, (1 - μ' t) ^ 2 ≤ 0 :=
          neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hpt_exp : ∀ ε : Fin n → Bool,
            max 0 ((∑ t : Fin n, rademacherPM (ε t)) - M) ≤
              Real.exp (-(n : ℝ) / 2) * Real.exp (∑ t : Fin n, rademacherPM (ε t)) := fun ε ↦ by
          have h1 : max 0 ((∑ t : Fin n, rademacherPM (ε t)) - M) ≤
              Real.exp ((∑ t : Fin n, rademacherPM (ε t)) - M) :=
            max_le (Real.exp_pos _).le (by
              have hadd := Real.add_one_le_exp ((∑ t : Fin n, rademacherPM (ε t)) - M)
              linarith)
          have h2 : Real.exp ((∑ t : Fin n, rademacherPM (ε t)) - M) ≤
              Real.exp (-(n : ℝ) / 2 + ∑ t : Fin n, rademacherPM (ε t)) :=
            Real.exp_le_exp.mpr (by linarith)
          exact h1.trans (h2.trans_eq (Real.exp_add _ _))
        have havg_exp : (∑ ε : Fin n → Bool,
            max 0 ((∑ t : Fin n, rademacherPM (ε t)) - M)) / (2 : ℝ) ^ n ≤
            (19 / 20 : ℝ) ^ n := by
          have hsum : (∑ ε : Fin n → Bool,
              max 0 ((∑ t : Fin n, rademacherPM (ε t)) - M)) / (2 : ℝ) ^ n ≤
              Real.exp (-(n : ℝ) / 2) *
                ((∑ ε : Fin n → Bool, Real.exp (∑ t : Fin n, rademacherPM (ε t))) /
                  (2 : ℝ) ^ n) := by
            have h1 := Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) ↦ hpt_exp ε
            rw [← Finset.mul_sum] at h1
            exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (mul_div_assoc _ _ _)
          rw [avg_exp_rad_eq_cosh_pow] at hsum
          have hexp_eq : Real.exp (-(n : ℝ) / 2) = (Real.exp (1 / 2))⁻¹ ^ n := by
            rw [← Real.exp_neg, ← Real.exp_nat_mul]
            congr 1; ring
          rw [hexp_eq, ← mul_pow, inv_mul_eq_div] at hsum
          have hbase_lt := cosh_one_div_sqrt_exp_lt
          have hbase_nonneg : 0 ≤ ((Real.exp 1 + Real.exp (-1)) / 2) / Real.exp (1 / 2) := by
            positivity
          exact hsum.trans (pow_le_pow_left₀ hbase_nonneg hbase_lt.le n)
        linarith
    by_cases hM : 0 ≤ ∑ t : Fin n, μ t
    · exact hmain μ hμ hM
    · let μNeg : Fin n → ℝ := fun t ↦ -μ t
      have hμNeg : ∀ t, μNeg t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦
        ⟨by linarith [(hμ t).2], by linarith [(hμ t).1]⟩
      have hMNeg : 0 ≤ ∑ t : Fin n, μNeg t := by
        dsimp [μNeg]; rw [Finset.sum_neg_distrib]; linarith
      have heq_neg : expectedNonseqOffsetRademacher F 2 μ x =
          expectedNonseqOffsetRademacher F 2 μNeg x := by
        let negE : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun ε t ↦ !(ε t)
            invFun := fun ε t ↦ !(ε t)
            left_inv := fun ε ↦ funext fun t ↦ Bool.not_not (ε t)
            right_inv := fun ε ↦ funext fun t ↦ Bool.not_not (ε t) }
        rw [expectedNonseqOffsetRademacher_def, expectedNonseqOffsetRademacher_def]
        congr 1
        refine Fintype.sum_equiv negE (fun ε ↦ nonseqOffsetRademacher F 2 μ x ε)
          (fun ε ↦ nonseqOffsetRademacher F 2 μNeg x ε) fun ε ↦ ?_
        rw [nonseqOffsetRademacher_def, nonseqOffsetRademacher_def]
        congr 1; ext r
        simp only [Set.mem_ofPred_eq, F, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨f, rfl | rfl, rfl⟩
          · refine ⟨fPos, Or.inr rfl, Finset.sum_congr rfl fun t _ ↦ ?_⟩
            cases hεt : ε t <;> simp [negE, fNeg, fPos, μNeg, hεt] <;> ring
          · refine ⟨fNeg, Or.inl rfl, Finset.sum_congr rfl fun t _ ↦ ?_⟩
            cases hεt : ε t <;> simp [negE, fNeg, fPos, μNeg, hεt] <;> ring
        · rintro ⟨f, rfl | rfl, rfl⟩
          · refine ⟨fPos, Or.inr rfl, Finset.sum_congr rfl fun t _ ↦ ?_⟩
            cases hεt : ε t <;> simp [negE, fNeg, fPos, μNeg, hεt] <;> ring
          · refine ⟨fNeg, Or.inl rfl, Finset.sum_congr rfl fun t _ ↦ ?_⟩
            cases hεt : ε t <;> simp [negE, fNeg, fPos, μNeg, hεt] <;> ring
      rw [heq_neg]
      exact hmain μNeg hμNeg hMNeg
  refine ⟨Unit, F, hFbdd, hscale, ?_⟩
  rw [zero_div, tildeOmegaNat_iff]
  rintro ⟨c, hc, r, hr, hspec⟩
  have h19 : ∀ n : ℕ, 256 ≤ n →
      c / (Real.log (Real.exp 1 * (n : ℝ))) ^ r ≤ 4 * (19 / 20 : ℝ) ^ n := fun n hn ↦ by
    have hn1 : 1 ≤ n := by omega
    have hlow := hspec n hn1
    rw [Real.rpow_zero, mul_one] at hlow
    have hne : { v : ℝ | ∃ (x : Fin n → Unit) (μ : Fin n → ℝ),
        (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧
          v = expectedNonseqOffsetRademacher F 2 μ x }.Nonempty :=
      ⟨_, fun _ ↦ (), fun _ ↦ 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
    exact hlow.trans (csSup_le hne fun _ ⟨x, μ, hμ, hEq⟩ ↦ hEq ▸ hexp_decay n hn μ x hμ)
  let R : ℕ := Nat.ceil r
  have hlog_le_n : ∀ n : ℕ, 256 ≤ n →
      (Real.log (Real.exp 1 * (n : ℝ))) ^ r ≤ (n : ℝ) ^ R := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
      have hexp : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hn1
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp]
    have hlog_n : Real.log (Real.exp 1 * (n : ℝ)) ≤ (n : ℝ) := by
      have h1 : Real.log (Real.exp 1 * (n : ℝ)) = 1 + Real.log (n : ℝ) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith)
      linarith
    have hpow_r : (Real.log (Real.exp 1 * (n : ℝ))) ^ r ≤
        (Real.log (Real.exp 1 * (n : ℝ))) ^ (R : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (Nat.le_ceil r)
    have hpow_n : (Real.log (Real.exp 1 * (n : ℝ))) ^ (R : ℝ) ≤ (n : ℝ) ^ (R : ℝ) :=
      Real.rpow_le_rpow (by linarith) hlog_n (Nat.cast_nonneg R)
    exact (hpow_r.trans hpow_n).trans_eq (Real.rpow_natCast _ R)
  have hpoly_exp : ∀ n : ℕ, 256 ≤ n →
      c / 4 ≤ (n : ℝ) ^ R / (20 / 19 : ℝ) ^ n := fun n hn ↦ by
    have hlog_pos : 0 < (Real.log (Real.exp 1 * (n : ℝ))) ^ r := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hexp : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hn1
      have hlog1 : 0 < Real.log (Real.exp 1 * (n : ℝ)) := by
        linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp]
      exact Real.rpow_pos_of_pos hlog1 r
    have h1 := mul_le_mul_of_nonneg_right (h19 n hn) hlog_pos.le
    rw [div_mul_cancel₀ _ hlog_pos.ne'] at h1
    have h2 : 4 * (19 / 20 : ℝ) ^ n * (Real.log (Real.exp 1 * (n : ℝ))) ^ r ≤
        4 * ((n : ℝ) ^ R / (20 / 19 : ℝ) ^ n) := by
      have hmul := mul_le_mul_of_nonneg_left (hlog_le_n n hn)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20) n))
      have hinv : (19 / 20 : ℝ) ^ n = ((20 / 19 : ℝ) ^ n)⁻¹ := by
        rw [← inv_pow]; norm_num
      calc 4 * (19 / 20 : ℝ) ^ n * (Real.log (Real.exp 1 * (n : ℝ))) ^ r
          ≤ 4 * (19 / 20 : ℝ) ^ n * (n : ℝ) ^ R := hmul
        _ = 4 * ((n : ℝ) ^ R / (20 / 19 : ℝ) ^ n) := by
              rw [hinv, div_eq_mul_inv]; ring
    linarith [h1, h2]
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ R / (20 / 19 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt R (by norm_num : (1 : ℝ) < 20 / 19)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (c / 8) (by positivity)
  have hlarge := hpoly_exp (max N 256) (le_max_right _ _)
  have hdist : dist (((max N 256 : ℕ) : ℝ) ^ R / (20 / 19 : ℝ) ^ max N 256) 0 < c / 8 :=
    hN (max N 256) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at hdist
  have hsmall := (abs_lt.mp hdist).2
  linarith

end ErrataCounterexample

end Papers.arxiv_2509_20618
