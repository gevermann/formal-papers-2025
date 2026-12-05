module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Mohit Gurumukhani,
   Noam Ringach, Rocco A. Servedio, "Improved Bounds for Coin Flipping, Leader Election, and
   Random Selection", arXiv:2504.01856, https://arxiv.org/abs/2504.01856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Probability.Azuma
public import Papers.arxiv_2504_01856.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biasing a Family of Boolean Functions

This module formalizes Section 3 (`sections/family_corruption.tex`) of
Chattopadhyay–Gurumukhani–Ringach–Servedio (`arXiv:2504.01856`):

* Multiplicative lower-tail concentration for `[0, 1]`-increment submartingales with uniform
  conditional drift (`azuma_rsz`, repairing the omitted conditioning in `lem: azuma rsz`, together
  with the compiling counterexample `azuma_rsz_unconditional_counterexample` to the literal
  unconditional statement).
* The heavy-variable or large-total-influence dichotomy (`kkl_heavy_or_average_influence`,
  `lem: kkl - heavy or average influence`), derived cleanly from Talagrand's inequality in
  `CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial`.
* The semi-random heavy-plus-random biasing process and its exact coupling to a uniformly random
  permutation (`semi_random_process_succeeds`, `most_random_set_with_small_heavy_set_corrupts`,
  corresponding to `claim: process succeeds` and `lem: most random set with small heavy set
  corrupts f`).
* The bipartite double-counting theorem (`most_functions_from_family_corrupted`, corresponding to
  `lem: most functions from family can be corrupted with random and heavy set`): for any family
  `ℱ` of Boolean functions on `ℓ` bits, a single common set `B_R` of size at most
  `100 ℓ log₂(1/δ) / (γ log₂ h)` suffices so that `(1 - δ)`-fraction of functions `f ∈ ℱ` admit a
  specialized heavy set `B_H(f)` of size at most `h` with `B_R ∪ B_H(f)` `(1 - γ)`-biasing `f`.

## Main results

* `Papers.arxiv_2504_01856.azuma_rsz`,
  `Papers.arxiv_2504_01856.azuma_rsz_unconditional_counterexample`
* `Papers.arxiv_2504_01856.kkl_heavy_or_average_influence`
* `Papers.arxiv_2504_01856.most_random_set_with_small_heavy_set_corrupts`
* `Papers.arxiv_2504_01856.most_functions_from_family_corrupted`
-/

public section

namespace Papers.arxiv_2504_01856

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Multiplicative submartingale concentration (`lem: azuma rsz`) -/

/-- Convexity chord bound for `exp (-t * s)` on `s ∈ [0, 1]`. -/
private theorem exp_neg_mul_le_one_add {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (-t * s) ≤ 1 + s * (Real.exp (-t) - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-t)) (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm s (-t)] at h
  linarith

/-- Strict quadratic upper bound `exp (-η) < 1 - η + η² / 2` for `η > 0`. -/
private theorem exp_neg_lt_one_sub_add_sq_div_two {η : ℝ} (hη : 0 < η) :
    Real.exp (-η) < 1 - η + η ^ 2 / 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hη.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have hlt : 1 + η + η ^ 2 / 2 < Real.exp η := by nlinarith [pow_pos hη 3]
  have hpos : 0 < 1 - η + η ^ 2 / 2 := by nlinarith [sq_nonneg (η - 1)]
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos η)]
  have hprod : 1 < (1 - η + η ^ 2 / 2) * (1 + η + η ^ 2 / 2) := by
    have h4 : 0 < η ^ 4 / 4 := by positivity
    linarith [show (1 - η + η ^ 2 / 2) * (1 + η + η ^ 2 / 2) = 1 + η ^ 4 / 4 by ring]
  nlinarith

/-- Exponential moment bound for a `[0, 1]`-increment process with uniform conditional
drift `≥ μ`. -/
private theorem tsum_seqProcess_exp_neg_le {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (Z : ∀ k : ℕ, (Fin k → α) → ℝ)
    {μ t : ℝ} (ht : 0 ≤ t) (m : ℕ) (hZ0 : Z 0 Fin.elim0 = 0)
    (hrange : ∀ k, k < m → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, Z (k + 1) (Fin.snoc h x) - Z k h ∈ Set.Icc (0 : ℝ) 1)
    (hdrift : ∀ k, k < m → ∀ h ∈ (seqProcess step k).support,
      μ ≤ ∑' x : α, ((step k h) x).toReal * (Z (k + 1) (Fin.snoc h x) - Z k h)) :
    ∑' h : Fin m → α, seqProcess step m h * ENNReal.ofReal (Real.exp (-t * Z m h)) ≤
      ENNReal.ofReal (Real.exp (m * μ * (Real.exp (-t) - 1))) := by
  induction m with
  | zero =>
    rw [seqProcess, tsum_eq_single Fin.elim0 fun h hh => absurd (Subsingleton.elim h _) hh]
    simp [hZ0]
  | succ m ih =>
    have ih' := ih (fun k hk => hrange k (Nat.lt_succ_of_lt hk))
      (fun k hk => hdrift k (Nat.lt_succ_of_lt hk))
    rw [seqProcess, tsum_bind_mul]
    have hstep (h : Fin m → α) :
        seqProcess step m h *
          (∑' h' : Fin (m + 1) → α, ((step m h).map fun x => Fin.snoc h x) h' *
            ENNReal.ofReal (Real.exp (-t * Z (m + 1) h'))) ≤
        seqProcess step m h *
          (ENNReal.ofReal (Real.exp (-t * Z m h)) *
            ENNReal.ofReal (Real.exp (μ * (Real.exp (-t) - 1)))) := by
      classical
      by_cases hh : h ∈ (seqProcess step m).support
      · rw [tsum_map_mul]
        refine mul_le_mul_right ?_ _
        let Δ : α → ℝ := fun x => Z (m + 1) (Fin.snoc h x) - Z m h
        have hsplit (x : α) :
            step m h x * ENNReal.ofReal (Real.exp (-t * Z (m + 1) (Fin.snoc h x))) =
              ENNReal.ofReal (Real.exp (-t * Z m h)) *
                (step m h x * ENNReal.ofReal (Real.exp (-t * Δ x))) := by
          rw [show -t * Z (m + 1) (Fin.snoc h x) = -t * Z m h + -t * Δ x by dsimp [Δ]; ring,
            Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]
        simp_rw [hsplit]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        have hΔ := hrange m (Nat.lt_succ_self m) h hh
        have hμ := hdrift m (Nat.lt_succ_self m) h hh
        have hterm_eq (x : α) :
            step m h x * ENNReal.ofReal (Real.exp (-t * Δ x)) =
              ENNReal.ofReal ((step m h x).toReal * Real.exp (-t * Δ x)) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ x)]
        have hs_exp : Summable fun x : α => (step m h x).toReal * Real.exp (-t * Δ x) :=
          summable_toReal_mul_of_abs_le (step m h) (fun x => Real.exp (-t * Δ x)) (C := 1)
            fun x hx => by
              rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
                (hΔ x hx).1)
        have hs_Δ : Summable fun x : α => (step m h x).toReal * Δ x :=
          summable_toReal_mul_of_abs_le (step m h) Δ (C := 1) fun x hx => by
            rw [abs_of_nonneg (hΔ x hx).1]; exact (hΔ x hx).2
        have hlin_sum : Summable fun x : α =>
            (step m h x).toReal + (step m h x).toReal * Δ x * (Real.exp (-t) - 1) :=
          (summable_toReal (step m h)).add (hs_Δ.mul_right _)
        have hreal : ∑' x : α, (step m h x).toReal * Real.exp (-t * Δ x) ≤
            Real.exp (μ * (Real.exp (-t) - 1)) := by
          have hpt (x : α) : (step m h x).toReal * Real.exp (-t * Δ x) ≤
              (step m h x).toReal + (step m h x).toReal * Δ x * (Real.exp (-t) - 1) := by
            by_cases hx : x ∈ (step m h).support
            · have hc := exp_neg_mul_le_one_add (hΔ x hx) t
              have hm := mul_le_mul_of_nonneg_left hc (ENNReal.toReal_nonneg (a := step m h x))
              linarith
            · rw [(step m h).apply_eq_zero_iff x |>.mpr hx, ENNReal.toReal_zero]
              simp
          have hle1 := hs_exp.tsum_le_tsum hpt hlin_sum
          rw [(summable_toReal (step m h)).tsum_add (hs_Δ.mul_right (Real.exp (-t) - 1)),
            tsum_toReal, tsum_mul_right] at hle1
          have hexp_np : Real.exp (-t) - 1 ≤ 0 :=
            sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
          have hle2 : (∑' x : α, (step m h x).toReal * Δ x) * (Real.exp (-t) - 1) ≤
              μ * (Real.exp (-t) - 1) :=
            mul_le_mul_of_nonpos_right hμ hexp_np
          linarith [Real.add_one_le_exp (μ * (Real.exp (-t) - 1))]
        simp_rw [hterm_eq]
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun x => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hs_exp]
        exact ENNReal.ofReal_le_ofReal hreal
      · rw [((seqProcess step m).apply_eq_zero_iff h).mpr hh, zero_mul, zero_mul]
    calc ∑' h : Fin m → α, seqProcess step m h *
            ∑' h' : Fin (m + 1) → α, ((step m h).map fun x => Fin.snoc h x) h' *
              ENNReal.ofReal (Real.exp (-t * Z (m + 1) h'))
        ≤ ∑' h : Fin m → α, seqProcess step m h *
            (ENNReal.ofReal (Real.exp (-t * Z m h)) *
              ENNReal.ofReal (Real.exp (μ * (Real.exp (-t) - 1)))) := tsum_le_tsum hstep
      _ = (∑' h : Fin m → α, seqProcess step m h * ENNReal.ofReal (Real.exp (-t * Z m h))) *
            ENNReal.ofReal (Real.exp (μ * (Real.exp (-t) - 1))) := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal (Real.exp (m * μ * (Real.exp (-t) - 1))) *
            ENNReal.ofReal (Real.exp (μ * (Real.exp (-t) - 1))) := mul_le_mul_left ih' _
      _ = ENNReal.ofReal (Real.exp (((m + 1 : ℕ) : ℝ) * μ * (Real.exp (-t) - 1))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; push_cast; ring

/-- **Multiplicative submartingale lower-tail inequality** (repaired conditional-drift form of
`lem: azuma rsz`, `sections/family_corruption.tex:47-53`, originally Lemma 9 of Russell–Saks–
Zuckerman 2002): if `Z_0 = 0`, each step increment `Z_{k+1} - Z_k` lies in `[0, 1]` on supported
transitions, and has conditional expectation at least `μ` given the prefix `h`, then for `0 < μ`
and `0 < η`, `Pr[Z_m < (1 - η) * m * μ] < exp (-η² * μ * m / 2)`. -/
theorem azuma_rsz {α : Type*} (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (Z : ∀ k : ℕ, (Fin k → α) → ℝ) {μ η : ℝ} (hμ0 : 0 < μ) (hη0 : 0 < η)
    (m : ℕ) (hZ0 : Z 0 Fin.elim0 = 0)
    (hrange : ∀ k, k < m → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, Z (k + 1) (Fin.snoc h x) - Z k h ∈ Set.Icc (0 : ℝ) 1)
    (hdrift : ∀ k, k < m → ∀ h ∈ (seqProcess step k).support,
      μ ≤ ∑' x : α, ((step k h) x).toReal * (Z (k + 1) (Fin.snoc h x) - Z k h)) :
    ((seqProcess step m).toOuterMeasure
        {h : Fin m → α | Z m h < (1 - η) * m * μ}).toReal <
      Real.exp (-(η ^ 2 * μ * m / 2)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : {h : Fin 0 → α | Z 0 h < (1 - η) * (0 : ℕ) * μ} = ∅ := by
      ext h
      simp [Subsingleton.elim h Fin.elim0, hZ0]
    rw [hempty]
    simp
  · set E : Set (Fin m → α) := {h | Z m h < (1 - η) * m * μ}
    have hmarkov :
        (seqProcess step m).toOuterMeasure E *
          ENNReal.ofReal (Real.exp (-η * ((1 - η) * m * μ))) ≤
        ENNReal.ofReal (Real.exp (m * μ * (Real.exp (-η) - 1))) := by
      rw [toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_right]
      refine (tsum_le_tsum fun h => ?_).trans
        (tsum_seqProcess_exp_neg_le step Z hη0.le m hZ0 hrange hdrift)
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      classical
      by_cases hh : h ∈ E
      · simp only [Set.indicator_of_mem hh, Pi.one_apply, one_mul]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (show Z m h ≤ (1 - η) * m * μ from hh.le)
            (neg_nonpos.mpr hη0.le)))
      · simp only [Set.indicator_of_notMem hh, zero_mul, zero_le]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ← le_div_iff₀ (Real.exp_pos _),
      ← Real.exp_sub] at hreal
    refine hreal.trans_lt (Real.exp_lt_exp.mpr ?_)
    have hlt := exp_neg_lt_one_sub_add_sq_div_two hη0
    have hmμ : 0 < (m : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hm) hμ0
    have hmul : (m : ℝ) * μ * (Real.exp (-η) - 1) < (m : ℝ) * μ * (-η + η ^ 2 / 2) :=
      mul_lt_mul_of_pos_left (by linarith) hmμ
    linarith

/-- **Counterexample to the literal unconditional-drift wording of `lem: azuma rsz`**
(`sections/family_corruption.tex:47-53`): taking `B ~ Bernoulli(1/2)` and `Z_k = k * B` defines a
submartingale with `Z_0 = 0`, increments `Z_k - Z_{k-1} = B ∈ [0, 1]`, and unconditional mean
`E[Z_k - Z_{k-1}] = 1/2 = μ`, yet `Pr[Z_100 < (1 - 1/2) * 100 * (1/2)] = 1/2 ≥ exp(-100 / 16)`.
This shows that conditional drift `E[Z_k - Z_{k-1} | Z_0, …, Z_{k-1}] ≥ μ` is required. -/
theorem azuma_rsz_unconditional_counterexample :
    ∃ (step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool) (Z : ∀ k : ℕ, (Fin k → Bool) → ℝ),
      Z 0 Fin.elim0 = 0 ∧
      (∀ k, k < 100 → ∀ h ∈ (seqProcess step k).support,
        ∀ x ∈ (step k h).support, Z (k + 1) (Fin.snoc h x) - Z k h ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, k < 100 → ∀ h ∈ (seqProcess step k).support,
        Z k h ≤ ∑' x : Bool, ((step k h) x).toReal * Z (k + 1) (Fin.snoc h x)) ∧
      (∀ k, k < 100 →
        (1 / 2 : ℝ) ≤ ∑' h : Fin (k + 1) → Bool,
          ((seqProcess step (k + 1)) h).toReal * (Z (k + 1) h - Z k (Fin.init h))) ∧
      Real.exp (-((1 / 2 : ℝ) ^ 2 * (1 / 2) * 100 / 2)) ≤
        ((seqProcess step 100).toOuterMeasure
          {h : Fin 100 → Bool | Z 100 h < (1 - 1 / 2) * 100 * (1 / 2)}).toReal := by
  let step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool
    | 0, _ => PMF.uniformOfFintype Bool
    | _ + 1, h => PMF.pure (h 0)
  let Z : ∀ k : ℕ, (Fin k → Bool) → ℝ
    | 0, _ => 0
    | k + 1, h => if h 0 = true then ((k + 1 : ℕ) : ℝ) else 0
  have hconst : ∀ (m : ℕ) (h : Fin (m + 1) → Bool),
      seqProcess step (m + 1) h =
        if h = fun _ => h 0 then (2 : ℝ≥0∞)⁻¹ else 0 := by
    intro m
    induction m with
    | zero =>
      intro h
      have heq : h = fun _ => h 0 := funext fun i => by fin_cases i; rfl
      rw [seqProcess_apply, ite_eq_left heq]
      simp [step, PMF.uniformOfFintype_apply]
    | succ m ih =>
      intro h
      conv_lhs => rw [← Fin.snoc_init_self h]
      rw [seqProcess, PMF.bind_apply, tsum_eq_single (Fin.init h) fun p hp => ?_,
        PMF.map_apply, tsum_eq_single (h (Fin.last (m + 1))) fun b hb => ?_]
      · rw [ih (Fin.init h)]
        have h0 : Fin.init h 0 = h 0 := rfl
        have hlast : step (m + 1) (Fin.init h) (h (Fin.last (m + 1))) =
            if h (Fin.last (m + 1)) = h 0 then 1 else 0 := by
          simp [step, PMF.pure_apply, h0]
        rw [hlast]
        by_cases h1 : Fin.init h = fun _ => h 0
        · by_cases h2 : h (Fin.last (m + 1)) = h 0
          · have hall : h = fun _ => h 0 :=
              funext fun i => Fin.lastCases h2 (fun j => congrFun h1 j) i
            rw [h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left hall, ite_eq_left rfl, mul_one]
          · have hne : h ≠ fun _ => h 0 := fun hall => h2 (congrFun hall (Fin.last (m + 1)))
            rw [h0, ite_eq_left h1, ite_eq_right h2, ite_eq_right hne, ite_eq_left rfl, mul_zero]
        · have hne : h ≠ fun _ => h 0 := fun hall =>
            h1 (funext fun j => congrFun hall j.castSucc)
          rw [h0, ite_eq_right h1, ite_eq_right hne, zero_mul]
      · exact ite_eq_right fun heq => hb (Fin.snoc_right_injective (Fin.init h) heq.symm)
      · refine mul_eq_zero_of_right _ ?_
        rw [PMF.map_apply, tsum_fintype]
        exact sum_eq_zero fun b _ => ite_eq_right fun heq =>
          hp (by simpa [Fin.init_snoc] using (congrArg Fin.init heq).symm)
  have hdiff (k : ℕ) (h : Fin (k + 1) → Bool) :
      Z (k + 1) h - Z k (Fin.init h) = if h 0 = true then (1 : ℝ) else 0 := by
    cases k with
    | zero => simp [Z]
    | succ k =>
      have h0 : Fin.init h 0 = h 0 := rfl
      simp only [Z, h0]
      split_ifs <;> push_cast <;> ring
  refine ⟨step, Z, rfl, ?_, ?_, ?_, ?_⟩
  · intro k _ h _ x _
    have hd := hdiff k (Fin.snoc h x)
    rw [Fin.init_snoc] at hd
    rw [hd]
    split_ifs <;> norm_num
  · intro k _ h _
    have hnn (x : Bool) : Z k h ≤ Z (k + 1) (Fin.snoc h x) := by
      have hd := hdiff k (Fin.snoc h x)
      rw [Fin.init_snoc] at hd
      have : 0 ≤ Z (k + 1) (Fin.snoc h x) - Z k h := by rw [hd]; split_ifs <;> norm_num
      linarith
    calc Z k h = ∑ x : Bool, ((step k h) x).toReal * Z k h := by
          rw [← sum_mul, sum_toReal, one_mul]
      _ ≤ ∑ x : Bool, ((step k h) x).toReal * Z (k + 1) (Fin.snoc h x) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hnn x) ENNReal.toReal_nonneg
      _ = ∑' x : Bool, ((step k h) x).toReal * Z (k + 1) (Fin.snoc h x) :=
          (tsum_fintype _).symm
  · intro k _
    rw [tsum_fintype]
    have hterm (h : Fin (k + 1) → Bool) :
        ((seqProcess step (k + 1)) h).toReal * (Z (k + 1) h - Z k (Fin.init h)) =
          if h = fun _ => true then (1 / 2 : ℝ) else 0 := by
      rw [hconst k h, hdiff k h]
      by_cases heq : h = fun _ => true
      · subst heq; simp
      · by_cases h0 : h = fun _ => h 0
        · have hf : h 0 = false := by
            by_contra ht
            exact heq (h0.trans (by simp [Bool.eq_true_of_not_eq_false ht]))
          rw [ite_eq_left h0, ite_eq_right heq, hf]
          simp
        · rw [ite_eq_right h0, ite_eq_right heq]
          simp
    simp_rw [hterm]
    simp
  · have hmem : (fun _ : Fin 100 => false) ∈
        {h : Fin 100 → Bool | Z 100 h < (1 - 1 / 2) * 100 * (1 / 2)} := by
      change Z 100 (fun _ => false) < _
      simp only [Z, Bool.false_eq_true, ↓reduceIte]
      norm_num
    have hprob_ge : (1 / 2 : ℝ) ≤ ((seqProcess step 100).toOuterMeasure
        {h : Fin 100 → Bool | Z 100 h < (1 - 1 / 2) * 100 * (1 / 2)}).toReal := by
      rw [toOuterMeasure_apply_toReal]
      have hsingle := single_le_sum (f := fun a : Fin 100 → Bool =>
        if a ∈ {h : Fin 100 → Bool | Z 100 h < (1 - 1 / 2) * 100 * (1 / 2)}
        then ((seqProcess step 100) a).toReal else 0)
        (fun a _ => by split_ifs <;> positivity) (mem_univ (fun _ : Fin 100 => false))
      have hval : ((seqProcess step 100) (fun _ : Fin 100 => false)).toReal = 1 / 2 := by
        rw [hconst 99, ite_eq_left rfl, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
      simp only [hmem, ↓reduceIte, hval] at hsingle
      exact hsingle
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * (1 / 2) * 100 / 2)) ≤ 1 / 2 := by
      have h2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := Real.exp_neg_two_le_one_third
      have hle : -((1 / 2 : ℝ) ^ 2 * (1 / 2) * 100 / 2) ≤ -2 := by norm_num
      linarith [Real.exp_le_exp.mpr hle]
    linarith

/-! ### Heavy-or-average influence lower bound (`lem: kkl - heavy or average influence`) -/

/-- Variance of `signVal ∘ f` in terms of `p = Pr[f = true]`: `Var[signVal ∘ f] = 4 p (1 - p)`. -/
theorem expect_sub_expect_sq_signVal_eq_four_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) =
      4 * (𝔼 x, if f x = true then (1 : ℝ) else 0) *
        (1 - 𝔼 x, if f x = true then (1 : ℝ) else 0) := by
  rw [expect_sub_expect_sq_signVal]
  have hmean : (𝔼 x, signVal (f x)) = 1 - 2 * (𝔼 x, if f x = true then (1 : ℝ) else 0) := by
    have hpt (x : ι → Bool) : signVal (f x) = 1 - 2 * if f x = true then (1 : ℝ) else 0 := by
      cases f x <;> norm_num
    simp_rw [hpt, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  rw [hmean]
  ring

/-- Sharp Talagrand-based total-influence lower bound: if `γ ≤ Pr[f = true] ≤ 1 - γ` (`0 < γ < 1/2`)
and every coordinate influence is at most `θ` (`0 < θ < 1`), then
`γ * Real.log (1 / θ) / 3 ≤ totalInfluence (signVal ∘ f)`. -/
theorem totalInfluence_ge_of_influence_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {γ θ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlo : γ ≤ 𝔼 x, if f x = true then (1 : ℝ) else 0)
    (hhi : (𝔼 x, if f x = true then (1 : ℝ) else 0) ≤ 1 - γ)
    (hinf : ∀ i, influence i (fun x => signVal (f x)) ≤ θ) :
    γ * Real.log (1 / θ) / 3 ≤ totalInfluence (fun x => signVal (f x)) := by
  have htal := expect_sub_expect_sq_le_six_mul_sum_influence_div_log f
    (fun i => (hinf i).trans_lt hθ1)
  have hvar : 2 * γ ≤ 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 := by
    rw [expect_sub_expect_sq_signVal_eq_four_mul]
    set p := 𝔼 x, if f x = true then (1 : ℝ) else 0
    have h1 : 4 * γ * (1 - γ) ≤ 4 * p * (1 - p) := by nlinarith
    have h2 : 2 * γ ≤ 4 * γ * (1 - γ) := by nlinarith
    linarith
  have hlogθ : 0 < Real.log (1 / θ) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hθ0 |>.mpr hθ1)
  have hsum : ∑ i : ι, influence i (fun x => signVal (f x)) /
      Real.log (influence i (fun x => signVal (f x)))⁻¹ ≤
      totalInfluence (fun x => signVal (f x)) / Real.log (1 / θ) := by
    rw [totalInfluence, sum_div]
    refine sum_le_sum fun i _ => ?_
    set a := influence i (fun x => signVal (f x))
    have ha0 : 0 ≤ a := influence_nonneg i _
    rcases ha0.eq_or_lt with ha | ha
    · rw [← ha, zero_div, zero_div]
    · have hinv : 1 / θ ≤ a⁻¹ := by
        rw [one_div]; exact inv_anti₀ ha (hinf i)
      have hlogle : Real.log (1 / θ) ≤ Real.log a⁻¹ :=
        Real.log_le_log (by positivity) hinv
      exact div_le_div_of_nonneg_left ha.le hlogθ hlogle
  have h6 : 2 * γ ≤ 6 * (totalInfluence (fun x => signVal (f x)) / Real.log (1 / θ)) :=
    hvar.trans (htal.trans (mul_le_mul_of_nonneg_left hsum (by norm_num)))
  rw [← mul_div_assoc, le_div_iff₀ hlogθ] at h6
  linarith

/-- **Heavy-or-average influence lemma** (`lem: kkl - heavy or average influence`,
`sections/family_corruption.tex:58-63`): if `0 < γ < 1/2`, `0 < θ < 1/8`,
`γ ≤ Pr[f = true] ≤ 1 - γ`, and `I_i(f) ≤ θ` for all `i`, then
`∑ i, I_i(f) ≥ γ * log₂(1 / θ) / 20`. -/
theorem kkl_heavy_or_average_influence {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    {γ θ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 8)
    (hlo : γ ≤ 𝔼 x, if f x = true then (1 : ℝ) else 0)
    (hhi : (𝔼 x, if f x = true then (1 : ℝ) else 0) ≤ 1 - γ)
    (hinf : ∀ i, influence i (fun x => signVal (f x)) ≤ θ) :
    γ * Real.logb 2 (1 / θ) / 20 ≤ totalInfluence (fun x => signVal (f x)) := by
  have h := totalInfluence_ge_of_influence_le f hγ0 hγ1 hθ0 (by linarith) hlo hhi hinf
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogpos : 0 ≤ Real.log (1 / θ) :=
    Real.log_nonneg (by rw [one_div]; exact (one_lt_inv₀ hθ0 |>.mpr (by linarith)).le)
  have hconv : Real.logb 2 (1 / θ) = Real.log (1 / θ) / Real.log 2 := rfl
  rw [hconv]
  have hdiv : Real.log (1 / θ) / Real.log 2 ≤ 2 * Real.log (1 / θ) := by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith
  have hmul : γ * (Real.log (1 / θ) / Real.log 2) ≤ 2 * (γ * Real.log (1 / θ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hdiv hγ0.le]
  have hnn : 0 ≤ γ * Real.log (1 / θ) := mul_nonneg hγ0.le hlogpos
  linarith

/-! ### Semi-random biasing process (`claim: process succeeds` and family biasing) -/

/-- Uniform expectation of `biasFunc f S o`, i.e., the optimal biasing probability of `S`. -/
noncomputable def biasProb {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (S : Finset (Fin ℓ)) (o : Bool) : ℝ :=
  𝔼 z : Fin ℓ → Bool, if biasFunc f S o z = true then (1 : ℝ) else 0

private theorem biasProb_le_one {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (S : Finset (Fin ℓ)) (o : Bool) : biasProb f S o ≤ 1 :=
  expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num

private theorem biasProb_nonneg {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (S : Finset (Fin ℓ)) (o : Bool) : 0 ≤ biasProb f S o :=
  expect_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Deterministic greedy heavy-coordinate closure: repeatedly adds the least coordinate `i ∉ S`
whose influence on `biasFunc f S o` is at least `2 / h`, stopping once `biasProb f S o ≥ 1 - γ`
or no such coordinate exists. -/
private noncomputable def addHeavyAux {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) : ℕ → Finset (Fin ℓ) → Finset (Fin ℓ)
  | 0, S => S
  | fuel + 1, S => by
    classical
    exact if biasProb f S o < 1 - γ then
      let cand := (univ \ S).filter fun i =>
        (2 : ℝ) / h ≤ influence i (fun x => signVal (biasFunc f S o x))
      if hne : cand.Nonempty then
        addHeavyAux f o h γ fuel (insert (cand.min' hne) S)
      else S
    else S

private noncomputable def addHeavy {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (S : Finset (Fin ℓ)) : Finset (Fin ℓ) :=
  addHeavyAux f o h γ ℓ S

private theorem subset_addHeavyAux {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool) (o : Bool) (h : ℕ) (γ : ℝ) :
    ∀ fuel S, S ⊆ addHeavyAux f o h γ fuel S
  | 0, _ => Subset.rfl
  | fuel + 1, S => by
    classical
    simp only [addHeavyAux]
    split_ifs with hlt hne
    · exact (subset_insert _ S).trans (subset_addHeavyAux f o h γ fuel _)
    · exact Subset.rfl
    · exact Subset.rfl

private theorem subset_addHeavy {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool) (o : Bool) (h : ℕ) (γ : ℝ)
    (S : Finset (Fin ℓ)) : S ⊆ addHeavy f o h γ S :=
  subset_addHeavyAux f o h γ ℓ S

/-- Each heavy coordinate added by `addHeavyAux` increases `biasProb` by at least `1 / h`. -/
private theorem biasProb_addHeavyAux_ge {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) {h : ℕ} (hh : 0 < h) (γ : ℝ) :
    ∀ fuel S,
      biasProb f S o + ((#(addHeavyAux f o h γ fuel S \ S) : ℝ) / h) ≤
        biasProb f (addHeavyAux f o h γ fuel S) o
  | 0, S => by simp [addHeavyAux]
  | fuel + 1, S => by
    classical
    simp only [addHeavyAux]
    split_ifs with hlt hne
    · set cand := (univ \ S).filter fun i =>
        (2 : ℝ) / h ≤ influence i (fun x => signVal (biasFunc f S o x))
      set i := cand.min' hne
      have hi_mem : i ∈ cand := min'_mem cand hne
      have hi_not : i ∉ S := (mem_sdiff.mp (mem_filter.mp hi_mem).1).2
      have hi_inf : (2 : ℝ) / h ≤ influence i (fun x => signVal (biasFunc f S o x)) :=
        (mem_filter.mp hi_mem).2
      have hstep : biasProb f S o + 1 / h ≤ biasProb f (insert i S) o := by
        have hins := expect_biasFunc_insert f S o i
        change biasProb f (insert i S) o = biasProb f S o +
          influence i (fun x => signVal (biasFunc f S o x)) / 2 at hins
        have hhalf : (1 : ℝ) / h = (2 : ℝ) / h / 2 := by ring
        linarith
      have hih := biasProb_addHeavyAux_ge f o hh γ fuel (insert i S)
      set T := addHeavyAux f o h γ fuel (insert i S)
      have hsub : insert i S ⊆ T := subset_addHeavyAux f o h γ fuel (insert i S)
      have hcard : #(T \ S) = #(T \ insert i S) + 1 := by
        have hSsub : S ⊆ T := (subset_insert i S).trans hsub
        have h1 := card_sdiff_add_card_eq_card hSsub
        have h2 := card_sdiff_add_card_eq_card hsub
        rw [card_insert_of_notMem hi_not] at h2
        omega
      rw [hcard, Nat.cast_add, Nat.cast_one, add_div]
      linarith
    · simp
    · simp

/-- When `fuel ≥ ℓ - #S`, `addHeavyAux` terminates at a fixed point: either `biasProb ≥ 1 - γ`
or every coordinate has influence strictly less than `2 / h`. -/
private theorem addHeavyAux_done {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) {h : ℕ} (hh : 0 < h) (γ : ℝ) :
    ∀ fuel S, ℓ - #S ≤ fuel →
      1 - γ ≤ biasProb f (addHeavyAux f o h γ fuel S) o ∨
      ∀ i : Fin ℓ, influence i (fun x => signVal (biasFunc f (addHeavyAux f o h γ fuel S) o x)) <
        (2 : ℝ) / h
  | 0, S, hfuel => by
    have hcard : #S = ℓ := by
      have : #S ≤ ℓ := by simpa using card_le_univ S
      omega
    have hSuniv : S = univ := eq_univ_of_card S (by simpa using hcard)
    right; intro i
    rw [addHeavyAux, influence_biasFunc_of_mem f (hSuniv ▸ mem_univ i) o]
    positivity
  | fuel + 1, S, hfuel => by
    classical
    simp only [addHeavyAux]
    split_ifs with hlt hne
    · set cand := (univ \ S).filter fun i =>
        (2 : ℝ) / h ≤ influence i (fun x => signVal (biasFunc f S o x))
      have hi_not : cand.min' hne ∉ S :=
        (mem_sdiff.mp (mem_filter.mp (min'_mem cand hne)).1).2
      have hcard_ins : #(insert (cand.min' hne) S) = #S + 1 := card_insert_of_notMem hi_not
      have hcard_le : #S < ℓ := by
        have hlt_u : S ⊂ univ := ssubset_univ_iff.mpr fun hu => hi_not (hu ▸ mem_univ _)
        simpa using card_lt_card hlt_u
      exact addHeavyAux_done f o hh γ fuel (insert (cand.min' hne) S) (by omega)
    · right
      intro i
      by_cases hiS : i ∈ S
      · rw [influence_biasFunc_of_mem f hiS o]; positivity
      · by_contra hge
        push Not at hge
        exact hne ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hiS⟩, hge⟩⟩
    · left; exact not_lt.mp hlt

private theorem addHeavy_done {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) {h : ℕ} (hh : 0 < h) (γ : ℝ) (S : Finset (Fin ℓ)) :
    1 - γ ≤ biasProb f (addHeavy f o h γ S) o ∨
      ∀ i : Fin ℓ, influence i (fun x => signVal (biasFunc f (addHeavy f o h γ S) o x)) <
        (2 : ℝ) / h :=
  addHeavyAux_done f o hh γ ℓ S (Nat.sub_le ℓ #S)

/-- State `(B_R, B_H)` after feeding trajectory `v : Fin t → Fin ℓ` into the interleaved
heavy-closure + random-pick process. -/
private noncomputable def semiState {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) : ∀ t : ℕ, (Fin t → Fin ℓ) → Finset (Fin ℓ) × Finset (Fin ℓ)
  | 0, _ => (∅, addHeavy f o h γ ∅)
  | t + 1, v =>
    let p := semiState f o h γ t (Fin.init v)
    let B_R' := insert (v (Fin.last t)) p.1
    let S' := addHeavy f o h γ (B_R' ∪ p.2)
    (B_R', S' \ B_R')

private theorem semiState_snoc {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (t : ℕ) (v : Fin t → Fin ℓ) (x : Fin ℓ) :
    semiState f o h γ (t + 1) (Fin.snoc v x) =
      let p := semiState f o h γ t v
      let B_R' := insert x p.1
      let S' := addHeavy f o h γ (B_R' ∪ p.2)
      (B_R', S' \ B_R') := by
  simp only [semiState, Fin.init_snoc, Fin.snoc_last]

/-- Union `B_R ∪ B_H` at step `t`. -/
noncomputable def semiSet {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (t : ℕ) (v : Fin t → Fin ℓ) : Finset (Fin ℓ) :=
  (semiState f o h γ t v).1 ∪ (semiState f o h γ t v).2

private theorem semiSet_snoc_eq {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (t : ℕ) (v : Fin t → Fin ℓ) (x : Fin ℓ) :
    semiSet f o h γ (t + 1) (Fin.snoc v x) =
      addHeavy f o h γ (insert x (semiSet f o h γ t v)) := by
  simp only [semiSet, semiState_snoc]
  have hsub : insert x (semiState f o h γ t v).1 ⊆
      addHeavy f o h γ (insert x (semiState f o h γ t v).1 ∪ (semiState f o h γ t v).2) :=
    subset_union_left.trans (subset_addHeavy f o h γ _)
  rw [union_sdiff_of_subset hsub, insert_union]

private theorem semiSet_snoc_subset {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (t : ℕ) (v : Fin t → Fin ℓ) (x : Fin ℓ) :
    insert x (semiSet f o h γ t v) ⊆ semiSet f o h γ (t + 1) (Fin.snoc v x) := by
  rw [semiSet_snoc_eq]
  exact subset_addHeavy f o h γ _

private theorem semiState_fst_card_le {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) : ∀ (t : ℕ) (v : Fin t → Fin ℓ),
      #(semiState f o h γ t v).1 ≤ t
  | 0, _ => by simp [semiState]
  | t + 1, v => by
    simp only [semiState]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (semiState_fst_card_le f o h γ t _) 1)

private theorem semiSet_done {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) {h : ℕ} (hh : 0 < h) (γ : ℝ) : ∀ (t : ℕ) (v : Fin t → Fin ℓ),
      1 - γ ≤ biasProb f (semiSet f o h γ t v) o ∨
      ∀ i : Fin ℓ, influence i (fun x => signVal (biasFunc f (semiSet f o h γ t v) o x)) <
        (2 : ℝ) / h
  | 0, v => by
    have h0 : semiSet f o h γ 0 v = addHeavy f o h γ ∅ := by simp [semiSet, semiState]
    rw [h0]
    exact addHeavy_done f o hh γ ∅
  | t + 1, v => by
    rw [← Fin.snoc_init_self v, semiSet_snoc_eq]
    exact addHeavy_done f o hh γ _

/-- Every heavy element ever placed in `B_H` contributes at least `1 / h` to `biasProb`. -/
private theorem biasProb_semiState_snd_ge {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) {h : ℕ} (hh : 0 < h) (γ : ℝ) : ∀ (t : ℕ) (v : Fin t → Fin ℓ),
      biasProb f ∅ o + (#(semiState f o h γ t v).2 : ℝ) / h ≤
        biasProb f (semiSet f o h γ t v) o
  | 0, v => by
    have h1 := biasProb_addHeavyAux_ge f o hh γ ℓ ∅
    simpa [semiState, semiSet, addHeavy] using h1
  | t + 1, v => by
    rw [← Fin.snoc_init_self v]
    set v₀ := Fin.init v
    set x := v (Fin.last t)
    have hih := biasProb_semiState_snd_ge f o hh γ t v₀
    set B_R := (semiState f o h γ t v₀).1
    set B_H := (semiState f o h γ t v₀).2
    set B_R' := insert x B_R
    set S₀ := B_R' ∪ B_H
    set S' := addHeavy f o h γ S₀
    have hS0sub : S₀ ⊆ S' := subset_addHeavy f o h γ S₀
    have hcard_le : #(S' \ B_R') ≤ #B_H + #(S' \ S₀) := by
      have hsub : S' \ B_R' ⊆ B_H ∪ (S' \ S₀) := by
        intro a ha
        rw [mem_sdiff] at ha
        by_cases haH : a ∈ B_H
        · exact mem_union_left _ haH
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ha.1, by simp [S₀, ha.2, haH]⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hmono : biasProb f (semiSet f o h γ t v₀) o ≤ biasProb f S₀ o :=
      expect_biasFunc_mono f (union_subset_union_left (subset_insert x B_R)) o
    have hheavy : biasProb f S₀ o + (#(S' \ S₀) : ℝ) / h ≤ biasProb f S' o :=
      biasProb_addHeavyAux_ge f o hh γ ℓ S₀
    have hS'eq : semiSet f o h γ (t + 1) (Fin.snoc v₀ x) = S' := by
      rw [semiSet_snoc_eq]; simp [S', S₀, B_R', semiSet, B_R, B_H, insert_union]
    have hB_H'eq : (semiState f o h γ (t + 1) (Fin.snoc v₀ x)).2 = S' \ B_R' := by
      rw [semiState_snoc]
    rw [hS'eq, hB_H'eq]
    have hcast : (#(S' \ B_R') : ℝ) / h ≤ (#B_H : ℝ) / h + (#(S' \ S₀) : ℝ) / h := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg h)
    linarith

/-- Whenever `Pr[f = o] > 0`, `#B_H < h` (in particular `#B_H ≤ h`) along every trajectory. -/
private theorem semiState_snd_card_lt {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) {h : ℕ} (hh : 0 < h) (γ : ℝ) (hpos : 0 < biasProb f ∅ o)
    (t : ℕ) (v : Fin t → Fin ℓ) : #(semiState f o h γ t v).2 < h := by
  have h1 := biasProb_semiState_snd_ge f o hh γ t v
  have h2 := biasProb_le_one f (semiSet f o h γ t v) o
  have hlt : (#(semiState f o h γ t v).2 : ℝ) / h < 1 := by linarith
  have hlt' : (#(semiState f o h γ t v).2 : ℝ) < h := (div_lt_one (Nat.cast_pos.mpr hh)).mp hlt
  exact_mod_cast hlt'

/-- Transition kernel of the semi-random process: picks uniformly from `univ \ semiSet t v`
when nonempty, and falls back to `⟨0, hℓ⟩` once `semiSet t v = univ`. -/
noncomputable def semiRandomStep {ℓ : ℕ} (hℓ : 0 < ℓ) (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (t : ℕ) (v : Fin t → Fin ℓ) : PMF (Fin ℓ) :=
  if hne : (univ \ semiSet f o h γ t v).Nonempty then
    PMF.uniformOfFinset (univ \ semiSet f o h γ t v) hne
  else
    PMF.pure ⟨0, hℓ⟩

private def prefixVec {α : Type*} {r : ℕ} (k : ℕ) (hk : k ≤ r) (v : Fin r → α) : Fin k → α :=
  fun i => v ⟨i.1, i.isLt.trans_le hk⟩

private theorem logb_two_ge_three {h : ℕ} (hh8 : 8 ≤ h) : (3 : ℝ) ≤ Real.logb 2 (h : ℝ) := by
  have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ h := by norm_num; exact_mod_cast hh8
  calc (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    _ ≤ Real.logb 2 (h : ℝ) := Real.logb_le_logb_of_le one_lt_two (by positivity) h8

private theorem one_lt_logb_two_inv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (1 : ℝ) < Real.logb 2 (1 / δ) := by
  have h2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ < Real.logb 2 (1 / δ) := Real.logb_lt_logb one_lt_two two_pos h2

private theorem card_filter_lt_eq {ℓ r : ℕ} (hr : r ≤ ℓ) :
    #(univ.filter fun j : Fin ℓ => j.1 < r) = r := by
  have hbij : #(univ.filter fun j : Fin ℓ => j.1 < r) = Fintype.card (Fin r) := by
    refine Finset.card_bij (fun j hj => (⟨j.1, (mem_filter.mp hj).2⟩ : Fin r)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _; exact ⟨⟨j.1, j.isLt.trans_le hr⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩
  simpa using hbij

/-- Single-step observable `X_t` of the semi-random process. -/
private noncomputable def semiInc {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (t : ℕ) (v : Fin t → Fin ℓ) (x : Fin ℓ) : ℝ :=
  if biasProb f (semiSet f o h γ t v) o < 1 - γ then
    influence x (fun z => signVal (biasFunc f (semiSet f o h γ t v) o z))
  else 1

/-- Cumulative sum `Z_k = ∑_{j < k} X_j`. -/
private noncomputable def semiZ {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (k : ℕ) (v : Fin k → Fin ℓ) : ℝ :=
  ∑ j : Fin k, semiInc f o h γ j.1 (prefixVec j.1 j.isLt.le v) (v j)

private theorem semiZ_snoc {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) (k : ℕ) (v : Fin k → Fin ℓ) (x : Fin ℓ) :
    semiZ f o h γ (k + 1) (Fin.snoc v x) - semiZ f o h γ k v = semiInc f o h γ k v x := by
  have htake_snoc : ∀ {j : ℕ} (hj : j ≤ k),
      prefixVec j (Nat.le_succ_of_le hj) (Fin.snoc (α := fun _ => Fin ℓ) v x) =
        prefixVec j hj v := fun hj => by
    funext i
    change Fin.snoc (α := fun _ => Fin ℓ) v x (⟨i.1, i.isLt.trans_le hj⟩ : Fin k).castSucc = _
    rw [Fin.snoc_castSucc]
    rfl
  have htake_self : prefixVec k le_rfl v = v := funext fun _ => rfl
  simp only [semiZ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc,
    Fin.snoc_last]
  have hsum : ∑ j : Fin k,
      semiInc f o h γ j.1 (prefixVec j.1 (Nat.le_succ_of_le j.isLt.le) (Fin.snoc v x)) (v j) =
      ∑ j : Fin k, semiInc f o h γ j.1 (prefixVec j.1 j.isLt.le v) (v j) :=
    sum_congr rfl fun j _ => by rw [htake_snoc j.isLt.le]
  rw [hsum, htake_snoc le_rfl, htake_self]
  ring

/-- If `semiZ r v ≥ 2` and `biasProb f ∅ o ≥ γ > 0`, then `biasProb f (semiSet r v) o ≥ 1 - γ`. -/
private theorem semiSet_succeeds_of_semiZ_ge_two {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) {γ : ℝ} (hγ0 : 0 < γ)
    (hinit : γ ≤ biasProb f ∅ o) {r : ℕ} {v : Fin r → Fin ℓ}
    (hZ : 2 ≤ semiZ f o h γ r v) :
    1 - γ ≤ biasProb f (semiSet f o h γ r v) o := by
  by_contra hlt
  push Not at hlt
  have hsnoc_pref : ∀ k (hk : k + 1 ≤ r),
      prefixVec (k + 1) hk v = Fin.snoc (prefixVec k (Nat.le_of_succ_le hk) v) (v ⟨k, hk⟩) := by
    intro k hk; funext i; refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last, prefixVec]
    · intro j; simp [Fin.snoc_castSucc, prefixVec]
  have hsub : ∀ k (hk : k ≤ r),
      semiSet f o h γ k (prefixVec k hk v) ⊆ semiSet f o h γ r v := by
    intro k hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    induction d generalizing k with
    | zero =>
      have hk' : k = r := by omega
      subst hk'
      exact Subset.rfl
    | succ d ih =>
      have hk1 : k + 1 ≤ r := by omega
      have hstep : semiSet f o h γ k (prefixVec k hk v) ⊆
          semiSet f o h γ (k + 1) (prefixVec (k + 1) hk1 v) := by
        rw [hsnoc_pref k hk1]
        exact (subset_insert _ _).trans (semiSet_snoc_subset f o h γ k _ _)
      exact hstep.trans (ih (k + 1) hk1 (by omega))
  have htele : ∀ k (hk : k ≤ r),
      biasProb f ∅ o + semiZ f o h γ k (prefixVec k hk v) / 2 ≤
        biasProb f (semiSet f o h γ k (prefixVec k hk v)) o := by
    intro k hk
    induction k with
    | zero =>
      have h0 : semiSet f o h γ 0 (prefixVec 0 hk v) = addHeavy f o h γ ∅ := by
        simp [semiSet, semiState]
      rw [h0, semiZ, Fin.sum_univ_zero, zero_div, add_zero]
      exact expect_biasFunc_mono f (empty_subset _) o
    | succ k ih =>
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      have hlt_k : biasProb f (semiSet f o h γ k (prefixVec k hk' v)) o < 1 - γ :=
        (expect_biasFunc_mono f (hsub k hk') o).trans_lt hlt
      have hstep_prob :
          biasProb f (semiSet f o h γ k (prefixVec k hk' v)) o +
            semiInc f o h γ k (prefixVec k hk' v) (v ⟨k, hk⟩) / 2 ≤
          biasProb f (semiSet f o h γ (k + 1) (prefixVec (k + 1) hk v)) o := by
        rw [hsnoc_pref k hk, semiInc, ite_eq_left hlt_k]
        have hins := expect_biasFunc_insert f (semiSet f o h γ k (prefixVec k hk' v)) o (v ⟨k, hk⟩)
        change biasProb f (insert (v ⟨k, hk⟩) (semiSet f o h γ k (prefixVec k hk' v))) o =
          biasProb f (semiSet f o h γ k (prefixVec k hk' v)) o +
          influence (v ⟨k, hk⟩) _ / 2 at hins
        have hmono : biasProb f (insert (v ⟨k, hk⟩) (semiSet f o h γ k (prefixVec k hk' v))) o ≤
            biasProb f (semiSet f o h γ (k + 1) (Fin.snoc (prefixVec k hk' v) (v ⟨k, hk⟩))) o :=
          expect_biasFunc_mono f
            (semiSet_snoc_subset f o h γ k (prefixVec k hk' v) (v ⟨k, hk⟩)) o
        linarith
      have hZstep : semiZ f o h γ (k + 1) (prefixVec (k + 1) hk v) =
          semiZ f o h γ k (prefixVec k hk' v) +
            semiInc f o h γ k (prefixVec k hk' v) (v ⟨k, hk⟩) := by
        rw [hsnoc_pref k hk]; linarith [semiZ_snoc f o h γ k (prefixVec k hk' v) (v ⟨k, hk⟩)]
      rw [hZstep]
      linarith [ih hk']
  have hfinal := htele r le_rfl
  rw [show prefixVec r le_rfl v = v from funext fun _ => rfl] at hfinal
  linarith [biasProb_le_one f (semiSet f o h γ r v) o]

/-- **Success probability of the semi-random process** (`claim: process succeeds`,
`sections/family_corruption.tex:82-84`): for `0 < γ, δ < 1/2`, `8 ≤ h ≤ ℓ`, and
`r' = ⌊39 ℓ log₂(1/δ) / (γ log₂ h)⌋`, the process succeeds with probability `> 1 - δ`. -/
theorem semi_random_process_succeeds {ℓ h : ℕ} {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hh8 : 8 ≤ h) (hhℓ : h ≤ ℓ)
    (f : (Fin ℓ → Bool) → Bool) (o : Bool)
    (hf : γ ≤ 𝔼 z : Fin ℓ → Bool, if f z = o then (1 : ℝ) else 0) :
    let r' := Nat.floor (39 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 h))
    1 - δ ≤ ((seqProcess (semiRandomStep (by omega) f o h γ) r').toOuterMeasure
      {v : Fin r' → Fin ℓ | 1 - γ ≤ biasProb f (semiSet f o h γ r' v) o}).toReal := by
  intro r'
  have hℓpos : 0 < ℓ := by omega
  have hhpos : 0 < h := by omega
  have hinit : γ ≤ biasProb f ∅ o := by
    simpa [biasProb, expect_biasFunc_empty] using hf
  set μ : ℝ := γ * Real.log ((h : ℝ) / 2) / (3 * (ℓ : ℝ))
  have hh2 : (4 : ℝ) ≤ (h : ℝ) / 2 := by
    have : (8 : ℝ) ≤ h := by exact_mod_cast hh8
    linarith
  have hlogh2_pos : 0 < Real.log ((h : ℝ) / 2) := Real.log_pos (by linarith)
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ < 1 := by
    have hlog_le : Real.log ((h : ℝ) / 2) ≤ (h : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hhℓ' : (h : ℝ) ≤ ℓ := by exact_mod_cast hhℓ
    rw [show μ = γ * Real.log ((h : ℝ) / 2) / (3 * (ℓ : ℝ)) from rfl,
      div_lt_one (by positivity)]
    nlinarith
  have hrange : ∀ k, k < r' → ∀ v ∈ (seqProcess (semiRandomStep hℓpos f o h γ) k).support,
      ∀ x ∈ (semiRandomStep hℓpos f o h γ k v).support,
        semiZ f o h γ (k + 1) (Fin.snoc v x) - semiZ f o h γ k v ∈ Set.Icc (0 : ℝ) 1 := by
    intro k _ v _ x _
    rw [semiZ_snoc]
    dsimp only [semiInc]
    split_ifs
    · exact ⟨influence_nonneg x _, influence_signVal_le_one _ x⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hdrift : ∀ k, k < r' → ∀ v ∈ (seqProcess (semiRandomStep hℓpos f o h γ) k).support,
      μ ≤ ∑' x : Fin ℓ,
        ((semiRandomStep hℓpos f o h γ k v) x).toReal *
          (semiZ f o h γ (k + 1) (Fin.snoc v x) - semiZ f o h γ k v) := by
    intro k _ v _
    simp_rw [semiZ_snoc, tsum_fintype]
    set S := semiSet f o h γ k v
    by_cases hlt : biasProb f S o < 1 - γ
    · have hne : (univ \ S).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
        have hSuniv : S = univ := subset_antisymm (subset_univ S) hempty
        have h1 : biasProb f S o = 1 := by
          rw [hSuniv]; exact expect_biasFunc_univ f o (hγ0.trans_le hf)
        linarith
      have hlow : γ ≤ biasProb f S o := hinit.trans (expect_biasFunc_mono f (empty_subset S) o)
      have hmaxinf : ∀ i : Fin ℓ,
          influence i (fun z => signVal (biasFunc f S o z)) ≤ (2 : ℝ) / h := by
        rcases semiSet_done f o hhpos γ k v with hge | hlt_i
        · exfalso; linarith
        · intro i; exact (hlt_i i).le
      have htot := totalInfluence_ge_of_influence_le (biasFunc f S o) hγ0 hγ1
        (by positivity : (0 : ℝ) < 2 / h)
        (by rw [div_lt_one (Nat.cast_pos.mpr hhpos)]; exact_mod_cast (by omega : 2 < h))
        hlow hlt.le hmaxinf
      rw [one_div_div] at htot
      have hsum_sdiff :
          ∑ x ∈ univ \ S, influence x (fun z => signVal (biasFunc f S o z)) =
            totalInfluence (fun z => signVal (biasFunc f S o z)) := by
        rw [totalInfluence, ← sum_sdiff (subset_univ S)]
        have hzero : ∑ x ∈ S, influence x (fun z => signVal (biasFunc f S o z)) = 0 :=
          sum_eq_zero fun x hx => influence_biasFunc_of_mem f hx o
        linarith
      have hstep_eq :
          ∑ x : Fin ℓ, ((semiRandomStep hℓpos f o h γ k v) x).toReal * semiInc f o h γ k v x =
            (∑ x ∈ univ \ S, influence x (fun z => signVal (biasFunc f S o z))) /
              (#(univ \ S) : ℝ) := by
        classical
        have hS : semiSet f o h γ k v = S := rfl
        simp only [semiRandomStep, semiInc, hS, hne, ↓reduceDIte, hlt, ↓reduceIte,
          PMF.uniformOfFinset_apply, div_eq_inv_mul, mul_sum]
        rw [← sum_subset (subset_univ (univ \ S)) fun x _ hx => by simp [hx]]
        refine sum_congr rfl fun x hx => ?_
        simp [hx]
      rw [hstep_eq, hsum_sdiff]
      have hcard_pos : (0 : ℝ) < #(univ \ S) := Nat.cast_pos.mpr hne.card_pos
      have hcard_le : (#(univ \ S) : ℝ) ≤ ℓ := by
        exact_mod_cast (card_le_univ (univ \ S)).trans_eq (Fintype.card_fin ℓ)
      calc μ = γ * Real.log ((h : ℝ) / 2) / 3 / (ℓ : ℝ) := by dsimp [μ]; ring
        _ ≤ totalInfluence (fun z => signVal (biasFunc f S o z)) / (ℓ : ℝ) :=
            div_le_div_of_nonneg_right htot (Nat.cast_nonneg ℓ)
        _ ≤ totalInfluence (fun z => signVal (biasFunc f S o z)) / (#(univ \ S) : ℝ) :=
            div_le_div_of_nonneg_left (totalInfluence_nonneg _) hcard_pos hcard_le
    · have h1 : ∀ x : Fin ℓ, semiInc f o h γ k v x = 1 := fun x =>
        ite_eq_right (show ¬biasProb f (semiSet f o h γ k v) o < 1 - γ from hlt)
      simp_rw [h1, mul_one, sum_toReal]
      exact hμ1.le
  have haz := azuma_rsz (semiRandomStep hℓpos f o h γ) (semiZ f o h γ) hμ0
    (by norm_num : (0 : ℝ) < 1 / 2) r'
    (by simp [semiZ]) hrange hdrift
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogh_ge : (3 : ℝ) ≤ Real.logb 2 (h : ℝ) := logb_two_ge_three hh8
  have hlogδ_gt : (1 : ℝ) < Real.logb 2 (1 / δ) := one_lt_logb_two_inv hδ0 hδ1
  have hlogh2_ratio : (2 / 3 : ℝ) * Real.logb 2 (h : ℝ) ≤ Real.logb 2 ((h : ℝ) / 2) := by
    rw [Real.logb_div (Nat.cast_ne_zero.mpr hhpos.ne') two_ne_zero,
      Real.logb_self_eq_one one_lt_two]
    linarith
  set Q : ℝ := (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 (h : ℝ))
  have hQ_ge : 5 ≤ Q := by
    have hlogh_le_h : Real.logb 2 (h : ℝ) ≤ (3 / 8 : ℝ) * (h : ℝ) := by
      have h8pos : (0 : ℝ) < (h : ℝ) / 8 := by positivity
      have h1 := Real.log_le_sub_one_of_pos h8pos
      rw [Real.log_div (Nat.cast_ne_zero.mpr hhpos.ne') (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h1
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have h2lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hh8' : (8 : ℝ) ≤ h := by exact_mod_cast hh8
      push_cast at h1
      nlinarith
    have hhℓ' : (h : ℝ) ≤ ℓ := by exact_mod_cast hhℓ
    rw [show Q = (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 (h : ℝ)) from rfl,
      le_div_iff₀ (mul_pos hγ0 (by linarith))]
    nlinarith
  have hr'_ge : 38 * Q ≤ (r' : ℝ) := by
    have heq : 39 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 h) = 39 * Q := by
      dsimp [Q]; ring
    have hfl := Nat.sub_one_lt_floor (39 * Q)
    have hr'_eq : (r' : ℝ) = (Nat.floor (39 * Q) : ℝ) := by dsimp [r']; rw [heq]
    linarith
  have hrμ_ge : 8.2 * Real.log (1 / δ) ≤ (r' : ℝ) * μ := by
    have hlogb_eq : Real.log ((h : ℝ) / 2) = Real.logb 2 ((h : ℝ) / 2) * Real.log 2 :=
      (div_mul_cancel₀ _ hlog2_pos.ne').symm
    have hlogδ_eq : Real.log (1 / δ) = Real.logb 2 (1 / δ) * Real.log 2 :=
      (div_mul_cancel₀ _ hlog2_pos.ne').symm
    have hcalc :
        (38 * Q) * (γ * ((2 / 3) * Real.logb 2 (h : ℝ) * Real.log 2) / (3 * (ℓ : ℝ))) =
          (76 / 9 : ℝ) * Real.log (1 / δ) := by
      rw [hlogδ_eq]
      have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓpos.ne'
      have hloghne : Real.logb 2 (h : ℝ) ≠ 0 := by linarith
      dsimp [Q]
      field_simp [hγ0.ne', hℓne, hloghne]
      ring
    have hμ_ge : γ * ((2 / 3) * Real.logb 2 (h : ℝ) * Real.log 2) / (3 * (ℓ : ℝ)) ≤ μ := by
      dsimp only [μ]
      rw [hlogb_eq]
      gcongr
    have h1 : (76 / 9 : ℝ) * Real.log (1 / δ) ≤ (r' : ℝ) * μ := by
      rw [← hcalc]
      exact mul_le_mul hr'_ge hμ_ge (by positivity) (Nat.cast_nonneg r')
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [one_div]; exact (one_lt_inv₀ hδ0 |>.mpr (by linarith)).le)
    nlinarith
  have hlogδ_lo : (0.69 : ℝ) < Real.log (1 / δ) := by
    have h2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have := Real.log_lt_log two_pos h2
    linarith [Real.log_two_gt_d9]
  have hthresh : (2 : ℝ) ≤ (1 - 1 / 2) * (r' : ℝ) * μ := by nlinarith
  have hexp_le_δ : Real.exp (-((1 / 2 : ℝ) ^ 2 * μ * (r' : ℝ) / 2)) ≤ δ := by
    have hle : -((1 / 2 : ℝ) ^ 2 * μ * (r' : ℝ) / 2) ≤ -Real.log (1 / δ) := by nlinarith
    calc Real.exp (-((1 / 2 : ℝ) ^ 2 * μ * (r' : ℝ) / 2))
        ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr hle
      _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  set p := seqProcess (semiRandomStep hℓpos f o h γ) r'
  set Succ := {v : Fin r' → Fin ℓ | 1 - γ ≤ biasProb f (semiSet f o h γ r' v) o}
  have hsub_fail : Succᶜ ⊆ {v : Fin r' → Fin ℓ | semiZ f o h γ r' v < (1 - 1 / 2) * r' * μ} := by
    intro v hv
    by_contra hge
    change ¬semiZ f o h γ r' v < (1 - 1 / 2) * r' * μ at hge
    push Not at hge
    exact hv (semiSet_succeeds_of_semiZ_ge_two f o h hγ0 hinit (hthresh.trans hge))
  have hfail_le : (p.toOuterMeasure Succᶜ).toReal ≤ δ :=
    (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub_fail)).trans
      (haz.le.trans hexp_le_δ)
  have hcompl := toOuterMeasure_toReal_add_compl p Succ
  change 1 - δ ≤ (p.toOuterMeasure Succ).toReal
  linarith

/-! ### Exact permutation coupling for the semi-random process -/

/-- Next element picked by running the semi-random process deterministically along a permutation
`σ : Equiv.Perm (Fin ℓ)`. -/
private noncomputable def permNext {ℓ : ℕ} (hℓ : 0 < ℓ)
    (S : Finset (Fin ℓ)) (σ : Equiv.Perm (Fin ℓ)) : Fin ℓ :=
  let cand := univ.filter fun j : Fin ℓ => σ j ∉ S
  if hne : cand.Nonempty then σ (cand.min' hne) else ⟨0, hℓ⟩

/-- Trajectory of length `t` produced by running the semi-random process along `σ`. -/
private noncomputable def permTraj {ℓ : ℕ} (hℓ : 0 < ℓ) (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) : ∀ t : ℕ, Equiv.Perm (Fin ℓ) → (Fin t → Fin ℓ)
  | 0, _ => Fin.elim0
  | t + 1, σ =>
    let v := permTraj hℓ f o h γ t σ
    Fin.snoc v (permNext hℓ (semiSet f o h γ t v) σ)

/-- Swapping two elements `x, y ∉ S` leaves the index set `{j | σ j ∉ S}` invariant and applies
`Equiv.swap x y` to `permNext`. -/
private theorem permNext_swap_mul {ℓ : ℕ} (hℓ : 0 < ℓ) {S : Finset (Fin ℓ)} {x y : Fin ℓ}
    (hx : x ∉ S) (hy : y ∉ S) (σ : Equiv.Perm (Fin ℓ)) :
    permNext hℓ S (Equiv.swap x y * σ) = Equiv.swap x y (permNext hℓ S σ) := by
  classical
  have hmem (a : Fin ℓ) : Equiv.swap x y a ∉ S ↔ a ∉ S := by
    by_cases hax : a = x
    · subst hax; simp [hx, hy]
    · by_cases hay : a = y
      · subst hay; simp [hx, hy]
      · rw [Equiv.swap_apply_of_ne_of_ne hax hay]
  have hfilt : (univ.filter fun j : Fin ℓ => (Equiv.swap x y * σ) j ∉ S) =
      univ.filter fun j : Fin ℓ => σ j ∉ S := by
    ext j; simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply, hmem]
  simp only [permNext, hfilt]
  split_ifs with hne
  · rfl
  · exfalso
    have hall : ∀ j : Fin ℓ, σ j ∈ S := fun j => by
      by_contra hnot; exact hne ⟨j, mem_filter.mpr ⟨mem_univ j, hnot⟩⟩
    exact hx (by simpa using hall (σ.symm x))

/-- Swapping two elements `x, y ∉ semiSet t v` preserves the fiber `{σ | permTraj t σ = v}`. -/
private theorem permTraj_swap_mul_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) : ∀ (t : ℕ) (v : Fin t → Fin ℓ) {x y : Fin ℓ},
      x ∉ semiSet f o h γ t v → y ∉ semiSet f o h γ t v →
      ∀ σ : Equiv.Perm (Fin ℓ), permTraj hℓ f o h γ t σ = v →
        permTraj hℓ f o h γ t (Equiv.swap x y * σ) = v
  | 0, v, _, _, _, _, σ, _ => Subsingleton.elim _ v
  | t + 1, v, x, y, hx, hy, σ, hσ => by
    rw [← Fin.snoc_init_self v] at hx hy hσ ⊢
    set v₀ := Fin.init v
    set a := v (Fin.last t)
    have hsub := semiSet_snoc_subset f o h γ t v₀ a
    have ha_in : a ∈ semiSet f o h γ (t + 1) (Fin.snoc v₀ a) := hsub (mem_insert_self a _)
    have hS0_sub : semiSet f o h γ t v₀ ⊆ semiSet f o h γ (t + 1) (Fin.snoc v₀ a) :=
      (subset_insert a _).trans hsub
    have hx0 : x ∉ semiSet f o h γ t v₀ := fun h => hx (hS0_sub h)
    have hy0 : y ∉ semiSet f o h γ t v₀ := fun h => hy (hS0_sub h)
    have hσ0 : permTraj hℓ f o h γ t σ = v₀ := by
      have := congrArg Fin.init hσ
      simpa [permTraj, Fin.init_snoc] using this
    have hnext : permNext hℓ (semiSet f o h γ t v₀) σ = a := by
      have := congrFun hσ (Fin.last t)
      simpa [permTraj, hσ0, Fin.snoc_last] using this
    have hih := permTraj_swap_mul_eq hℓ f o h γ t v₀ hx0 hy0 σ hσ0
    have hax : a ≠ x := fun h => hx (h ▸ ha_in)
    have hay : a ≠ y := fun h => hy (h ▸ ha_in)
    simp only [permTraj, hih, permNext_swap_mul hℓ hx0 hy0 σ, hnext,
      Equiv.swap_apply_of_ne_of_ne hax hay]

/-- Pushing `uniformOfFintype (Equiv.Perm (Fin ℓ))` through `permTraj t` recovers
`seqProcess (semiRandomStep ...) t` identically! -/
private theorem map_permTraj_eq_seqProcess {ℓ : ℕ} (hℓ : 0 < ℓ) (f : (Fin ℓ → Bool) → Bool)
    (o : Bool) (h : ℕ) (γ : ℝ) : ∀ t : ℕ,
      (PMF.uniformOfFintype (Equiv.Perm (Fin ℓ))).map (permTraj hℓ f o h γ t) =
        seqProcess (semiRandomStep hℓ f o h γ) t
  | 0 => by
    ext v
    have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
    subst hv
    simp [seqProcess, permTraj, PMF.map_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  | t + 1 => by
    classical
    have ih := map_permTraj_eq_seqProcess hℓ f o h γ t
    ext v
    rw [← Fin.snoc_init_self v]
    set v₀ := Fin.init v
    set a := v (Fin.last t)
    have hRHS : seqProcess (semiRandomStep hℓ f o h γ) (t + 1) (Fin.snoc v₀ a) =
        seqProcess (semiRandomStep hℓ f o h γ) t v₀ * semiRandomStep hℓ f o h γ t v₀ a := by
      rw [seqProcess, PMF.bind_apply, tsum_eq_single v₀ fun u hu => ?_, PMF.map_apply,
        tsum_eq_single a fun b hb => ?_]
      · simp
      · exact ite_eq_right fun heq =>
          hb (Fin.snoc_right_injective (α := fun _ => Fin ℓ) v₀ heq.symm)
      · refine mul_eq_zero_of_right _ ?_
        rw [PMF.map_apply, tsum_fintype]
        exact sum_eq_zero fun b _ => ite_eq_right fun heq =>
          hu (by simpa [Fin.init_snoc] using (congrArg Fin.init heq).symm)
    rw [hRHS, ← ih]
    set S := semiSet f o h γ t v₀
    let E₀ : Finset (Equiv.Perm (Fin ℓ)) := univ.filter fun σ => permTraj hℓ f o h γ t σ = v₀
    let Ea : Finset (Equiv.Perm (Fin ℓ)) :=
      univ.filter fun σ => permTraj hℓ f o h γ (t + 1) σ = Fin.snoc v₀ a
    have hLHS_eq :
        ((PMF.uniformOfFintype (Equiv.Perm (Fin ℓ))).map (permTraj hℓ f o h γ (t + 1)))
          (Fin.snoc v₀ a) = (#Ea : ℝ≥0∞) / (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ≥0∞) := by
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Ea, div_eq_mul_inv]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 3
      ext σ; simp [eq_comm]
    have hE0_eq :
        ((PMF.uniformOfFintype (Equiv.Perm (Fin ℓ))).map (permTraj hℓ f o h γ t)) v₀ =
          (#E₀ : ℝ≥0∞) / (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ≥0∞) := by
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, E₀, div_eq_mul_inv]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 3
      ext σ; simp [eq_comm]
    rw [hLHS_eq, hE0_eq]
    have hEa_eq : Ea = E₀.filter fun σ => permNext hℓ S σ = a := by
      ext σ
      dsimp only [Ea, E₀]
      rw [mem_filter, mem_filter, mem_filter]
      simp only [mem_univ, true_and, permTraj, S]
      constructor
      · intro heq
        have h1 : permTraj hℓ f o h γ t σ = v₀ := by
          simpa [Fin.init_snoc] using congrArg Fin.init heq
        exact ⟨h1, by simpa [h1, Fin.snoc_last] using congrFun heq (Fin.last t)⟩
      · rintro ⟨h1, h2⟩; simp [h1, h2]
    dsimp only [semiRandomStep]
    split_ifs with hne
    · set U := univ \ S
      have hU : univ \ semiSet f o h γ t v₀ = U := rfl
      have hnext_mem : ∀ σ ∈ E₀, permNext hℓ S σ ∈ U := by
        intro σ _
        obtain ⟨u, hu⟩ := hne
        have hcand : (univ.filter fun j : Fin ℓ => σ j ∉ S).Nonempty :=
          ⟨σ.symm u, mem_filter.mpr ⟨mem_univ _, by simpa [U] using hu⟩⟩
        simp only [permNext, hcand, ↓reduceDIte, U, mem_sdiff, mem_univ, true_and]
        exact (mem_filter.mp (min'_mem _ hcand)).2
      by_cases haU : a ∈ U
      · have hfiber_eq : ∀ b ∈ U, #(E₀.filter fun σ => permNext hℓ S σ = b) = #Ea := by
          intro b hbU
          rw [hEa_eq]
          have haS : a ∉ S := (mem_sdiff.mp haU).2
          have hbS : b ∉ S := (mem_sdiff.mp hbU).2
          refine Finset.card_bij (fun σ _ => Equiv.swap a b * σ) ?_
            (fun _ _ _ _ h => mul_left_cancel h) ?_
          · intro σ hσ
            obtain ⟨hσ0, hσb⟩ := mem_filter.mp hσ
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
              permTraj_swap_mul_eq hℓ f o h γ t v₀ haS hbS σ (mem_filter.mp hσ0).2⟩, ?_⟩
            rw [permNext_swap_mul hℓ haS hbS σ, hσb, Equiv.swap_apply_right]
          · intro σ hσ
            obtain ⟨hσ0, hσa⟩ := mem_filter.mp hσ
            refine ⟨Equiv.swap a b * σ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
              permTraj_swap_mul_eq hℓ f o h γ t v₀ haS hbS σ (mem_filter.mp hσ0).2⟩, ?_⟩,
              by simp [← mul_assoc]⟩
            rw [permNext_swap_mul hℓ haS hbS σ, hσa, Equiv.swap_apply_left]
        have hsum_card : #U * #Ea = #E₀ := by
          have hpart := Finset.card_eq_sum_card_fiberwise (f := permNext hℓ S)
            (s := E₀) (t := U) fun σ hσ => hnext_mem σ hσ
          rw [hpart, sum_congr rfl fun b hb => hfiber_eq b hb, sum_const, smul_eq_mul]
        have hUpos : (#U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
        have hUtop : (#U : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        simp only [hU, PMF.uniformOfFinset_apply, haU, ↓reduceIte]
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, ← hsum_card, Nat.cast_mul,
          mul_comm (#U : ℝ≥0∞) (#Ea : ℝ≥0∞), mul_assoc (#Ea : ℝ≥0∞),
          ENNReal.mul_inv_cancel hUpos hUtop, mul_one]
      · have hEa_empty : Ea = ∅ := by
          rw [hEa_eq, filter_eq_empty_iff]
          intro σ hσ heq
          exact haU (heq ▸ hnext_mem σ hσ)
        simp [hU, PMF.uniformOfFinset_apply, haU, hEa_empty]
    · have hnext0 : ∀ σ : Equiv.Perm (Fin ℓ), permNext hℓ S σ = ⟨0, hℓ⟩ := by
        intro σ
        have hcand : ¬(univ.filter fun j : Fin ℓ => σ j ∉ S).Nonempty := by
          rintro ⟨j, hj⟩
          exact hne ⟨σ j, mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩⟩
        simp [permNext, hcand]
      by_cases ha0 : a = ⟨0, hℓ⟩
      · have hEa_E0 : Ea = E₀ := by rw [hEa_eq, ha0]; ext σ; simp [hnext0]
        simp [PMF.pure_apply, ha0, hEa_E0]
      · have hEa_empty : Ea = ∅ := by
          rw [hEa_eq, filter_eq_empty_iff]; intro σ _ heq; exact ha0 (heq.symm.trans (hnext0 σ))
        simp [PMF.pure_apply, ha0, hEa_empty]

/-- All `r`-element subsets of `Fin ℓ` occur equally often as the image of `{0, …, r - 1}` under a
uniformly random permutation `σ : Equiv.Perm (Fin ℓ)`. -/
private theorem perm_prefix_image_uniform {ℓ r : ℕ} (hr : r ≤ ℓ)
    (P : Finset (Fin ℓ) → Prop) [DecidablePred P] :
    (𝔼 σ : Equiv.Perm (Fin ℓ),
      if P ((univ.filter fun j : Fin ℓ => j.1 < r).image σ) then (1 : ℝ) else 0) =
      (∑ R ∈ powersetCard r (univ : Finset (Fin ℓ)), if P R then (1 : ℝ) else 0) /
        (#(powersetCard r (univ : Finset (Fin ℓ))) : ℝ) := by
  classical
  let initSet : Finset (Fin ℓ) := univ.filter fun j : Fin ℓ => j.1 < r
  have hinit_card : #initSet = r := card_filter_lt_eq hr
  let img (σ : Equiv.Perm (Fin ℓ)) : Finset (Fin ℓ) := initSet.image σ
  have himg_mem (σ : Equiv.Perm (Fin ℓ)) : img σ ∈ powersetCard r (univ : Finset (Fin ℓ)) :=
    mem_powersetCard.mpr ⟨subset_univ _, (card_image_of_injective _ σ.injective).trans hinit_card⟩
  have hfiber_const : ∀ R₁ ∈ powersetCard r (univ : Finset (Fin ℓ)),
      ∀ R₂ ∈ powersetCard r (univ : Finset (Fin ℓ)),
        #(univ.filter fun σ : Equiv.Perm (Fin ℓ) => img σ = R₁) =
          #(univ.filter fun σ : Equiv.Perm (Fin ℓ) => img σ = R₂) := by
    intro R₁ hR₁ R₂ hR₂
    have hc1 : #R₁ = r := (mem_powersetCard.mp hR₁).2
    have hc2 : #R₂ = r := (mem_powersetCard.mp hR₂).2
    have hcc1 : #R₁ᶜ = ℓ - r := by rw [card_compl, Fintype.card_fin, hc1]
    have hcc2 : #R₂ᶜ = ℓ - r := by rw [card_compl, Fintype.card_fin, hc2]
    let e₁ : ↥R₁ ≃ ↥R₂ := Fintype.equivOfCardEq (by simp [hc1, hc2])
    let e₂ : ↥R₁ᶜ ≃ ↥R₂ᶜ :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcc1, hcc2])
    let τ : Equiv.Perm (Fin ℓ) :=
      { toFun := fun x => if h : x ∈ R₁ then (e₁ ⟨x, h⟩).1 else (e₂ ⟨x, mem_compl.mpr h⟩).1
        invFun := fun y =>
          if h : y ∈ R₂ then (e₁.symm ⟨y, h⟩).1 else (e₂.symm ⟨y, mem_compl.mpr h⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ R₁
          · simp only [hx, ↓reduceDIte, (e₁ ⟨x, hx⟩).2]
            exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
          · have hnot : (e₂ ⟨x, mem_compl.mpr hx⟩).1 ∉ R₂ :=
              mem_compl.mp (e₂ ⟨x, mem_compl.mpr hx⟩).2
            simp only [hx, ↓reduceDIte, hnot]
            exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, mem_compl.mpr hx⟩)
        right_inv := fun y => by
          by_cases hy : y ∈ R₂
          · simp only [hy, ↓reduceDIte, (e₁.symm ⟨y, hy⟩).2]
            exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
          · have hnot : (e₂.symm ⟨y, mem_compl.mpr hy⟩).1 ∉ R₁ :=
              mem_compl.mp (e₂.symm ⟨y, mem_compl.mpr hy⟩).2
            simp only [hy, ↓reduceDIte, hnot]
            exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, mem_compl.mpr hy⟩) }
    have hτR : R₁.image τ = R₂ := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; simp [τ, hx, (e₁ ⟨x, hx⟩).2]
      · intro hy
        refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
        simp [τ, (e₁.symm ⟨y, hy⟩).2]
    refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
    · intro σ hσ
      have himg : img σ = R₁ := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change initSet.image (τ ∘ σ) = R₂
      rw [← Finset.image_image]
      change (img σ).image τ = R₂
      rw [himg, hτR]
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      have himg : img σ = R₂ := (mem_filter.mp hσ).2
      refine ⟨τ⁻¹ * σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [← mul_assoc]⟩
      change initSet.image (τ.symm ∘ σ) = R₁
      rw [← Finset.image_image]
      change (img σ).image τ.symm = R₁
      rw [himg, ← hτR, Finset.image_image]
      simp
  have hpow_ne : (powersetCard r (univ : Finset (Fin ℓ))).Nonempty :=
    ⟨initSet, mem_powersetCard.mpr ⟨subset_univ _, hinit_card⟩⟩
  set c := #(univ.filter fun σ : Equiv.Perm (Fin ℓ) => img σ = initSet)
  have hfib (R : Finset (Fin ℓ)) (hR : R ∈ powersetCard r (univ : Finset (Fin ℓ))) :
      #(univ.filter fun σ : Equiv.Perm (Fin ℓ) => img σ = R) = c :=
    hfiber_const R hR initSet (mem_powersetCard.mpr ⟨subset_univ _, hinit_card⟩)
  have htot : Fintype.card (Equiv.Perm (Fin ℓ)) =
      #(powersetCard r (univ : Finset (Fin ℓ))) * c := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := img) (s := univ)
      (t := powersetCard r (univ : Finset (Fin ℓ))) fun σ _ => himg_mem σ
    rw [card_univ] at hpart
    rw [hpart, sum_congr rfl fun R hR => hfib R hR, sum_const, smul_eq_mul]
  have hsum_num : (∑ σ : Equiv.Perm (Fin ℓ), if P (img σ) then (1 : ℝ) else 0) =
      (c : ℝ) * ∑ R ∈ powersetCard r (univ : Finset (Fin ℓ)), if P R then (1 : ℝ) else 0 := by
    rw [← sum_fiberwise_of_maps_to (g := img) (t := powersetCard r (univ : Finset (Fin ℓ)))
      fun σ _ => himg_mem σ, mul_sum]
    refine sum_congr rfl fun R hR => ?_
    have hcongr : ∑ σ ∈ univ.filter (fun σ => img σ = R), (if P (img σ) then (1 : ℝ) else 0) =
        ∑ _σ ∈ univ.filter (fun σ => img σ = R), (if P R then (1 : ℝ) else 0) :=
      sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
    rw [hcongr, sum_const, hfib R hR, nsmul_eq_mul]
  rw [expect_eq_sum_div_card, card_univ, hsum_num, htot, Nat.cast_mul]
  have hc_pos : (0 : ℝ) < c := by
    have : 0 < Fintype.card (Equiv.Perm (Fin ℓ)) := Fintype.card_pos
    rw [htot] at this
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left this)
  rw [mul_comm (#(powersetCard r (univ : Finset (Fin ℓ))) : ℝ) (c : ℝ),
    mul_div_mul_left _ _ hc_pos.ne']

/-- **Main biasing lemma for a single function** (`lem: most random set with small heavy set
corrupts f`, `sections/family_corruption.tex:23-27`): for `0 < γ, δ < 1/2`, `8 ≤ h ≤ ℓ`,
`h * log₂(h/2) < 40 * ℓ / γ`, and `f : (Fin ℓ → Bool) → Bool` with `Pr[f = o] ≥ γ`, setting
`r = min ℓ ⌊100 ℓ log₂(1/δ) / (γ log₂ h)⌋`, at least `(1 - δ)` fraction of `r`-subsets
`B_R ⊆ Fin ℓ` admit a heavy set `B_H` of size at most `h` such that `B_R ∪ B_H` can
`(1 - γ)`-bias `f` towards `o`. -/
theorem most_random_set_with_small_heavy_set_corrupts {ℓ h : ℕ} {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hh8 : 8 ≤ h) (hhℓ : h ≤ ℓ)
    (hh_bound : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) < 40 * (ℓ : ℝ) / γ)
    (f : (Fin ℓ → Bool) → Bool) (o : Bool)
    (hf : γ ≤ 𝔼 z : Fin ℓ → Bool, if f z = o then (1 : ℝ) else 0) :
    let r := min ℓ (Nat.floor (100 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 h)))
    1 - δ ≤
      (∑ B_R ∈ powersetCard r (univ : Finset (Fin ℓ)),
        Set.indicator
          {B_R | ∃ B_H : Finset (Fin ℓ), #B_H ≤ h ∧ CanBiasBool f (B_R ∪ B_H) o (1 - γ)}
          (fun _ => (1 : ℝ)) B_R) /
      (#(powersetCard r (univ : Finset (Fin ℓ))) : ℝ) := by
  classical
  intro r
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hℓpos : 0 < ℓ := by omega
  have hhpos : 0 < h := by omega
  by_cases hrℓ : ℓ ≤ Nat.floor (100 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 h))
  · have hr_eq : r = ℓ := min_eq_left hrℓ
    have hpow : powersetCard r (univ : Finset (Fin ℓ)) = {univ} := by
      ext R
      simp only [mem_powersetCard, subset_univ, true_and, mem_singleton, hr_eq]
      exact ⟨fun hcard => eq_univ_of_card R (by simpa using hcard), fun hR => by simp [hR]⟩
    rw [hpow, sum_singleton, card_singleton, Nat.cast_one, div_one]
    have hex : ∃ B_H : Finset (Fin ℓ), #B_H ≤ h ∧ CanBiasBool f (univ ∪ B_H) o (1 - γ) := by
      refine ⟨∅, by simp, (canBiasBool_iff_expect_biasFunc _ _ _ _).mpr ?_⟩
      rw [union_empty, expect_biasFunc_univ f o (hγ0.trans_le hf)]
      linarith
    rw [ite_eq_left hex]
    linarith
  · push Not at hrℓ
    have hr_eq : r = Nat.floor (100 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 h)) :=
      min_eq_right hrℓ.le
    set r' := Nat.floor (39 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 h))
    have hlogh_ge : (3 : ℝ) ≤ Real.logb 2 (h : ℝ) := logb_two_ge_three hh8
    have hlogδ_gt : (1 : ℝ) < Real.logb 2 (1 / δ) := one_lt_logb_two_inv hδ0 hδ1
    have hlogh2_ratio : (2 / 3 : ℝ) * Real.logb 2 (h : ℝ) ≤ Real.logb 2 ((h : ℝ) / 2) := by
      rw [Real.logb_div (Nat.cast_ne_zero.mpr hhpos.ne') two_ne_zero,
        Real.logb_self_eq_one one_lt_two]
      linarith
    have hh_le_60 :
        (h : ℝ) ≤ 60 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 (h : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hγ0 (by linarith))]
      have h1 : (h : ℝ) * ((2 / 3) * Real.logb 2 (h : ℝ)) < 40 * (ℓ : ℝ) / γ :=
        (mul_le_mul_of_nonneg_left hlogh2_ratio (Nat.cast_nonneg h)).trans_lt hh_bound
      have h2 : (h : ℝ) * (γ * Real.logb 2 (h : ℝ)) < 60 * (ℓ : ℝ) := by
        rw [lt_div_iff₀ hγ0] at h1; linarith
      nlinarith [show (0 : ℝ) < 60 * (ℓ : ℝ) by positivity]
    have hr'h_le_r : r' + h ≤ r := by
      rw [hr_eq]
      refine Nat.le_floor ?_
      have hr'_le :
          (r' : ℝ) ≤ 39 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 (h : ℝ)) :=
        Nat.floor_le (by positivity)
      rw [Nat.cast_add]
      have hsum_frac :
          39 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 (h : ℝ)) +
          60 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 (h : ℝ)) ≤
          100 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 (h : ℝ)) := by
        rw [← add_div]
        gcongr
        nlinarith [show (0 : ℝ) < (ℓ : ℝ) * Real.logb 2 (1 / δ) by positivity]
      linarith
    let initSet : Finset (Fin ℓ) := univ.filter fun j : Fin ℓ => j.1 < r
    have hBR_sub : ∀ (t : ℕ), t ≤ r' → ∀ σ : Equiv.Perm (Fin ℓ),
        (semiState f o h γ t (permTraj hℓpos f o h γ t σ)).1 ⊆ initSet.image σ := by
      intro t ht σ
      induction t with
      | zero => simp [semiState]
      | succ t ih =>
        have ht' : t ≤ r' := Nat.le_of_succ_le ht
        have hih := ih ht'
        simp only [permTraj, semiState_snoc]
        refine insert_subset ?_ hih
        set v := permTraj hℓpos f o h γ t σ
        set S := semiSet f o h γ t v
        have hScard : #S < r := by
          have h1 : #(semiState f o h γ t v).1 ≤ t := semiState_fst_card_le f o h γ t v
          have h2 : #(semiState f o h γ t v).2 < h :=
            semiState_snd_card_lt f o hhpos γ
              (by simpa [biasProb, expect_biasFunc_empty] using hγ0.trans_le hf) t v
          have h3 : #S ≤ #(semiState f o h γ t v).1 + #(semiState f o h γ t v).2 :=
            card_union_le _ _
          omega
        have hcand : (univ.filter fun j : Fin ℓ => σ j ∉ S).Nonempty := by
          by_contra hempty
          rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hempty
          have hall : univ.image σ ⊆ S := by
            intro x hx
            obtain ⟨j, -, rfl⟩ := mem_image.mp hx
            exact not_not.mp (hempty (mem_univ j))
          have hcard_u : ℓ ≤ #S := by
            have := card_le_card hall
            rwa [card_image_of_injective _ σ.injective, card_univ, Fintype.card_fin] at this
          omega
        simp only [permNext, hcand, ↓reduceDIte]
        set j₀ := (univ.filter fun j : Fin ℓ => σ j ∉ S).min' hcand
        refine mem_image_of_mem σ (mem_filter.mpr ⟨mem_univ j₀, ?_⟩)
        by_contra hjge
        push Not at hjge
        have hall_lt : initSet.image σ ⊆ S := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
          have hj_lt : j < j₀ := Fin.lt_def.mpr ((mem_filter.mp hj).2.trans_le hjge)
          by_contra hnot
          have hle := min'_le (univ.filter fun j : Fin ℓ => σ j ∉ S) j
            (mem_filter.mpr ⟨mem_univ j, hnot⟩)
          exact not_le_of_gt hj_lt hle
        have hinit_card : #initSet = r := card_filter_lt_eq (min_le_left _ _)
        have hle := card_le_card hall_lt
        rw [card_image_of_injective _ σ.injective, hinit_card] at hle
        omega
    have hsucc := semi_random_process_succeeds hγ0 hγ1 hδ0 hδ1 hh8 hhℓ f o hf
    dsimp only at hsucc
    rw [← map_permTraj_eq_seqProcess hℓpos f o h γ r', PMF.toOuterMeasure_map_apply,
      toOuterMeasure_toReal_eq_sum_ite] at hsucc
    have hsucc_exp :
        1 - δ ≤ 𝔼 σ : Equiv.Perm (Fin ℓ),
          if 1 - γ ≤ biasProb f (semiSet f o h γ r' (permTraj hℓpos f o h γ r' σ)) o
          then (1 : ℝ) else 0 := by
      refine hsucc.trans_eq ?_
      rw [expect_eq_sum_div_card, card_univ, sum_div]
      refine sum_congr rfl fun σ _ => ?_
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Set.mem_preimage, Set.mem_ofPred_eq]
      change _ = (if 1 - γ ≤ biasProb f (semiSet f o h γ r' (permTraj hℓpos f o h γ r' σ)) o
        then (1 : ℝ) else 0) / (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ)
      rw [inv_mul_eq_div]
    rw [← perm_prefix_image_uniform (min_le_left _ _)
      (fun B_R => ∃ B_H : Finset (Fin ℓ), #B_H ≤ h ∧ CanBiasBool f (B_R ∪ B_H) o (1 - γ))]
    refine hsucc_exp.trans (expect_le_expect fun σ _ => ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      set v := permTraj hℓpos f o h γ r' σ
      refine ⟨(semiState f o h γ r' v).2,
        (semiState_snd_card_lt f o hhpos γ
          (by simpa [biasProb, expect_biasFunc_empty] using hγ0.trans_le hf) r' v).le,
        (canBiasBool_iff_expect_biasFunc _ _ _ _).mpr ?_⟩
      exact h1.trans (expect_biasFunc_mono f
        (union_subset_union_left (hBR_sub r' le_rfl σ)) o)
    · exact zero_le_one
    · exact le_rfl

/-- **Biasing a family of functions** (`lem: most functions from family can be corrupted with
random and heavy set`, `sections/family_corruption.tex:13-18`): given any finite nonempty family
`F : ι → (Fin ℓ → Bool) → Bool` with target outcomes `o : ι → Bool` satisfying `Pr[F a = o a] ≥ γ`,
and parameters `0 < γ, δ < 1/2`, `8 ≤ h ≤ ℓ`, `h * log₂(h/2) < 40 * ℓ / γ`, there exists a common
set `B_R ⊆ Fin ℓ` of size at most `100 ℓ log₂(1/δ) / (γ log₂ h)` such that for at least a
`(1 - δ)` fraction of `a : ι`, there exists `B_H ⊆ Fin ℓ` with `#B_H ≤ h` such that `B_R ∪ B_H`
can `(1 - γ)`-bias `F a` towards `o a`. -/
theorem most_functions_from_family_corrupted {ι : Type*} [Fintype ι] [Nonempty ι]
    {ℓ h : ℕ} {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hh8 : 8 ≤ h) (hhℓ : h ≤ ℓ)
    (hh_bound : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) < 40 * (ℓ : ℝ) / γ)
    (F : ι → (Fin ℓ → Bool) → Bool) (o : ι → Bool)
    (hF : ∀ a : ι, γ ≤ 𝔼 z : Fin ℓ → Bool, if F a z = o a then (1 : ℝ) else 0) :
    ∃ B_R : Finset (Fin ℓ),
      (#B_R : ℝ) ≤ 100 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 h) ∧
      1 - δ ≤ 𝔼 a : ι,
        Set.indicator
          {a | ∃ B_H : Finset (Fin ℓ), #B_H ≤ h ∧ CanBiasBool (F a) (B_R ∪ B_H) (o a) (1 - γ)}
          (fun _ => (1 : ℝ)) a := by
  classical
  set r := min ℓ (Nat.floor (100 * (ℓ : ℝ) * Real.logb 2 (1 / δ) / (γ * Real.logb 2 h)))
  set V := powersetCard r (univ : Finset (Fin ℓ))
  have hVne : V.Nonempty :=
    ⟨univ.filter fun j : Fin ℓ => j.1 < r,
      mem_powersetCard.mpr ⟨subset_univ _, card_filter_lt_eq (min_le_left _ _)⟩⟩
  let edge (a : ι) (B_R : Finset (Fin ℓ)) : ℝ :=
    if ∃ B_H : Finset (Fin ℓ), #B_H ≤ h ∧ CanBiasBool (F a) (B_R ∪ B_H) (o a) (1 - γ)
    then 1 else 0
  have hleft (a : ι) : 1 - δ ≤ (∑ B_R ∈ V, edge a B_R) / (#V : ℝ) := by
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
      most_random_set_with_small_heavy_set_corrupts hγ0 hγ1 hδ0 hδ1 hh8 hhℓ hh_bound (F a) (o a)
        (hF a)
  have havg : 1 - δ ≤ (∑ B_R ∈ V, 𝔼 a : ι, edge a B_R) / (#V : ℝ) := by
    calc 1 - δ = 𝔼 a : ι, (1 - δ) := (Fintype.expect_const (1 - δ)).symm
      _ ≤ 𝔼 a : ι, (∑ B_R ∈ V, edge a B_R) / (#V : ℝ) := expect_le_expect fun a _ => hleft a
      _ = (𝔼 a : ι, ∑ B_R ∈ V, edge a B_R) / (#V : ℝ) := (expect_div _ _ _).symm
      _ = (∑ B_R ∈ V, 𝔼 a : ι, edge a B_R) / (#V : ℝ) := by rw [expect_sum_comm]
  obtain ⟨B_R, hB_Rmem, hB_Rmax⟩ := exists_max_image V (fun B_R => 𝔼 a : ι, edge a B_R) hVne
  have hmax_ge : 1 - δ ≤ 𝔼 a : ι, edge a B_R := by
    have hVpos : (0 : ℝ) < #V := Nat.cast_pos.mpr hVne.card_pos
    have hsum_le : ∑ B ∈ V, 𝔼 a : ι, edge a B ≤ (#V : ℝ) * (𝔼 a : ι, edge a B_R) :=
      (sum_le_sum fun B hB => hB_Rmax B hB).trans_eq (by rw [sum_const, nsmul_eq_mul])
    rw [le_div_iff₀ hVpos] at havg
    nlinarith
  have hlogh_pos : 0 < Real.logb 2 (h : ℝ) := by linarith [logb_two_ge_three hh8]
  have hlogδ_pos : 0 < Real.logb 2 (1 / δ) := by linarith [one_lt_logb_two_inv hδ0 hδ1]
  exact ⟨B_R, by
    rw [(mem_powersetCard.mp hB_Rmem).2]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity)),
    by simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using hmax_ge⟩

end Papers.arxiv_2504_01856

