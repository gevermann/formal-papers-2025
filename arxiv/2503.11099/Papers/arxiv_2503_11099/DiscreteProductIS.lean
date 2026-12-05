module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Papers.arxiv_2503_11099.GaussianTVBounds
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Discrete Product Importance Sampling and Chebyshev Mean Estimator

Discrete product measure API, `DisProdTV` approximation specification,
stick-breaking categorical sampler (`sampleFinProg`), Karp–Luby / FGJW single importance-sampling
draw (`singleISDrawProg`), and Chebyshev empirical-mean estimator (`meanISProg`) in `RealRAMProg`
for `arXiv:2503.11099v1`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 2 (lines 402–431): `\label{prob-dis-prod-tv}`,
  and Section 2 importance-sampling / Chebyshev-mean estimator core.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. Discrete Product Measures and `DisProdTV` (`prob-dis-prod-tv`) -/
section DiscreteProductProblem
/-- Independent product probability measure `P_1 × ⋯ × P_n` on `Fin n → Fin M`. -/
@[expose] def discreteProdMeasure {n M : ℕ} (P : Fin n → PMF (Fin M)) : Measure (Fin n → Fin M) :=
  Measure.pi fun i ↦ (P i).toMeasure
lemma discreteProdMeasure_def {n M : ℕ} (P : Fin n → PMF (Fin M)) :
    discreteProdMeasure P = Measure.pi fun i ↦ (P i).toMeasure := rfl
instance isProbabilityMeasure_discreteProdMeasure {n M : ℕ} (P : Fin n → PMF (Fin M)) :
    IsProbabilityMeasure (discreteProdMeasure P) :=
  ⟨by rw [discreteProdMeasure_def, Measure.pi_univ]; simp⟩
lemma discreteProdMeasure_singleton {n M : ℕ} (P : Fin n → PMF (Fin M)) (x : Fin n → Fin M) :
    discreteProdMeasure P {x} = ∏ i : Fin n, P i (x i) := by
  rw [discreteProdMeasure_def, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ (P i).toMeasure_apply_singleton _ (by simp)
lemma discreteProdMeasure_real_singleton {n M : ℕ} (P : Fin n → PMF (Fin M)) (x : Fin n → Fin M) :
    (discreteProdMeasure P).real {x} = ∏ i : Fin n, (P i).toProbDist (x i) := by
  rw [MeasureTheory.measureReal_def, discreteProdMeasure_singleton, ENNReal.toReal_prod]; rfl
lemma isProbDist_prod_fin {n M : ℕ} {p : Fin n → Fin M → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) :
    ProbabilityTheory.IsProbDist (fun x : Fin n → Fin M ↦ ∏ i : Fin n, p i (x i)) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ (hp i).nonneg (x i),
    by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ (hp i).sum_eq_one⟩
private lemma finTvDist_sum_max {Ω : Type*} [Fintype Ω] {u v : Ω → ℝ}
    (hsum : ∑ ω : Ω, u ω = ∑ ω : Ω, v ω) :
    ProbabilityTheory.finTvDist u v = ∑ ω : Ω, max (u ω - v ω) 0 := by
  have hpt : ∀ ω, max (u ω - v ω) 0 = (1 / 2 : ℝ) * |u ω - v ω| + (1 / 2 : ℝ) * (u ω - v ω) :=
    fun ω ↦ by rcases le_or_gt (u ω - v ω) 0 with h | h <;>
      [rw [max_eq_right h, abs_of_nonpos h]; rw [max_eq_left h.le, abs_of_pos h]] <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
  rw [sub_self, mul_zero, add_zero, ProbabilityTheory.finTvDist_apply]
theorem probTVDist_discreteProdMeasure_eq_finTvDist {n M : ℕ} (P Q : Fin n → PMF (Fin M)) :
    probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) =
      ProbabilityTheory.finTvDist (fun x : Fin n → Fin M ↦ ∏ i, (P i).toProbDist (x i))
        (fun x : Fin n → Fin M ↦ ∏ i, (Q i).toProbDist (x i)) := by
  rw [probTVDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype,
    ProbabilityTheory.finTvDist_apply]; simp_rw [discreteProdMeasure_real_singleton]
theorem probTVDist_discreteProdMeasure_eq_half_sum_abs {n M : ℕ} (P Q : Fin n → PMF (Fin M)) :
    probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) = (1 / 2 : ℝ) * ∑ x : Fin n → Fin M,
      |(∏ i : Fin n, P i (x i)).toReal - (∏ i : Fin n, Q i (x i)).toReal| := by
  rw [probTVDist_discreteProdMeasure_eq_finTvDist, ProbabilityTheory.finTvDist_apply]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.toReal_prod, ENNReal.toReal_prod]; rfl
theorem probTVDist_discreteProdMeasure_eq_sum_max {n M : ℕ} (P Q : Fin n → PMF (Fin M)) :
    probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) = ∑ x : Fin n → Fin M,
      max ((∏ i : Fin n, (P i).toProbDist (x i)) - (∏ i : Fin n, (Q i).toProbDist (x i))) 0 :=
  (probTVDist_discreteProdMeasure_eq_finTvDist P Q).trans <| finTvDist_sum_max <|
    (isProbDist_prod_fin fun i ↦ (P i).isProbDist_toProbDist).sum_eq_one.trans
      (isProbDist_prod_fin fun i ↦ (Q i).isProbDist_toProbDist).sum_eq_one.symm
lemma probTVDist_toMeasure_eq_sum_max {M : ℕ} (P Q : PMF (Fin M)) :
    probTVDist P.toMeasure Q.toMeasure = ∑ a : Fin M, max (P.toProbDist a - Q.toProbDist a) 0 := by
  rw [probTVDist_def, ← ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist]
  exact finTvDist_sum_max
    (P.isProbDist_toProbDist.sum_eq_one.trans Q.isProbDist_toProbDist.sum_eq_one.symm)
theorem probTVDist_discreteProdMeasure_le_sum {n M : ℕ} (P Q : Fin n → PMF (Fin M)) :
    probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) ≤
      ∑ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure :=
  probTVDist_pi_le_sum (fun i ↦ (P i).toMeasure) (fun i ↦ (Q i).toMeasure)
theorem sum_probTVDist_le_mul_discreteProdMeasure {n M : ℕ} (P Q : Fin n → PMF (Fin M)) :
    ∑ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure ≤
      (n : ℝ) * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) := by
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [← (measurePreserving_eval (μ := fun j ↦ (P j).toMeasure) i).map_eq,
    ← (measurePreserving_eval (μ := fun j ↦ (Q j).toMeasure) i).map_eq,
    ← discreteProdMeasure_def P, ← discreteProdMeasure_def Q]
  exact probTVDist_map_le _ _ (measurable_pi_apply i)
/-- Multiplicative `(1 ± ε)` approximation predicate for `DisProdTV` (`prob-dis-prod-tv`). -/
@[expose] def IsDisProdTVApprox {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (ε z : ℝ) : Prop :=
  (1 - ε) * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) ≤ z ∧
    z ≤ (1 + ε) * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
lemma isDisProdTVApprox_def {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (ε z : ℝ) :
    IsDisProdTVApprox P Q ε z =
      ((1 - ε) * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) ≤ z ∧
        z ≤ (1 + ε) * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)) := rfl
@[simp, grind =] lemma isDisProdTVApprox_iff {n M : ℕ} {P Q : Fin n → PMF (Fin M)} {ε z : ℝ} :
    IsDisProdTVApprox P Q ε z ↔
      (1 - ε) * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) ≤ z ∧
        z ≤ (1 + ε) * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) := Iff.rfl
end DiscreteProductProblem

/-! ### 2. `RealRAMProg` Monadic Calculi and Stick-Breaking Categorical Sampler -/
section StickBreakingSampler
private lemma ac_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).arithCost = 1 + (k (evalBinaryOp o x y)).arithCost := rfl
lemma rc_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).randomCost = (k (evalBinaryOp o x y)).randomCost := rfl
private lemma dg_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).diagSizes = (k (evalBinaryOp o x y)).diagSizes := rfl
lemma det_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).IsDeterministic = (k (evalBinaryOp o x y)).IsDeterministic := rfl
private lemma rd_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).runDet = (k (evalBinaryOp o x y)).runDet := rfl
lemma prob_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α)
    (P : α → Prop) : (RealRAMProg.op2 o x y k).prob P = (k (evalBinaryOp o x y)).prob P := rfl
lemma prob_pure {α : Type*} (a : α) (P : α → Prop) :
    (RealRAMProg.pure a).prob P = by classical exact if P a then 1 else 0 := rfl
lemma expect_map_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α)
    (f : α → ℝ) : ((RealRAMProg.op2 o x y k).map f).expect =
      ((k (evalBinaryOp o x y)).map f).expect := rfl
private lemma dg_bernoulli {α : Type*} (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (k : Bool → RealRAMProg α) : (RealRAMProg.bernoulli p hp k).diagSizes =
      if (k true).diagSizes.length ≥ (k false).diagSizes.length
      then (k true).diagSizes else (k false).diagSizes := rfl
private lemma ac_bernoulli {α : Type*} (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (k : Bool → RealRAMProg α) : (RealRAMProg.bernoulli p hp k).arithCost =
      max (k true).arithCost (k false).arithCost := rfl
private lemma rc_bernoulli {α : Type*} (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (k : Bool → RealRAMProg α) : (RealRAMProg.bernoulli p hp k).randomCost =
      1 + max (k true).randomCost (k false).randomCost := rfl
private lemma evU_log (x : ℝ) : evalUnaryOp .log x = Real.log x := rfl
private lemma evU_ceil (x : ℝ) : evalUnaryOp .ceil x = (Int.ceil x : ℝ) := rfl
private lemma evB_sub (x y : ℝ) : evalBinaryOp .sub x y = x - y := rfl
private lemma evB_div (x y : ℝ) : evalBinaryOp .div x y = x / y := rfl
private lemma evB_lt (x y : ℝ) : evalBinaryOp .lt x y = if x < y then 1 else 0 := rfl
private lemma evB_le (x y : ℝ) : evalBinaryOp .le x y = if x ≤ y then 1 else 0 := rfl
private lemma evB_max (x y : ℝ) : evalBinaryOp .max x y = max x y := rfl
private lemma evB_min (x y : ℝ) : evalBinaryOp .min x y = min x y := rfl
lemma rd_map {α β : Type*} (f : α → β) {p : RealRAMProg α} (hp : p.IsDeterministic) :
    (p.map f).runDet = f p.runDet := RealRAMProg.runDet_bind hp fun a ↦ .pure (f a)
lemma ac_map_le {α β : Type*} (f : α → β) (p : RealRAMProg α) :
    (p.map f).arithCost ≤ p.arithCost :=
  (RealRAMProg.arithCost_bind_const p _ 0 fun _ ↦ le_rfl).trans_eq (add_zero _)
lemma rc_map_le {α β : Type*} (f : α → β) (p : RealRAMProg α) :
    (p.map f).randomCost ≤ p.randomCost :=
  (RealRAMProg.randomCost_bind_const p _ 0 fun _ ↦ le_rfl).trans_eq (add_zero _)
lemma dg_bind_nil {α β : Type*} {p : RealRAMProg α} {f : α → RealRAMProg β}
    (hp : p.diagSizes = []) (hf : ∀ a, (f a).diagSizes = []) : (p.bind f).diagSizes = [] := by
  induction p with
  | pure a => exact hf a | op1 _ _ _ ih | op2 _ _ _ _ ih => exact ih _ hp
  | diag _ _ _ _ => nomatch hp
  | bernoulli q _ k ih =>
      have hl : (RealRAMProg.bernoulli q _ k).diagSizes.length = 0 := congrArg List.length hp
      change (if (k true).diagSizes.length ≥ (k false).diagSizes.length
        then (k true).diagSizes else (k false).diagSizes).length = 0 at hl
      change (if ((k true).bind f).diagSizes.length ≥ ((k false).bind f).diagSizes.length
        then ((k true).bind f).diagSizes else ((k false).bind f).diagSizes) = []
      rw [ih true (List.eq_nil_of_length_eq_zero (by split_ifs at hl <;> omega)),
        ih false (List.eq_nil_of_length_eq_zero (by split_ifs at hl <;> omega))]; rfl
lemma det_bind_spec {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic)
    (f : α → RealRAMProg β) (Q : β → Prop) : p.randomCost = 0 ∧
      (p.bind f).arithCost = p.arithCost + (f p.runDet).arithCost ∧
      (p.bind f).randomCost = (f p.runDet).randomCost ∧
      (p.bind f).prob Q = (f p.runDet).prob Q := by
  induction p with
  | pure _ => exact ⟨rfl, (Nat.zero_add _).symm, rfl, rfl⟩
  | op1 o x k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (evalUnaryOp o x) hp
      exact ⟨h1, by change 1 + _ = (1 + _) + _; rw [h2]; exact (Nat.add_assoc 1 _ _).symm, h3, h4⟩
  | op2 o x y k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (evalBinaryOp o x y) hp
      exact ⟨h1, by change 1 + _ = (1 + _) + _; rw [h2]; exact (Nat.add_assoc 1 _ _).symm, h3, h4⟩
  | diag _ _ _ ih => exact ih _ hp | bernoulli _ _ _ => exact False.elim hp
lemma det_map_expect {α : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic)
    (g : α → ℝ) : (p.map g).expect = g p.runDet := by
  induction p with
  | pure _ => rfl | op1 _ _ _ ih | op2 _ _ _ _ ih | diag _ _ _ ih => exact ih _ hp
  | bernoulli _ _ _ => exact False.elim hp
lemma prob_bind_det_post {α β : Type*} (p : RealRAMProg α) (f : α → RealRAMProg β)
    (hf : ∀ a, (f a).IsDeterministic) (Q : β → Prop) :
    (p.bind f).prob Q = p.prob (fun a ↦ Q (f a).runDet) := by
  classical
  induction p with
  | pure a =>
      have h := (det_bind_spec (hf a) .pure Q).2.2.2
      have hbp : (f a).bind .pure = f a := by
        induction f a with
        | pure _ => rfl
        | op1 _ _ _ ih | op2 _ _ _ _ ih | diag _ _ _ ih | bernoulli _ _ _ ih =>
            exact congrArg _ (funext ih)
      change (f a).prob Q = (RealRAMProg.pure a).prob fun a ↦ Q (f a).runDet
      rw [← hbp, h, prob_pure, prob_pure]
  | op1 _ _ _ ih | op2 _ _ _ _ ih | diag _ _ _ ih => exact ih _
  | bernoulli q _ k ih =>
      change q * ((k true).bind f).prob Q + (1 - q) * ((k false).bind f).prob Q = _
      rw [ih true, ih false]; rfl
lemma expect_bind_map {α β : Type*} (p : RealRAMProg α) (g : α → RealRAMProg β)
    (f : β → ℝ) : ((p.bind g).map f).expect = (p.map fun a ↦ ((g a).map f).expect).expect := by
  induction p with
  | pure _ => rfl | op1 _ _ _ ih | op2 _ _ _ _ ih | diag _ _ _ ih => exact ih _
  | bernoulli q _ k ih =>
      change q * (((k true).bind g).map f).expect + (1 - q) * (((k false).bind g).map f).expect = _
      rw [ih true, ih false]; rfl
lemma expect_map_map {α β : Type*} (p : RealRAMProg α) (g : α → β) (f : β → ℝ) :
    ((p.map g).map f).expect = (p.map fun a ↦ f (g a)).expect :=
  expect_bind_map p (fun a ↦ .pure (g a)) f
lemma expect_map_id (p : RealRAMProg ℝ) : (p.map id).expect = p.expect := by
  induction p with
  | pure _ => rfl | op1 _ _ _ ih | op2 _ _ _ _ ih | diag _ _ _ ih => exact ih _
  | bernoulli q _ k ih =>
      change q * ((k true).map id).expect + (1 - q) * ((k false).map id).expect = _
      rw [ih true, ih false]; rfl
lemma expect_map_linear {α : Type*} (p : RealRAMProg α) (c₁ c₂ c₀ : ℝ) (f₁ f₂ : α → ℝ) :
    (p.map fun a ↦ c₁ * f₁ a + c₂ * f₂ a + c₀).expect =
      c₁ * (p.map f₁).expect + c₂ * (p.map f₂).expect + c₀ := by
  induction p with
  | pure _ => rfl | op1 _ _ _ ih | op2 _ _ _ _ ih | diag _ _ _ ih => exact ih _
  | bernoulli q _ k ih =>
      change q * ((k true).map _).expect + (1 - q) * ((k false).map _).expect =
        c₁ * (q * ((k true).map f₁).expect + (1 - q) * ((k false).map f₁).expect) +
        c₂ * (q * ((k true).map f₂).expect + (1 - q) * ((k false).map f₂).expect) + c₀
      rw [ih true, ih false]; ring
lemma expect_map_const_mul {α : Type*} (p : RealRAMProg α) (c : ℝ) (f : α → ℝ) :
    (p.map fun a ↦ c * f a).expect = c * (p.map f).expect := by
  simpa using expect_map_linear p c 0 0 f (fun _ ↦ 0)
lemma prob_compl {α : Type*} (p : RealRAMProg α) (P : α → Prop) :
    p.prob (fun a ↦ ¬ P a) = 1 - p.prob P := by
  classical
  induction p with
  | pure _ => rw [prob_pure, prob_pure]; split_ifs <;> norm_num
  | op1 _ _ _ ih | op2 _ _ _ _ ih | diag _ _ _ ih => exact ih _
  | bernoulli q _ k ih =>
      change q * (k true).prob _ + (1 - q) * (k false).prob _ =
        1 - (q * (k true).prob P + (1 - q) * (k false).prob P); rw [ih true, ih false]; ring
lemma prob_map {α β : Type*} (p : RealRAMProg α) (f : α → β) (P : β → Prop) :
    (p.map f).prob P = p.prob (fun a ↦ P (f a)) := by
  induction p with
  | pure _ => rfl | op1 _ _ _ ih | op2 _ _ _ _ ih | diag _ _ _ ih => exact ih _
  | bernoulli q _ k ih =>
      change q * ((k true).map f).prob P + (1 - q) * ((k false).map f).prob P = _
      rw [ih true, ih false]; rfl
/-- Stick-breaking categorical sampler in `RealRAMProg`. -/
def sampleFinProg : (K : ℕ) → (Fin (K + 1) → ℝ) → ℝ → RealRAMProg (Fin (K + 1))
  | 0, _, _ => .pure 0
  | K + 1, w, rem => .op2 .le rem 0 fun c ↦ if c = 1 then .pure 0 else
      .op2 .div (w 0) rem fun q ↦ .op2 .max 0 q fun q0 ↦ .op2 .min 1 q0 fun r ↦
        if hr : 0 ≤ r ∧ r ≤ 1 then .bernoulli r hr fun b ↦
          if b then .pure 0 else .op2 .sub rem (w 0) fun rem' ↦
            (sampleFinProg K (fun j ↦ w j.succ) rem').map Fin.succ
        else .pure 0
lemma sampleFinProg_cost_spec :
    ∀ (K : ℕ) (w : Fin (K + 1) → ℝ) (rem : ℝ), (sampleFinProg K w rem).diagSizes = [] ∧
      (sampleFinProg K w rem).arithCost ≤ 5 * K ∧ (sampleFinProg K w rem).randomCost ≤ K
  | 0, _, _ => ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  | K + 1, w, rem => by
      obtain ⟨hdK, haK, hrK⟩ := sampleFinProg_cost_spec K (fun j ↦ w j.succ) (rem - w 0)
      have hmA := (ac_map_le Fin.succ _).trans haK; have hmR := (rc_map_le Fin.succ _).trans hrK
      dsimp only [sampleFinProg]; rw [dg_op2, ac_op2, rc_op2]; split_ifs
      · exact ⟨rfl, by rw [RealRAMProg.arithCost_pure]; omega,
          by rw [RealRAMProg.randomCost_pure]; omega⟩
      · simp only [dg_op2, ac_op2, rc_op2]; split_ifs
        · refine ⟨?_, ?_, ?_⟩
          · have hfg : (RealRAMProg.op2 .sub rem (w 0) fun r' ↦
                (sampleFinProg K (fun j ↦ w j.succ) r').map Fin.succ).diagSizes = [] := by
              rw [dg_op2]; exact dg_bind_nil hdK fun _ ↦ rfl
            rw [dg_bernoulli]
            simp only [Bool.false_eq_true, ↓reduceIte, RealRAMProg.diagSizes_pure, hfg,
              List.length_nil, ge_iff_le, le_refl]
          · rw [ac_bernoulli]
            simp only [Bool.false_eq_true, ↓reduceIte, RealRAMProg.arithCost_pure, ac_op2,
              evB_sub]; omega
          · rw [rc_bernoulli]
            simp only [Bool.false_eq_true, ↓reduceIte, RealRAMProg.randomCost_pure, rc_op2,
              evB_sub]; omega
        · exact ⟨rfl, by rw [RealRAMProg.arithCost_pure]; omega,
            by rw [RealRAMProg.randomCost_pure]; omega⟩
theorem sampleFinProg_expect_map :
    ∀ (K : ℕ) (w : Fin (K + 1) → ℝ) (W : ℝ) (_hW : 0 < W) (_hw : ∀ k, 0 ≤ w k)
      (_hsum : ∑ k : Fin (K + 1), w k = W) (f : Fin (K + 1) → ℝ),
      ((sampleFinProg K w W).map f).expect = (1 / W) * ∑ k : Fin (K + 1), w k * f k
  | 0, w, W, hW, _, hsum, f => by
      rw [Fin.sum_univ_one, (by simpa using hsum : w 0 = W)]; change f 0 = _; field_simp [hW.ne']
  | K + 1, w, W, hW, hw, hsum, f => by
      have hsum_split : w 0 + ∑ j : Fin (K + 1), w j.succ = W := by
        simpa [Fin.sum_univ_succ] using hsum
      have hw0_le : w 0 ≤ W :=
        by linarith [Finset.sum_nonneg fun (j : Fin (K + 1)) (_ : j ∈ Finset.univ) ↦ hw j.succ]
      have hq0 : 0 ≤ w 0 / W := div_nonneg (hw 0) hW.le
      have hq1 : w 0 / W ≤ 1 := (div_le_one hW).mpr hw0_le
      have hstep : ((sampleFinProg (K + 1) w W).map f).expect = (w 0 / W) * f 0 + (1 - w 0 / W) *
          (((sampleFinProg K (fun j ↦ w j.succ) (W - w 0)).map Fin.succ).map f).expect := by
        dsimp only [sampleFinProg]
        rw [expect_map_op2]; simp only [evB_le, not_le.mpr hW, ↓reduceIte, zero_ne_one]
        rw [expect_map_op2, expect_map_op2, expect_map_op2]
        simp only [evB_div, evB_max, evB_min, max_eq_right hq0, min_eq_right hq1]
        split_ifs with hr
        · change (w 0 / W) * f 0 + (1 - w 0 / W) * ((RealRAMProg.op2 .sub W (w 0) fun r' ↦
            (sampleFinProg K (fun j ↦ w j.succ) r').map Fin.succ).map f).expect = _
          rw [expect_map_op2]; rfl
        · exact False.elim (hr ⟨hq0, hq1⟩)
      rw [hstep, expect_map_map]
      rcases eq_or_lt_of_le hw0_le with hw0_eq | hw0_lt
      · have hzero : ∀ j : Fin (K + 1), w j.succ = 0 := fun j ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw i.succ).mp (by linarith) j (by simp)
        rw [hw0_eq, div_self hW.ne', sub_self, zero_mul, add_zero, one_mul, Fin.sum_univ_succ,
          hw0_eq, Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, zero_mul], add_zero]
        field_simp [hW.ne']
      · have hW' : 0 < W - w 0 := sub_pos.mpr hw0_lt
        rw [sampleFinProg_expect_map K (fun j ↦ w j.succ) (W - w 0) hW' (fun j ↦ hw j.succ)
          (by linarith) (fun j ↦ f j.succ)]
        conv_rhs => rw [Fin.sum_univ_succ]
        field_simp [hW.ne', hW'.ne']
end StickBreakingSampler

/-! ### 3. Importance-Sampling Single Draw (`singleISDrawProg`) -/
section ImportanceSamplingDraw
/-- Builds a vector of `K` independent `RealRAMProg α` computations sequentially. -/
def buildVecProg {α : Type*} : (K : ℕ) → (Fin K → RealRAMProg α) → RealRAMProg (Fin K → α)
  | 0, _ => .pure Fin.elim0
  | K + 1, f => (f 0).bind fun x0 ↦
      (buildVecProg K (fun j ↦ f j.succ)).map fun xs ↦ Fin.cons (α := fun _ ↦ α) x0 xs
lemma buildVecProg_cost_spec {α : Type*} :
    ∀ (K : ℕ) (f : Fin K → RealRAMProg α) (C R : ℕ)
      (_hf : ∀ k, (f k).diagSizes = [] ∧ (f k).arithCost ≤ C ∧ (f k).randomCost ≤ R),
      (buildVecProg K f).diagSizes = [] ∧ (buildVecProg K f).arithCost ≤ K * C ∧
        (buildVecProg K f).randomCost ≤ K * R
  | 0, _, _, _, _ => ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  | K + 1, f, C, R, hf => by
      obtain ⟨hdK, haK, hrK⟩ := buildVecProg_cost_spec K (fun j ↦ f j.succ) C R fun j ↦ hf j.succ
      obtain ⟨hd0, ha0, hr0⟩ := hf 0
      have h1 := RealRAMProg.arithCost_bind_const (f 0) _ (K * C) fun x0 ↦
        (ac_map_le (fun xs ↦ Fin.cons (α := fun _ ↦ α) x0 xs) _).trans haK
      have h2 := RealRAMProg.randomCost_bind_const (f 0) _ (K * R) fun x0 ↦
        (rc_map_le (fun xs ↦ Fin.cons (α := fun _ ↦ α) x0 xs) _).trans hrK
      exact ⟨dg_bind_nil hd0 fun _ ↦ dg_bind_nil hdK fun _ ↦ rfl,
        by change ((f 0).bind _).arithCost ≤ _; nlinarith,
        by change ((f 0).bind _).randomCost ≤ _; nlinarith⟩
lemma buildVecProg_det_spec {α : Type*} :
    ∀ (K : ℕ) (f : Fin K → RealRAMProg α) (_hf : ∀ k, (f k).IsDeterministic),
      (buildVecProg K f).IsDeterministic ∧ (buildVecProg K f).runDet = fun k ↦ (f k).runDet
  | 0, _, _ => ⟨trivial, by ext k; exact Fin.elim0 k⟩
  | K + 1, f, hf => by
      obtain ⟨hdetK, hrunK⟩ := buildVecProg_det_spec K (fun j ↦ f j.succ) fun j ↦ hf j.succ
      refine ⟨RealRAMProg.isDeterministic_bind (hf 0) fun _ ↦
          RealRAMProg.isDeterministic_bind hdetK fun _ ↦ trivial, ?_⟩
      change ((f 0).bind fun x0 ↦ (buildVecProg K (fun j ↦ f j.succ)).bind _).runDet = _
      rw [RealRAMProg.runDet_bind (hf 0), RealRAMProg.runDet_bind hdetK, hrunK]
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
lemma exp4_badCount_buildVecProg (run : RealRAMProg ℝ) (Bad : ℝ → Prop)
    [DecidablePred Bad] (hbad : run.prob Bad ≤ 1 / 8) :
    ∀ r : ℕ, ((buildVecProg r fun _ ↦ run).map fun vec ↦
        (4 : ℝ) ^ ((List.ofFn vec).countP fun z ↦ decide (Bad z))).expect ≤ (11 / 8 : ℝ) ^ r
  | 0 => by change (4 : ℝ) ^ ((List.ofFn Fin.elim0).countP _) ≤ 1; simp
  | r + 1 => by
      let badB : ℝ → Bool := fun z ↦ decide (Bad z)
      have ih := exp4_badCount_buildVecProg run Bad hbad r
      dsimp only [buildVecProg]; rw [expect_bind_map]
      have hinner : ∀ x0 : ℝ, ((RealRAMProg.map (fun xs : Fin r → ℝ ↦
          Fin.cons (α := fun _ ↦ ℝ) x0 xs) (buildVecProg r fun _ ↦ run)).map fun vec ↦
            (4 : ℝ) ^ ((List.ofFn vec).countP badB)).expect =
          ((buildVecProg r fun _ ↦ run).map fun xs ↦
            (4 : ℝ) ^ ((List.ofFn xs).countP badB)).expect *
          (4 : ℝ) ^ (if badB x0 then 1 else 0) := fun x0 ↦ by
        rw [expect_map_map, show (fun xs : Fin r → ℝ ↦
            (4 : ℝ) ^ ((List.ofFn (Fin.cons (α := fun _ ↦ ℝ) x0 xs)).countP badB)) =
            fun xs : Fin r → ℝ ↦ (4 : ℝ) ^ (if badB x0 then 1 else 0) *
              (4 : ℝ) ^ ((List.ofFn xs).countP badB) by
          ext xs; rw [List.ofFn_succ, Fin.cons_zero, show (fun i : Fin r ↦
            Fin.cons (α := fun _ ↦ ℝ) x0 xs i.succ) = xs from rfl, List.countP_cons,
            add_comm, pow_add], expect_map_const_mul, mul_comm]
      have hlhs : (run.map fun x0 ↦ (((buildVecProg r fun _ ↦ run).map fun xs ↦
          Fin.cons (α := fun _ ↦ ℝ) x0 xs).map fun vec ↦
            (4 : ℝ) ^ ((List.ofFn vec).countP badB)).expect).expect =
          (run.map fun x0 ↦ (4 : ℝ) ^ (if badB x0 then 1 else 0)).expect *
          ((buildVecProg r fun _ ↦ run).map fun xs ↦
            (4 : ℝ) ^ ((List.ofFn xs).countP badB)).expect := by
        simp_rw [hinner]; rw [expect_map_const_mul, mul_comm]
      have h1 : (run.map fun x0 ↦ (4 : ℝ) ^ (if badB x0 then 1 else 0)).expect ≤ 11 / 8 := by
        have hpe : (run.map fun x0 ↦ if Bad x0 then (1 : ℝ) else 0).expect = run.prob Bad := by
          rw [RealRAMProg.prob_eq_expect_indicator]
          congr 2; ext x0; by_cases hB : Bad x0 <;> simp [hB]
        rw [show (fun x0 : ℝ ↦ (4 : ℝ) ^ (if badB x0 then 1 else 0)) = fun x0 : ℝ ↦
            3 * (if Bad x0 then (1 : ℝ) else 0) + 0 * 0 + 1 by
          ext x0; dsimp only [badB]; by_cases hB : Bad x0 <;> simp [hB]; norm_num,
          expect_map_linear, hpe]; linarith
      have h0 : (0 : ℝ) ≤ ((buildVecProg r fun _ ↦ run).map fun xs ↦
          (4 : ℝ) ^ ((List.ofFn xs).countP badB)).expect := by
        have hz : ((buildVecProg r fun _ ↦ run).map fun _ ↦ (0 : ℝ)).expect = 0 := by
          simpa using expect_map_linear (buildVecProg r fun _ ↦ run) 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
        exact hz ▸ RealRAMProg.expect_map_le_map _ _ _ fun _ ↦ by positivity
      change (run.map fun x0 ↦ (((buildVecProg r fun _ ↦ run).map fun xs ↦
        Fin.cons (α := fun _ ↦ ℝ) x0 xs).map fun vec ↦
          (4 : ℝ) ^ ((List.ofFn vec).countP badB)).expect).expect ≤ _
      rw [hlhs]; exact (mul_le_mul h1 ih h0 (by positivity)).trans_eq (by ring)
private lemma expect_buildVecProg {α : Type*} [Fintype α] :
    ∀ (K : ℕ) (f : Fin K → RealRAMProg α) (μ : Fin K → α → ℝ)
      (_hf : ∀ (j : Fin K) (h : α → ℝ), ((f j).map h).expect = ∑ a : α, μ j a * h a)
      (g : (Fin K → α) → ℝ),
      ((buildVecProg K f).map g).expect = ∑ x : Fin K → α, (∏ j : Fin K, μ j (x j)) * g x
  | 0, _, _, _, g => by
      change g Fin.elim0 = _; rw [Subsingleton.elim Fin.elim0 (default : Fin 0 → α)]; simp
  | K + 1, f, μ, hf, g => by
      change (((f 0).bind _).map g).expect = _; rw [expect_bind_map]
      simp_rw [fun x0 ↦ (expect_map_map _ _ _).trans (expect_buildVecProg K _ _
        (fun j h ↦ hf j.succ h) fun xs ↦ g (Fin.cons (α := fun _ ↦ α) x0 xs))]
      rw [hf 0]; simp_rw [Finset.mul_sum, ← mul_assoc, ← Fintype.sum_prod_type']
      refine (Finset.sum_congr rfl fun p _ ↦ by simp [Fin.prod_univ_succ]).trans (Equiv.sum_comp
        (Fin.consEquiv fun _ : Fin (K + 1) ↦ α) fun x ↦ (∏ j, μ j (x j)) * g x)
/-- Sums `K` real-valued `RealRAMProg` computations in `O(K)` operations. -/
def sumFinProg : (K : ℕ) → (Fin K → RealRAMProg ℝ) → RealRAMProg ℝ
  | 0, _ => .pure 0
  | K + 1, f => (f 0).bind fun v0 ↦
      (sumFinProg K (fun j ↦ f j.succ)).bind fun rest ↦ .op2 .add v0 rest .pure
lemma sumFinProg_spec :
    ∀ (K : ℕ) (f : Fin K → RealRAMProg ℝ) (C : ℕ)
      (_hf : ∀ k, (f k).IsDeterministic ∧ (f k).diagSizes = [] ∧ (f k).arithCost ≤ C),
      (sumFinProg K f).IsDeterministic ∧ (sumFinProg K f).diagSizes = [] ∧
        (sumFinProg K f).arithCost ≤ K * (C + 1) ∧
        (sumFinProg K f).runDet = ∑ k : Fin K, (f k).runDet
  | 0, _, _, _ => ⟨trivial, rfl, Nat.zero_le _, by simp [sumFinProg]⟩
  | K + 1, f, C, hf => by
      obtain ⟨hdetK, hdgK, _, hrunK⟩ := sumFinProg_spec K (fun j ↦ f j.succ) C fun j ↦ hf j.succ
      obtain ⟨hdet0, hdg0, _⟩ := hf 0
      refine ⟨RealRAMProg.isDeterministic_bind hdet0 fun _ ↦ RealRAMProg.isDeterministic_bind
          hdetK fun _ ↦ trivial, dg_bind_nil hdg0 fun _ ↦ dg_bind_nil hdgK fun _ ↦ rfl, ?_, ?_⟩
      · dsimp only [sumFinProg]
        rw [(det_bind_spec hdet0 _ fun _ ↦ True).2.1, (det_bind_spec hdetK _ fun _ ↦ True).2.1,
          ac_op2, RealRAMProg.arithCost_pure]; nlinarith
      · dsimp only [sumFinProg]; rw [RealRAMProg.runDet_bind hdet0, RealRAMProg.runDet_bind hdetK,
          hrunK, Fin.sum_univ_succ]; rfl
private def isTermVec : {K : ℕ} → (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ
  | 0, _, _, k => Fin.elim0 k
  | K + 1, a, b, k => Fin.cases (max (a 0 - b 0) 0 * ∏ j : Fin K, b j.succ)
      (fun l ↦ a 0 * isTermVec (fun j ↦ a j.succ) (fun j ↦ b j.succ) l) k
private lemma isTermVec_nonneg :
    ∀ {K : ℕ} {a b : Fin K → ℝ} (_ha : ∀ j, 0 ≤ a j) (_hb : ∀ j, 0 ≤ b j) (k : Fin K),
      0 ≤ isTermVec a b k
  | 0, _, _, _, _, k => Fin.elim0 k
  | _ + 1, _, _, ha, hb, k =>
      Fin.cases (mul_nonneg (le_max_right _ 0) (Finset.prod_nonneg fun j _ ↦ hb j.succ))
        (fun l ↦ mul_nonneg (ha 0) (isTermVec_nonneg (fun j ↦ ha j.succ) (fun j ↦ hb j.succ) l)) k
private lemma prod_sub_le_sum_isTermVec :
    ∀ (K : ℕ) {a b : Fin K → ℝ} (_ha : ∀ j, 0 ≤ a j) (_hb : ∀ j, 0 ≤ b j),
      (∏ j : Fin K, a j) - (∏ j : Fin K, b j) ≤ ∑ k : Fin K, isTermVec a b k
  | 0, _, _, _, _ => by simp
  | K + 1, a, b, ha, hb => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [isTermVec, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_right (le_max_left (a 0 - b 0) 0)
        (Finset.prod_nonneg (s := Finset.univ) fun (j : Fin K) _ ↦ hb j.succ)
      have h2 := mul_le_mul_of_nonneg_left
        (prod_sub_le_sum_isTermVec K (fun j ↦ ha j.succ) (fun j ↦ hb j.succ)) (ha 0)
      linarith
private lemma prod_hybrid_eq_isTermVec :
    ∀ (K : ℕ) (a b : Fin K → ℝ) (i : Fin K) (c : ℝ),
      (∏ j : Fin K, if j < i then a j else if j = i then c * max (a i - b i) 0 else b j) =
        c * isTermVec a b i
  | 0, _, _, i, _ => Fin.elim0 i
  | K + 1, a, b, i, c => Fin.cases (by simp [Fin.prod_univ_succ, isTermVec, Fin.succ_ne_zero]; ring)
      (fun l ↦ by simp [Fin.prod_univ_succ, Fin.succ_pos, Fin.succ_lt_succ_iff, isTermVec,
        prod_hybrid_eq_isTermVec K (fun j ↦ a j.succ) (fun j ↦ b j.succ) l c]; ring) i
private def prodDenScanProg : (K : ℕ) → (Fin K → ℝ) → (Fin K → ℝ) → RealRAMProg (ℝ × ℝ × ℝ)
  | 0, _, _ => .pure (1, 1, 0)
  | K + 1, a, b => (prodDenScanProg K (fun j ↦ a j.succ) (fun j ↦ b j.succ)).bind fun r ↦
      .op2 .mul (a 0) r.1 fun pA ↦ .op2 .mul (b 0) r.2.1 fun qA ↦ .op2 .sub (a 0) (b 0) fun u ↦
        .op2 .max u 0 fun pos ↦ .op2 .mul pos r.2.1 fun t1 ↦ .op2 .mul (a 0) r.2.2 fun t2 ↦
          .op2 .add t1 t2 fun den ↦ .pure (pA, qA, den)
private lemma prodDenScanProg_spec :
    ∀ (K : ℕ) (a b : Fin K → ℝ),
      (prodDenScanProg K a b).IsDeterministic ∧ (prodDenScanProg K a b).diagSizes = [] ∧
        (prodDenScanProg K a b).arithCost = 7 * K ∧ (prodDenScanProg K a b).runDet =
          (∏ j : Fin K, a j, ∏ j : Fin K, b j, ∑ k : Fin K, isTermVec a b k)
  | 0, _, _ => ⟨trivial, rfl, rfl, by simp [prodDenScanProg]⟩
  | K + 1, a, b => by
      obtain ⟨hdK, hdgK, hcK, hrK⟩ := prodDenScanProg_spec K (fun j ↦ a j.succ) (fun j ↦ b j.succ)
      refine ⟨RealRAMProg.isDeterministic_bind hdK fun _ ↦ trivial,
        dg_bind_nil hdgK fun _ ↦ rfl, ?_, ?_⟩
      · dsimp only [prodDenScanProg]; rw [(det_bind_spec hdK _ fun _ ↦ True).2.1, hcK]
        simp only [ac_op2, RealRAMProg.arithCost_pure]; omega
      · dsimp only [prodDenScanProg]; rw [RealRAMProg.runDet_bind hdK, hrK]
        change (a 0 * _, b 0 * _, max (a 0 - b 0) 0 * _ + a 0 * _) = _
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [isTermVec, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
private def isDen {n M : ℕ} (p q : Fin n → Fin M → ℝ) (x : Fin n → Fin M) : ℝ :=
  ∑ k : Fin n, isTermVec (fun j ↦ p j (x j)) (fun j ↦ q j (x j)) k
private def isNum {n M : ℕ} (p q : Fin n → Fin M → ℝ) (x : Fin n → Fin M) : ℝ :=
  max ((∏ j : Fin n, p j (x j)) - (∏ j : Fin n, q j (x j))) 0
private def isOut {n M : ℕ} (p q : Fin n → Fin M → ℝ) (S : ℝ) (x : Fin n → Fin M) : ℝ :=
  if isDen p q x ≤ 0 then 0 else S * isNum p q x / isDen p q x
private lemma isOut_cancel_and_le {n M : ℕ} {p q : Fin n → Fin M → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hq : ∀ i a, 0 ≤ q i a) {S : ℝ} (hS : 0 < S) (x : Fin n → Fin M) :
    0 ≤ isNum p q x ∧ isDen p q x * isOut p q S x = S * isNum p q x ∧ isOut p q S x ≤ S := by
  have hden_nn : 0 ≤ isDen p q x := Finset.sum_nonneg fun k _ ↦
    isTermVec_nonneg (fun j ↦ hp j (x j)) (fun j ↦ hq j (x j)) k
  have hnum_le : isNum p q x ≤ isDen p q x :=
    max_le (prod_sub_le_sum_isTermVec n (fun j ↦ hp j (x j)) (fun j ↦ hq j (x j))) hden_nn
  have hnum0 : 0 ≤ isNum p q x := le_max_right _ 0
  refine ⟨hnum0, ?_, ?_⟩ <;> dsimp only [isOut] <;> split_ifs with hle
  · rw [mul_zero, le_antisymm (hnum_le.trans hle) hnum0, mul_zero]
  · field_simp [(not_le.mp hle).ne']
  · exact hS.le
  · rw [div_le_iff₀ (not_le.mp hle)]; exact mul_le_mul_of_nonneg_left hnum_le hS.le
private def evalISWeightProg {n M : ℕ} (p q : Fin n → Fin M → ℝ) (S : ℝ)
    (x : Fin n → Fin M) : RealRAMProg ℝ :=
  (prodDenScanProg n (fun k ↦ p k (x k)) (fun k ↦ q k (x k))).bind fun r ↦
    .op2 .sub r.1 r.2.1 fun diffProd ↦ .op2 .max diffProd 0 fun num ↦ .op2 .le r.2.2 0 fun cDen ↦
      if cDen = 1 then .pure 0 else .op2 .mul S num fun sNum ↦ .op2 .div sNum r.2.2 .pure
private lemma evalISWeightProg_spec {n M : ℕ} (p q : Fin n → Fin M → ℝ) (S : ℝ)
    (x : Fin n → Fin M) :
    (evalISWeightProg p q S x).IsDeterministic ∧ (evalISWeightProg p q S x).diagSizes = [] ∧
      (evalISWeightProg p q S x).arithCost ≤ 7 * n + 5 ∧
      (evalISWeightProg p q S x).runDet = isOut p q S x := by
  obtain ⟨hdS, hdgS, hcS, hrS⟩ := prodDenScanProg_spec n (fun k ↦ p k (x k)) (fun k ↦ q k (x k))
  refine ⟨RealRAMProg.isDeterministic_bind hdS fun _ ↦
      by simp only [det_op2]; split_ifs <;> trivial,
    dg_bind_nil hdgS fun _ ↦ by simp only [dg_op2]; split_ifs <;> rfl, ?_, ?_⟩
  · dsimp only [evalISWeightProg]; rw [(det_bind_spec hdS _ fun _ ↦ True).2.1, hcS]
    simp only [ac_op2]; split_ifs <;> simp only [ac_op2, RealRAMProg.arithCost_pure] <;> omega
  · dsimp only [evalISWeightProg]; rw [RealRAMProg.runDet_bind hdS, hrS]
    simp only [rd_op2, evB_sub, evB_max, evB_le, isOut, isNum, isDen]
    by_cases hle : (∑ k : Fin n, isTermVec (fun j ↦ p j (x j)) (fun j ↦ q j (x j)) k) ≤ 0
    · simp only [hle, ↓reduceIte, RealRAMProg.runDet_pure]
    · simp only [hle, ↓reduceIte, zero_ne_one, rd_op2, RealRAMProg.runDet_pure]; rfl
private def coordDrawProg {n' M' : ℕ} (p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ)
    (d : Fin (n' + 1) → ℝ) (i j : Fin (n' + 1)) : RealRAMProg (Fin (M' + 1)) :=
  if j < i then sampleFinProg M' (p j) 1
  else if j = i then sampleFinProg M' (w i) (d i) else sampleFinProg M' (q j) 1
private def branchISProg {n' M' : ℕ} (p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ)
    (d : Fin (n' + 1) → ℝ) (S : ℝ) (i : Fin (n' + 1)) : RealRAMProg ℝ :=
  .op2 .le (d i) 0 fun cDi ↦ if cDi = 1 then .pure 0 else
    (buildVecProg (n' + 1) (coordDrawProg p q w d i)).bind (evalISWeightProg p q S)
/-- Single Karp–Luby / FGJW importance-sampling draw in `RealRAMProg`. -/
def singleISDrawProg {n' M' : ℕ} (p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ)
    (d : Fin (n' + 1) → ℝ) (S : ℝ) : RealRAMProg ℝ :=
  (sampleFinProg n' d S).bind (branchISProg p q w d S)
lemma singleISDrawProg_cost_spec {n' M' : ℕ} (p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ)
    (d : Fin (n' + 1) → ℝ) (S : ℝ) : (singleISDrawProg p q w d S).diagSizes = [] ∧
      (singleISDrawProg p q w d S).arithCost ≤ 20 * (M' + 1) * (n' + 1) ∧
      (singleISDrawProg p q w d S).randomCost ≤ 2 * (M' + 1) * (n' + 1) := by
  have hbr : ∀ i : Fin (n' + 1), (branchISProg p q w d S i).diagSizes = [] ∧
      (branchISProg p q w d S i).arithCost ≤ 1 + (n' + 1) * (5 * M') + (7 * (n' + 1) + 5) ∧
      (branchISProg p q w d S i).randomCost ≤ (n' + 1) * M' := fun i ↦ by
    obtain ⟨hdV, haV, hrV⟩ := buildVecProg_cost_spec (n' + 1) (coordDrawProg p q w d i)
      (5 * M') M' fun j ↦ by
        dsimp only [coordDrawProg]; split_ifs <;> exact sampleFinProg_cost_spec M' _ _
    dsimp only [branchISProg]; rw [dg_op2, ac_op2, rc_op2]; split_ifs
    · exact ⟨rfl, by rw [RealRAMProg.arithCost_pure]; omega,
        by rw [RealRAMProg.randomCost_pure]; omega⟩
    · have hba := RealRAMProg.arithCost_bind_const
        (buildVecProg (n' + 1) (coordDrawProg p q w d i)) (evalISWeightProg p q S)
        (7 * (n' + 1) + 5) fun x ↦ (evalISWeightProg_spec p q S x).2.2.1
      have hbrnd := RealRAMProg.randomCost_bind_const
        (buildVecProg (n' + 1) (coordDrawProg p q w d i)) (evalISWeightProg p q S) 0 fun x ↦
        ((det_bind_spec (evalISWeightProg_spec p q S x).1 .pure fun _ ↦ True).1).le
      exact ⟨dg_bind_nil hdV fun x ↦ (evalISWeightProg_spec p q S x).2.1, by omega, by omega⟩
  obtain ⟨hsD, hsA, hsR⟩ := sampleFinProg_cost_spec n' d S
  have htotA := RealRAMProg.arithCost_bind_const (sampleFinProg n' d S) (branchISProg p q w d S)
    (1 + (n' + 1) * (5 * M') + (7 * (n' + 1) + 5)) fun i ↦ (hbr i).2.1
  have htotR := RealRAMProg.randomCost_bind_const (sampleFinProg n' d S) (branchISProg p q w d S)
    ((n' + 1) * M') fun i ↦ (hbr i).2.2
  exact ⟨dg_bind_nil hsD fun i ↦ (hbr i).1,
    by dsimp only [singleISDrawProg]; nlinarith, by dsimp only [singleISDrawProg]; nlinarith⟩
private lemma isTermVec_eq_zero_of_max_zero :
    ∀ (K : ℕ) (a b : Fin K → ℝ) (i : Fin K) (_h0 : max (a i - b i) 0 = 0), isTermVec a b i = 0
  | 0, _, _, i, _ => Fin.elim0 i
  | K + 1, a, b, i, h0 => Fin.cases (fun h0' : max (a 0 - b 0) 0 = 0 ↦ by simp [isTermVec, h0'])
      (fun l hl ↦ by simp [isTermVec,
        isTermVec_eq_zero_of_max_zero K (fun j ↦ a j.succ) (fun j ↦ b j.succ) l hl]) i h0
lemma coord_sum_sandwich {n M : ℕ} {p q : Fin n → Fin M → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    {d : Fin n → ℝ} (hd : ∀ i, d i = ∑ a : Fin M, max (p i a - q i a) 0)
    {S : ℝ} (hS_eq : S = ∑ i : Fin n, d i) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) ≤ S ∧
      S ≤ (n : ℝ) * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) := by
  intro P Q
  have hd_tv : ∀ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure = d i := fun i ↦ by
    rw [probTVDist_toMeasure_eq_sum_max, hd i]; simp only [P, Q, IsProbDist.toProbDist_toPMF]
  rw [hS_eq]; simp_rw [← hd_tv]
  exact ⟨probTVDist_discreteProdMeasure_le_sum P Q, sum_probTVDist_le_mul_discreteProdMeasure P Q⟩
private lemma singleISDrawProg_expect_map {n' M' : ℕ} {p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    (hw : ∀ i a, w i a = max (p i a - q i a) 0)
    {d : Fin (n' + 1) → ℝ} (hd : ∀ i, d i = ∑ a : Fin (M' + 1), w i a)
    {S : ℝ} (hS_eq : S = ∑ i : Fin (n' + 1), d i) (hS_pos : 0 < S) (f : ℝ → ℝ) :
    ((singleISDrawProg p q w d S).map f).expect =
      (1 / S) * ∑ x : Fin (n' + 1) → Fin (M' + 1), isDen p q x * f (isOut p q S x) := by
  have hw_nn : ∀ i a, 0 ≤ w i a := fun i a ↦ by rw [hw i a]; exact le_max_right _ 0
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by rw [hd i]; exact Finset.sum_nonneg fun a _ ↦ hw_nn i a
  dsimp only [singleISDrawProg]; rw [expect_bind_map, sampleFinProg_expect_map n' d S hS_pos hd_nn
    hS_eq.symm]; congr 1
  have hbranch_eq : ∀ i : Fin (n' + 1), d i * ((branchISProg p q w d S i).map f).expect =
      ∑ x : Fin (n' + 1) → Fin (M' + 1),
        isTermVec (fun j ↦ p j (x j)) (fun j ↦ q j (x j)) i * f (isOut p q S x) := by
    intro i; rcases eq_or_lt_of_le (hd_nn i) with hdi0 | hdi_pos
    · rw [← hdi0, zero_mul]; symm; refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hmax0 : max (p i (x i) - q i (x i)) 0 = 0 := by
        rw [← hw i (x i)]; exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hw_nn i a).mp
          (by rw [← hd i, ← hdi0]) _ (Finset.mem_univ _)
      rw [isTermVec_eq_zero_of_max_zero (n' + 1) _ _ i hmax0, zero_mul]
    · have hbr_eval : ((branchISProg p q w d S i).map f).expect = ((buildVecProg (n' + 1)
          (coordDrawProg p q w d i)).map fun x ↦ f (isOut p q S x)).expect := by
        dsimp only [branchISProg]; rw [expect_map_op2]
        simp only [evB_le, not_le.mpr hdi_pos, ↓reduceIte, zero_ne_one]; rw [expect_bind_map]
        congr 2; ext x; rw [det_map_expect (evalISWeightProg_spec p q S x).1 f,
          (evalISWeightProg_spec p q S x).2.2.2]
      let μ : Fin (n' + 1) → Fin (M' + 1) → ℝ := fun j a ↦
        if j < i then p j a else if j = i then (1 / d i) * max (p i a - q i a) 0 else q j a
      rw [hbr_eval, expect_buildVecProg (n' + 1) (coordDrawProg p q w d i) μ]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hμ_eq : (∏ j : Fin (n' + 1), μ j (x j)) = ∏ j : Fin (n' + 1),
            if j < i then p j (x j) else if j = i then (1 / d i) * max (p i (x i) - q i (x i)) 0
            else q j (x j) := Finset.prod_congr rfl fun j _ ↦ by
          dsimp only [μ]; split_ifs with hjlt hjeq <;> [rfl; rw [hjeq]; rfl]
        rw [hμ_eq, prod_hybrid_eq_isTermVec (n' + 1) (fun j ↦ p j (x j)) (fun j ↦ q j (x j))
          i (1 / d i), ← mul_assoc, ← mul_assoc, mul_one_div_cancel hdi_pos.ne', one_mul]
      · intro j h; dsimp only [coordDrawProg]; split_ifs with hjlt hjeq
        · rw [sampleFinProg_expect_map M' (p j) 1 zero_lt_one (hp j).nonneg (hp j).sum_eq_one h]
          simp [μ, hjlt]
        · subst hjeq; rw [sampleFinProg_expect_map M' (w j) (d j) hdi_pos (hw_nn j) (hd j).symm h,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by simp only [μ, lt_irrefl, ↓reduceIte, hw]; ring
        · rw [sampleFinProg_expect_map M' (q j) 1 zero_lt_one (hq j).nonneg (hq j).sum_eq_one h]
          simp [μ, hjlt, hjeq]
  simp_rw [hbranch_eq]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, isDen]
theorem singleISDrawProg_expect {n' M' : ℕ} {p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    (hw : ∀ i a, w i a = max (p i a - q i a) 0)
    {d : Fin (n' + 1) → ℝ} (hd : ∀ i, d i = ∑ a : Fin (M' + 1), w i a)
    {S : ℝ} (hS_eq : S = ∑ i : Fin (n' + 1), d i) (hS_pos : 0 < S) :
    (singleISDrawProg p q w d S).expect = probTVDist (discreteProdMeasure fun i ↦ (hp i).toPMF)
      (discreteProdMeasure fun i ↦ (hq i).toPMF) := by
  rw [← expect_map_id (singleISDrawProg p q w d S), singleISDrawProg_expect_map hp hq hw hd hS_eq
    hS_pos id, probTVDist_discreteProdMeasure_eq_sum_max]
  simp only [id_eq, ProbabilityTheory.IsProbDist.toProbDist_toPMF]
  simp_rw [(isOut_cancel_and_le (fun i ↦ (hp i).nonneg) (fun i ↦ (hq i).nonneg) hS_pos _).2.1,
    ← Finset.mul_sum]; rw [← mul_assoc, one_div_mul_cancel hS_pos.ne', one_mul]; rfl
theorem singleISDrawProg_centered_sq_expect_le {n' M' : ℕ}
    {p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    (hw : ∀ i a, w i a = max (p i a - q i a) 0)
    {d : Fin (n' + 1) → ℝ} (hd : ∀ i, d i = ∑ a : Fin (M' + 1), w i a)
    {S : ℝ} (hS_eq : S = ∑ i : Fin (n' + 1), d i) (hS_pos : 0 < S) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    let D := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
    ((singleISDrawProg p q w d S).map fun z ↦ (z - D) ^ 2).expect ≤ S * D ∧
      S * D ≤ ((n' + 1 : ℕ) : ℝ) * D ^ 2 := by
  set P := fun i ↦ (hp i).toPMF; set Q := fun i ↦ (hq i).toPMF
  set D := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
  have hsq : ((singleISDrawProg p q w d S).map fun z ↦ (z - D) ^ 2).expect =
      ((singleISDrawProg p q w d S).map fun z ↦ z ^ 2).expect - D ^ 2 := by
    rw [show (fun z : ℝ ↦ (z - D) ^ 2) = fun z : ℝ ↦ 1 * z ^ 2 + (-2 * D) * id z + D ^ 2 by
      ext z; simp only [id_eq]; ring, expect_map_linear, expect_map_id,
      singleISDrawProg_expect hp hq hw hd hS_eq hS_pos]; ring
  have hsum_num : ∑ x : Fin (n' + 1) → Fin (M' + 1), isNum p q x = D := by
    rw [show D = probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) from rfl,
      probTVDist_discreteProdMeasure_eq_sum_max]
    simp only [P, Q, isNum, ProbabilityTheory.IsProbDist.toProbDist_toPMF]
  have hsum_le : ∑ x, isDen p q x * (isOut p q S x) ^ 2 ≤ S ^ 2 * D := by
    rw [← hsum_num, Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    obtain ⟨hnum0, hcan, hout_le⟩ :=
      isOut_cancel_and_le (fun i ↦ (hp i).nonneg) (fun i ↦ (hq i).nonneg) hS_pos x
    rw [sq, ← mul_assoc, hcan]
    exact (mul_le_mul_of_nonneg_left hout_le (mul_nonneg hS_pos.le hnum0)).trans_eq (by ring)
  have hsecond : ((singleISDrawProg p q w d S).map fun z ↦ z ^ 2).expect ≤ S * D := by
    rw [singleISDrawProg_expect_map hp hq hw hd hS_eq hS_pos (fun z ↦ z ^ 2)]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hS_pos.ne'])
  have hS_le : S ≤ ((n' + 1 : ℕ) : ℝ) * D :=
    (coord_sum_sandwich hp hq (fun i ↦ by rw [hd i]; simp_rw [hw i]) hS_eq).2
  exact ⟨by linarith [sq_nonneg D],
    (mul_le_mul_of_nonneg_right hS_le (probTVDist_nonneg _ _)).trans_eq (by ring)⟩
end ImportanceSamplingDraw

/-! ### 4. Chebyshev Empirical-Mean Estimator (`meanISProg`) -/
section ChebyshevMeanEstimator
private def sumRepeatProg : ℕ → RealRAMProg ℝ → RealRAMProg ℝ
  | 0, _ => .pure 0
  | t + 1, step => (sumRepeatProg t step).bind fun s ↦ step.bind fun z ↦ .op2 .add s z .pure
private lemma sumRepeatProg_spec :
    ∀ (t : ℕ) (step : RealRAMProg ℝ) (D : ℝ) (_hexp : step.expect = D)
      (_hdiag : step.diagSizes = []), (sumRepeatProg t step).diagSizes = [] ∧
      (sumRepeatProg t step).arithCost ≤ t * (step.arithCost + 1) ∧
      (sumRepeatProg t step).randomCost ≤ t * step.randomCost ∧
      ((sumRepeatProg t step).map fun s ↦ (s - (t : ℝ) * D) ^ 2).expect =
        (t : ℝ) * (step.map fun z ↦ (z - D) ^ 2).expect
  | 0, _, _, _, _ => ⟨rfl, Nat.zero_le _, Nat.zero_le _, by simp [sumRepeatProg, RealRAMProg.map,
      RealRAMProg.bind, RealRAMProg.expect]⟩
  | t + 1, step, D, hexp, hdiag => by
      obtain ⟨hdT, haT, hrT, hvT⟩ := sumRepeatProg_spec t step D hexp hdiag
      refine ⟨dg_bind_nil hdT fun _ ↦ dg_bind_nil hdiag fun _ ↦ rfl,
        (RealRAMProg.arithCost_bind_const (sumRepeatProg t step) _ (step.arithCost + 1) fun s ↦
          RealRAMProg.arithCost_bind_const step (fun z ↦ .op2 .add s z .pure) 1 fun _ ↦
            by rw [ac_op2, RealRAMProg.arithCost_pure]).trans (by nlinarith),
        (RealRAMProg.randomCost_bind_const (sumRepeatProg t step) _ step.randomCost fun s ↦
          (RealRAMProg.randomCost_bind_const step (fun z ↦ .op2 .add s z .pure) 0 fun _ ↦
            by rw [rc_op2, RealRAMProg.randomCost_pure]).trans_eq (add_zero _)).trans
          (by nlinarith), ?_⟩
      dsimp only [sumRepeatProg]; rw [expect_bind_map]
      have hinner : ∀ s : ℝ, ((step.bind fun z ↦ .op2 .add s z .pure).map
          fun y ↦ (y - ((t + 1 : ℕ) : ℝ) * D) ^ 2).expect =
          1 * (s - (t : ℝ) * D) ^ 2 + 0 * 0 + (step.map fun z ↦ (z - D) ^ 2).expect := fun s ↦ by
        rw [expect_bind_map, show (fun z : ℝ ↦ ((RealRAMProg.op2 .add s z .pure).map fun y ↦
            (y - ((t + 1 : ℕ) : ℝ) * D) ^ 2).expect) = fun z : ℝ ↦ 1 * (z - D) ^ 2 +
            (2 * (s - (t : ℝ) * D)) * id z + ((s - (t : ℝ) * D) ^ 2 - 2 * (s - (t : ℝ) * D) * D)
          by ext z; change (s + z - ((t + 1 : ℕ) : ℝ) * D) ^ 2 = _; simp only [id_eq]; push_cast
             ring, expect_map_linear, expect_map_id step, hexp]; ring
      simp_rw [hinner]; rw [expect_map_linear, hvT]; push_cast; ring
/-- Empirical-mean estimator in `RealRAMProg` averaging `T` independent `singleISDrawProg` draws. -/
def meanISProg {n' M' : ℕ} (p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ)
    (d : Fin (n' + 1) → ℝ) (S : ℝ) (T : ℕ) : RealRAMProg ℝ :=
  (sumRepeatProg T (singleISDrawProg p q w d S)).bind fun s ↦ .op2 .div s (T : ℝ) .pure
lemma meanISProg_cost_spec {n' M' : ℕ} (p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ)
    (d : Fin (n' + 1) → ℝ) (S : ℝ) (T : ℕ) : (meanISProg p q w d S T).diagSizes = [] ∧
      (meanISProg p q w d S T).arithCost ≤ T * (20 * (M' + 1) * (n' + 1) + 1) + 1 ∧
      (meanISProg p q w d S T).randomCost ≤ T * (2 * (M' + 1) * (n' + 1)) := by
  obtain ⟨hcD, _, _⟩ := singleISDrawProg_cost_spec p q w d S
  obtain ⟨hdS, haS, hrS, _⟩ :=
    sumRepeatProg_spec T (singleISDrawProg p q w d S) (singleISDrawProg p q w d S).expect rfl hcD
  refine ⟨dg_bind_nil hdS fun _ ↦ rfl,
    (RealRAMProg.arithCost_bind_const (sumRepeatProg T (singleISDrawProg p q w d S)) _ 1 fun _ ↦
      by rw [ac_op2, RealRAMProg.arithCost_pure]).trans (by nlinarith),
    (RealRAMProg.randomCost_bind_const (sumRepeatProg T (singleISDrawProg p q w d S)) _ 0 fun _ ↦
      by rw [rc_op2, RealRAMProg.randomCost_pure]).trans (by nlinarith)⟩
theorem meanISProg_centered_sq_expect_le {n' M' : ℕ} {p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    (hw : ∀ i a, w i a = max (p i a - q i a) 0)
    {d : Fin (n' + 1) → ℝ} (hd : ∀ i, d i = ∑ a : Fin (M' + 1), w i a)
    {S : ℝ} (hS_eq : S = ∑ i : Fin (n' + 1), d i) (hS_pos : 0 < S) {ε : ℝ} (hε0 : 0 < ε) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    let D := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
    let T := 8 * (n' + 1) * (Nat.ceil (1 / ε)) ^ 2
    ((meanISProg p q w d S T).map fun z ↦ (z - D) ^ 2).expect ≤ (ε * D) ^ 2 / 8 := by
  set P := fun i ↦ (hp i).toPMF; set Q := fun i ↦ (hq i).toPMF
  set D := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
  set L : ℕ := Nat.ceil (1 / ε); set T : ℕ := 8 * (n' + 1) * L ^ 2
  have hL_pos : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by dsimp only [T]; positivity : 0 < T)
  obtain ⟨_, _, _, hvSum⟩ := sumRepeatProg_spec T (singleISDrawProg p q w d S) D
    (singleISDrawProg_expect hp hq hw hd hS_eq hS_pos) (singleISDrawProg_cost_spec p q w d S).1
  obtain ⟨hv1, hv2⟩ := singleISDrawProg_centered_sq_expect_le hp hq hw hd hS_eq hS_pos
  dsimp only [meanISProg]
  rw [expect_bind_map, show (fun s : ℝ ↦ ((RealRAMProg.op2 .div s (T : ℝ) .pure).map
      fun z ↦ (z - D) ^ 2).expect) = fun s : ℝ ↦ (1 / (T : ℝ) ^ 2) * (s - (T : ℝ) * D) ^ 2 by
    ext s; change (s / (T : ℝ) - D) ^ 2 = _; field_simp [hT_pos.ne'], expect_map_const_mul, hvSum]
  have h1_le : 1 ≤ ε * (L : ℝ) := by linarith [(div_le_iff₀ hε0).mp (Nat.le_ceil (1 / ε))]
  have hD_le : D ^ 2 ≤ (L : ℝ) ^ 2 * (ε * D) ^ 2 :=
    ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ (ε * (L : ℝ)) ^ 2)
      (sq_nonneg D))).trans_eq (by ring)
  have hTc : (T : ℝ) = 8 * ((n' + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := by dsimp only [T]; push_cast; ring
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  calc (1 / (T : ℝ) ^ 2) * ((T : ℝ) * ((singleISDrawProg p q w d S).map fun z ↦ (z - D) ^ 2).expect)
      ≤ (1 / (T : ℝ) ^ 2) * ((T : ℝ) * (((n' + 1 : ℕ) : ℝ) * D ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv1.trans hv2) hT_pos.le)
          (by positivity)
    _ = D ^ 2 / (8 * (L : ℝ) ^ 2) := by
        rw [hTc]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos n')).ne', hL_rpos.ne']
    _ ≤ ((L : ℝ) ^ 2 * (ε * D) ^ 2) / (8 * (L : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hD_le (by positivity)
    _ = (ε * D) ^ 2 / 8 := by field_simp [hL_rpos.ne']
theorem meanISProg_prob_not_approx_le {n' M' : ℕ} {p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    (hw : ∀ i a, w i a = max (p i a - q i a) 0)
    {d : Fin (n' + 1) → ℝ} (hd : ∀ i, d i = ∑ a : Fin (M' + 1), w i a)
    {S : ℝ} (hS_eq : S = ∑ i : Fin (n' + 1), d i) (hS_pos : 0 < S) {ε : ℝ} (hε0 : 0 < ε) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    let T := 8 * (n' + 1) * (Nat.ceil (1 / ε)) ^ 2
    (meanISProg p q w d S T).prob (fun z ↦ ¬ IsDisProdTVApprox P Q ε z) ≤ 1 / 8 ∧
      7 / 8 ≤ (meanISProg p q w d S T).prob (IsDisProdTVApprox P Q ε) := by
  set P := fun i ↦ (hp i).toPMF; set Q := fun i ↦ (hq i).toPMF
  set D := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
  set T := 8 * (n' + 1) * (Nat.ceil (1 / ε)) ^ 2
  have hS_le_nD : S ≤ ((n' + 1 : ℕ) : ℝ) * D :=
    (coord_sum_sandwich hp hq (fun i ↦ by rw [hd i]; simp_rw [hw i]) hS_eq).2
  have hD_pos : 0 < D := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ)) hle]
  have ha_pos : 0 < (ε * D) ^ 2 := by positivity
  have hmono : (meanISProg p q w d S T).prob (fun z ↦ ¬ IsDisProdTVApprox P Q ε z) ≤
      ((meanISProg p q w d S T).map fun z ↦ (z - D) ^ 2).prob (fun u ↦ (ε * D) ^ 2 ≤ u) := by
    rw [prob_map]; refine RealRAMProg.prob_mono _ fun z hz ↦ ?_
    rw [isDisProdTVApprox_iff, not_and_or, not_le, not_le] at hz
    rcases hz with h | h
    · have : ε * D < D - z := by linarith
      nlinarith [sq_nonneg (z - D), mul_pos hε0 hD_pos]
    · have : ε * D < z - D := by linarith
      nlinarith [sq_nonneg (z - D), mul_pos hε0 hD_pos]
  have hmarkov := RealRAMProg.prob_ge_le_expect_div
    ((meanISProg p q w d S T).map fun z ↦ (z - D) ^ 2) ha_pos
  rw [expect_map_map, show (fun z : ℝ ↦ max ((z - D) ^ 2) 0) = fun z : ℝ ↦ (z - D) ^ 2 from
    funext fun z ↦ max_eq_left (sq_nonneg _)] at hmarkov
  have hv_sq : ((meanISProg p q w d S T).map fun z ↦ (z - D) ^ 2).expect ≤ (ε * D) ^ 2 / 8 :=
    meanISProg_centered_sq_expect_le hp hq hw hd hS_eq hS_pos hε0
  have hfail : (meanISProg p q w d S T).prob (fun z ↦ ¬ IsDisProdTVApprox P Q ε z) ≤ 1 / 8 :=
    (hmono.trans hmarkov).trans
      ((div_le_div_of_nonneg_right hv_sq ha_pos.le).trans_eq (by field_simp [ha_pos.ne']))
  exact ⟨hfail, by linarith [prob_compl (meanISProg p q w d S T) (IsDisProdTVApprox P Q ε)]⟩
end ChebyshevMeanEstimator
end Papers.arxiv_2503_11099
