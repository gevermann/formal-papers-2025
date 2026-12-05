module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_14347.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.ModEq
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming

/-!
# Lower Bounds for Threshold and Interval Distinguishers

Formalizes Sections 4.1–4.2 (`imposs.tex:8-178`) of Bogdanov, Chatterjee, Li, and Vasudevan,
*Decoding Balanced Linear Codes With Preprocessing* (`arXiv:2510.14347`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2510_14347.thresholdScore_abs_le` and
  `Papers.arxiv_2510_14347.thresholdScore_modeq`: magnitude and parity invariants of
  `ThresholdDistinguisher` scores (`imposs.tex:12-15, 160-175`).
* `Papers.arxiv_2510_14347.ThresholdDistinguisher.flipShifts`,
  `Papers.arxiv_2510_14347.ThresholdDistinguisher.subConst`, and
  `Papers.arxiv_2510_14347.ThresholdDistinguisher.prod`: algebraic closure operations on
  threshold distinguishers (`imposs.tex:161-177`).
* `Papers.arxiv_2510_14347.thresholdDistinguisher_not_decidesCorrectly`: lower bound for
  threshold distinguishers (`imposs.tex:20-23`, `the:imp_thr`).
* `Papers.arxiv_2510_14347.randomCode_dualMinDist_le_prob_le` and
  `Papers.arxiv_2510_14347.randomCode_thresholdDistinguisher_fail_prob_le`: random linear code
  dual-distance tail and threshold impossibility (`imposs.tex:25-30`, `cor:lower-random`).
* `Papers.arxiv_2510_14347.exists_thresholdDistinguisher_simulating_interval` and
  `Papers.arxiv_2510_14347.intervalDistinguisher_not_decidesCorrectly`: simulation of
  `k`-interval distinguishers by threshold distinguishers of size at most `(2N)^{k-1}`, and
  `k`-interval impossibility (`imposs.tex:142-178`, `the:int_dist`).

## Source correspondence

* `imposs.tex:12-15, 35` — `ThresholdDistinguisher` and score normalization.
* `imposs.tex:20-23, 34-53` — `the:imp_thr` (`thresholdDistinguisher_not_decidesCorrectly`).
* `imposs.tex:25-30` — `cor:lower-random` (`randomCode_dualMinDist_le_prob_le`,
  `randomCode_thresholdDistinguisher_fail_prob_le`).
* `imposs.tex:142-178` — `IntervalDistinguisher`, interval simulation lemma, and `the:int_dist`
  (`intervalDistinguisher_not_decidesCorrectly`).

## Formalization notes

* At `imposs.tex:25`, the prose writes "dual distance at most $d = n/(2\log(m))$" before the
  union-bound proof establishing that all but a $2^{-n/2}$ fraction of linear codes have dual
  distance strictly greater than $n/(2\log_2 m)$, matching `cor:lower-random`.
* At `imposs.tex:176`, the polynomial simulation uses at most $k - 1$ constant subtractions
  corresponding to the sign changes across $k$ intervals (`N' ≤ (2N)^{k-1}`). See
  `Papers/arxiv_2510_14347/README.md`.
-/

public section

namespace Papers.arxiv_2510_14347

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Matrix TauCeti

local instance instFactNatPrimeTwo_lb : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Threshold distinguishers and parity/score algebra -/

private lemma zmod_two_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
  decide

private def bitSign (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

private lemma bitSign_zero : bitSign 0 = 1 := rfl
private lemma bitSign_one : bitSign 1 = -1 := by decide

private lemma bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

private lemma bitSign_add_one (a : ZMod 2) : bitSign (a + 1) = -bitSign a := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

private lemma bitSign_abs (a : ZMod 2) : |bitSign a| = 1 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

private lemma bitSign_modeq_one (a : ZMod 2) : bitSign a ≡ 1 [ZMOD 2] := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

private lemma bitSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, bitSign_add, ih]

private lemma sum_modeq_card {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≡ 1 [ZMOD 2]) :
    ∑ i ∈ s, f i ≡ (s.card : ℤ) [ZMOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_succ,
      add_comm (s.card : ℤ) 1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma thresholdScore_eq_sum_bitSign {m N : ℕ} (D : ThresholdDistinguisher m N)
    (w : Fin m → ZMod 2) :
    thresholdScore D w = ∑ i : Fin N, bitSign (bitInner (D.rows i) w + D.shifts i) := by
  rw [thresholdScore_def]
  rfl

/-- The parity-correlation score of a size-`N` threshold distinguisher lies in `[-N, N]`. -/
lemma thresholdScore_abs_le {m N : ℕ} (D : ThresholdDistinguisher m N) (w : Fin m → ZMod 2) :
    |thresholdScore D w| ≤ (N : ℤ) := by
  rw [thresholdScore_eq_sum_bitSign]
  calc |∑ i : Fin N, bitSign (bitInner (D.rows i) w + D.shifts i)|
      ≤ ∑ i : Fin N, |bitSign (bitInner (D.rows i) w + D.shifts i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin N, (1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ bitSign_abs _
    _ = (N : ℤ) := by simp

/-- The parity-correlation score of a size-`N` threshold distinguisher has the same parity as
`N`. -/
lemma thresholdScore_modeq {m N : ℕ} (D : ThresholdDistinguisher m N) (w : Fin m → ZMod 2) :
    thresholdScore D w ≡ (N : ℤ) [ZMOD 2] := by
  rw [thresholdScore_eq_sum_bitSign]
  simpa using sum_modeq_card Finset.univ
    (fun i ↦ bitSign (bitInner (D.rows i) w + D.shifts i))
    fun i _ ↦ bitSign_modeq_one _

/-- Flip all affine shifts `b_i ↦ b_i + 1`, negate the threshold, and invert `acceptGe`;
this negates `thresholdScore` and preserves `thresholdEval`. -/
def ThresholdDistinguisher.flipShifts {m N : ℕ} (D : ThresholdDistinguisher m N) :
    ThresholdDistinguisher m N where
  rows := D.rows
  shifts := fun i ↦ D.shifts i + 1
  threshold := -D.threshold
  acceptGe := !D.acceptGe

@[simp]
lemma thresholdScore_flipShifts {m N : ℕ} (D : ThresholdDistinguisher m N)
    (w : Fin m → ZMod 2) :
    thresholdScore D.flipShifts w = -thresholdScore D w := by
  simp only [thresholdScore_eq_sum_bitSign, ThresholdDistinguisher.flipShifts]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_assoc, bitSign_add_one]

@[simp]
lemma thresholdEval_flipShifts {m N : ℕ} (D : ThresholdDistinguisher m N)
    (w : Fin m → ZMod 2) :
    thresholdEval D.flipShifts w = thresholdEval D w := by
  rw [thresholdEval_def, thresholdEval_def, thresholdScore_flipShifts, Int.cast_neg]
  dsimp only [ThresholdDistinguisher.flipShifts]
  by_cases h : D.acceptGe = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, neg_le_neg_iff]
  · have hfalse : D.acceptGe = false := Bool.eq_false_iff.mpr h
    simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true, neg_le_neg_iff]

/-- Subtract an integer constant `a` from the score of `D` by appending `|a|` zero rows with
shift `1` when `a ≥ 0` and shift `0` when `a < 0`. -/
def ThresholdDistinguisher.subConst {m N : ℕ} (D : ThresholdDistinguisher m N) (a : ℤ) :
    ThresholdDistinguisher m (N + a.natAbs) where
  rows := Fin.append D.rows (fun _ ↦ (0 : Fin m → ZMod 2))
  shifts := Fin.append D.shifts (fun _ ↦ if 0 ≤ a then 1 else 0)
  threshold := D.threshold - (a : ℝ)
  acceptGe := D.acceptGe

@[simp]
lemma thresholdScore_subConst {m N : ℕ} (D : ThresholdDistinguisher m N) (a : ℤ)
    (w : Fin m → ZMod 2) :
    thresholdScore (D.subConst a) w = thresholdScore D w - a := by
  rw [thresholdScore_eq_sum_bitSign, thresholdScore_eq_sum_bitSign]
  simp only [ThresholdDistinguisher.subConst]
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin N,
      bitSign (bitInner (Fin.append D.rows (fun _ ↦ (0 : Fin m → ZMod 2))
        (Fin.castAdd a.natAbs i)) w +
        Fin.append D.shifts (fun _ ↦ if 0 ≤ a then 1 else 0) (Fin.castAdd a.natAbs i))) =
      ∑ i : Fin N, bitSign (bitInner (D.rows i) w + D.shifts i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
  have h2 : (∑ j : Fin a.natAbs,
      bitSign (bitInner (Fin.append D.rows (fun _ ↦ (0 : Fin m → ZMod 2))
        (Fin.natAdd N j)) w +
        Fin.append D.shifts (fun _ ↦ if 0 ≤ a then 1 else 0) (Fin.natAdd N j))) = -a := by
    have hterm : ∀ j : Fin a.natAbs,
        bitSign (bitInner (Fin.append D.rows (fun _ ↦ (0 : Fin m → ZMod 2))
          (Fin.natAdd N j)) w +
          Fin.append D.shifts (fun _ ↦ if 0 ≤ a then 1 else 0) (Fin.natAdd N j)) =
          if 0 ≤ a then -1 else 1 := by
      intro j
      simp only [Fin.append_right, bitInner_zero_left, zero_add]
      split_ifs <;> [exact bitSign_one; exact bitSign_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    split_ifs with ha
    · have := Int.natAbs_of_nonneg ha; linarith
    · have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge ha); linarith
  rw [h1, h2]; ring

/-- XOR-product of two threshold distinguishers `D₁` and `D₂`, whose score is
`thresholdScore D₁ w * thresholdScore D₂ w`. -/
def ThresholdDistinguisher.prod {m N₁ N₂ : ℕ}
    (D₁ : ThresholdDistinguisher m N₁) (D₂ : ThresholdDistinguisher m N₂) :
    ThresholdDistinguisher m (N₁ * N₂) where
  rows k := D₁.rows (finProdFinEquiv.symm k).1 + D₂.rows (finProdFinEquiv.symm k).2
  shifts k := D₁.shifts (finProdFinEquiv.symm k).1 + D₂.shifts (finProdFinEquiv.symm k).2
  threshold := 1
  acceptGe := true

@[simp]
lemma thresholdScore_prod {m N₁ N₂ : ℕ}
    (D₁ : ThresholdDistinguisher m N₁) (D₂ : ThresholdDistinguisher m N₂)
    (w : Fin m → ZMod 2) :
    thresholdScore (D₁.prod D₂) w = thresholdScore D₁ w * thresholdScore D₂ w := by
  rw [thresholdScore_eq_sum_bitSign, thresholdScore_eq_sum_bitSign,
    thresholdScore_eq_sum_bitSign]
  simp only [ThresholdDistinguisher.prod]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bitInner_add_left]
  have hrearr : (bitInner (D₁.rows i) w + bitInner (D₂.rows j) w) +
      (D₁.shifts i + D₂.shifts j) =
      (bitInner (D₁.rows i) w + D₁.shifts i) + (bitInner (D₂.rows j) w + D₂.shifts j) := by
    ring
  rw [hrearr, bitSign_add]

/-! ### Noise measure, Fourier expectations, and threshold lower bound (`the:imp_thr`) -/

private lemma measurableSingletonClass_bitMatrix_lb (m n : ℕ) :
    MeasurableSingletonClass (Matrix (Fin m) (Fin n) (ZMod 2)) where
  measurableSet_singleton C := by
    have h : ({C} : Set (Matrix (Fin m) (Fin n) (ZMod 2))) =
        (Matrix.ofMeasurableEquiv (Fin m) (Fin n) (ZMod 2)).symm ⁻¹' {Matrix.of.symm C} := by
      ext M
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Matrix.ofMeasurableEquiv_symm_apply]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j⟩
    rw [h]
    exact (measurableSet_singleton _).preimage
      (Matrix.ofMeasurableEquiv (Fin m) (Fin n) (ZMod 2)).symm.measurable

private lemma measurable_mulVec_bitMatrix_lb (m n : ℕ) (x : Fin n → ZMod 2) :
    Measurable (fun C : Matrix (Fin m) (Fin n) (ZMod 2) ↦ C *ᵥ x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have heq : (fun C : Matrix (Fin m) (Fin n) (ZMod 2) ↦ (C *ᵥ x) i) =
      (fun row : Fin n → ZMod 2 ↦ ∑ j : Fin n, row j * x j) ∘
        (fun C : Matrix (Fin m) (Fin n) (ZMod 2) ↦ fun j ↦ C i j) := by
    funext C; simp [mulVec, dotProduct]
  rw [heq]
  exact (measurable_of_countable _).comp
    (measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := i) (j := j))

private lemma integral_finset_sum_finite {α ι : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → α → ℝ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma integral_const_add_mul_indicator {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (c d : ℝ) (S : Set α) :
    ∫ a, (c + d * S.indicator (fun _ ↦ (1 : ℝ)) a) ∂μ = c + d * μ.real S := by
  have hind : S.indicator (fun _ ↦ (1 : ℝ)) = S.indicator 1 := rfl
  rw [integral_add (integrable_const _)
    (((integrable_const (1 : ℝ)).indicator (Set.toFinite _).measurableSet).const_mul _),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, hind, integral_indicator_one (Set.toFinite _).measurableSet]

private noncomputable def bernoulliBitPMF (p : unitInterval) : PMF (ZMod 2) :=
  PMF.ofFintype (fun z : ZMod 2 ↦
    if z = 0 then ENNReal.ofReal (1 - (p : ℝ)) else ENNReal.ofReal (p : ℝ)) (by
    have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hz, Finset.sum_pair (by decide)]
    simp only [↓reduceIte, one_ne_zero]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2) p.2.1]; simp)

private lemma bernoulliBitPMF_apply (p : unitInterval) (z : ZMod 2) :
    bernoulliBitPMF p z =
      if z = 0 then ENNReal.ofReal (1 - (p : ℝ)) else ENNReal.ofReal (p : ℝ) :=
  PMF.ofFintype_apply _ z

private noncomputable def bernoulliVecMeasure (m : ℕ) (p : unitInterval) :
    Measure (Fin m → ZMod 2) :=
  Measure.pi (fun _ : Fin m ↦ (bernoulliBitPMF p).toMeasure)

private instance (p : unitInterval) : IsProbabilityMeasure (bernoulliBitPMF p).toMeasure :=
  PMF.toMeasure.isProbabilityMeasure (bernoulliBitPMF p)

private instance (m : ℕ) (p : unitInterval) : IsProbabilityMeasure (bernoulliVecMeasure m p) := by
  dsimp only [bernoulliVecMeasure]; infer_instance

private lemma uniformBitMeasure_real_singleton (a : ZMod 2) :
    uniformBitMeasure.real {a} = (1 / 2 : ℝ) := by
  have hs := uniformVecMeasure_real_singleton 1 (fun _ ↦ a)
  rw [uniformVecMeasure_eq_pi 1, measureReal_def] at hs
  have hp : (Measure.pi fun _ : Fin 1 ↦ uniformBitMeasure) {fun _ ↦ a} =
      uniformBitMeasure {a} := by
    rw [show ({fun _ : Fin 1 ↦ a} : Set (Fin 1 → ZMod 2)) =
        Set.pi Set.univ (fun _ ↦ {a}) by ext f; simp [funext_iff]]
    rw [Measure.pi_pi]; simp
  have hpow : (2 : ℝ) ^ (-((1 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [hp, ← measureReal_def, hpow] at hs
  exact hs

private lemma integral_bitSign_bitInner_uniform {m : ℕ} (u : Fin m → ZMod 2) :
    ∫ v : Fin m → ZMod 2, (bitSign (bitInner u v) : ℝ) ∂(uniformVecMeasure m) =
      if u = 0 then 1 else 0 := by
  rw [uniformVecMeasure_eq_pi]
  have hprod : (fun v : Fin m → ZMod 2 ↦ (bitSign (bitInner u v) : ℝ)) =
      fun v ↦ ∏ i : Fin m, (bitSign (u i * v i) : ℝ) := by
    funext v; rw [bitInner_def, dotProduct, bitSign_sum, Int.cast_prod]
  rw [hprod, integral_fintype_prod_eq_prod (fun i a ↦ (bitSign (u i * a) : ℝ))]
  have hbit : ∫ a : ZMod 2, (bitSign a : ℝ) ∂uniformBitMeasure = 0 := by
    rw [integral_fintype Integrable.of_finite]
    have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hz, Finset.sum_pair (by decide)]
    simp [smul_eq_mul, uniformBitMeasure_real_singleton, bitSign_zero, bitSign_one]
  have hcoord : ∀ i : Fin m,
      (∫ a : ZMod 2, (bitSign (u i * a) : ℝ) ∂uniformBitMeasure) =
        if u i = 0 then 1 else 0 := by
    intro i
    rcases zmod_two_eq_zero_or_one (u i) with hi | hi
    · simp [hi, bitSign_zero]
    · simp [hi, hbit]
  simp_rw [hcoord]
  by_cases hu : u = 0
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)

private lemma sum_bitSign_bitInner_eq {n : ℕ} (y : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, (bitSign (bitInner y x) : ℝ) =
      if y = 0 then (2 : ℝ) ^ n else 0 := by
  have hint := integral_bitSign_bitInner_uniform y
  rw [integral_fintype Integrable.of_finite] at hint
  have hterm : ∀ x : Fin n → ZMod 2,
      ((uniformVecMeasure n).real {x}) • (bitSign (bitInner y x) : ℝ) =
        (2 : ℝ) ^ (-(n : ℝ)) * (bitSign (bitInner y x) : ℝ) := fun x ↦ by
    rw [smul_eq_mul, uniformVecMeasure_real_singleton]
  simp_rw [hterm, ← Finset.mul_sum] at hint
  have h2 : (2 : ℝ) ^ (-(n : ℝ)) ≠ 0 := by positivity
  have h2inv : ((2 : ℝ) ^ (-(n : ℝ)))⁻¹ = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n, Real.rpow_neg two_pos.le, inv_inv]
  by_cases hy : y = 0
  · subst hy
    simp only [↓reduceIte] at hint ⊢
    have hmul := congrArg (((2 : ℝ) ^ (-(n : ℝ)))⁻¹ * ·) hint
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul, mul_one, h2inv] at hmul
    exact hmul
  · simp only [ite_eq_right_iff.mpr (fun eq ↦ absurd eq hy)] at hint ⊢
    exact (mul_eq_zero.mp hint).resolve_left h2

private lemma integral_bitSign_bitInner_bernoulli {m : ℕ} (p : unitInterval)
    (h : Fin m → ZMod 2) :
    ∫ e : Fin m → ZMod 2, (bitSign (bitInner h e) : ℝ) ∂(bernoulliVecMeasure m p) =
      (1 - 2 * (p : ℝ)) ^ hammingNorm h := by
  rw [bernoulliVecMeasure]
  have hprod : (fun e : Fin m → ZMod 2 ↦ (bitSign (bitInner h e) : ℝ)) =
      fun e ↦ ∏ i : Fin m, (bitSign (h i * e i) : ℝ) := by
    funext e; rw [bitInner_def, dotProduct, bitSign_sum, Int.cast_prod]
  rw [hprod, integral_fintype_prod_eq_prod (fun i a ↦ (bitSign (h i * a) : ℝ))]
  have hbit : ∫ a : ZMod 2, (bitSign a : ℝ) ∂(bernoulliBitPMF p).toMeasure = 1 - 2 * (p : ℝ) := by
    rw [integral_fintype Integrable.of_finite]
    have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hz, Finset.sum_pair (by decide)]
    simp only [smul_eq_mul, measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      bernoulliBitPMF_apply, ↓reduceIte, one_ne_zero, bitSign_zero, bitSign_one,
      Int.cast_one, Int.cast_neg]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), ENNReal.toReal_ofReal p.2.1]; ring
  have hcoord : ∀ i : Fin m,
      (∫ a : ZMod 2, (bitSign (h i * a) : ℝ) ∂(bernoulliBitPMF p).toMeasure) =
        if h i = 0 then (1 : ℝ) else 1 - 2 * (p : ℝ) := by
    intro i; rcases zmod_two_eq_zero_or_one (h i) with hi | hi <;> simp [hi, bitSign_zero, hbit]
  simp_rw [hcoord, TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm, one_pow, one_mul]

private lemma bernoulliVecMeasure_far_prob_le {m : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let p : unitInterval := ⟨η / 2, by linarith, by linarith⟩
    (bernoulliVecMeasure m p).real {e : Fin m → ZMod 2 | η * (m : ℝ) < (hammingNorm e : ℝ)} ≤
      Real.exp (-η * (m : ℝ) / 6) := by
  classical
  intro p
  let p_vec : Fin m → PMF (ZMod 2) := fun _ ↦ bernoulliBitPMF p
  let score : Fin m → ZMod 2 → ℝ := fun _ a ↦ if a = 1 then 1 else 0
  have hscore : ∀ (i : Fin m) (a : ZMod 2), a ∈ (p_vec i).support → score i a ∈ Set.Icc 0 1 := by
    intro _ a _
    dsimp [score]
    split_ifs <;> constructor <;> norm_num
  have hwt : ∀ e : Fin m → ZMod 2, (hammingNorm e : ℝ) = ∑ i : Fin m, score i (e i) := by
    intro e
    rw [TauCeti.hammingNorm_eq_card_toFinset_support]
    have hsub : (Function.support e).toFinset = Finset.univ.filter (fun i : Fin m ↦ e i = 1) := by
      ext i
      simp only [Set.mem_toFinset, Function.mem_support, ne_eq, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases zmod_two_eq_zero_or_one (e i) with h | h <;> simp [h]
    rw [hsub, Finset.card_filter, Nat.cast_sum]
    simp [score]
  have hmean : ∑ i : Fin m, ∑ a : ZMod 2, (p_vec i a).toReal * score i a ≤
      (p : ℝ) * (m : ℝ) := by
    have hcoord : ∀ i : Fin m,
        ∑ a : ZMod 2, (p_vec i a).toReal * score i a = (p : ℝ) := fun i ↦ by
      have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hz, Finset.sum_pair (by decide)]
      simp only [p_vec, score, bernoulliBitPMF_apply, ↓reduceIte, one_ne_zero, zero_ne_one,
        mul_zero, mul_one, zero_add]
      exact ENNReal.toReal_ofReal p.2.1
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  have hcher := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one p_vec score hscore
    hmean zero_le_one le_rfl
  let S : Set (Fin m → ZMod 2) := {e | η * (m : ℝ) < (hammingNorm e : ℝ)}
  let E : Set (Fin m → ZMod 2) := {e | (1 + 1) * ((p : ℝ) * (m : ℝ)) ≤ ∑ i, score i (e i)}
  have hsub_E : S ⊆ E := by
    intro e he
    change η * (m : ℝ) < (hammingNorm e : ℝ) at he
    change (1 + 1) * ((p : ℝ) * (m : ℝ)) ≤ ∑ i, score i (e i)
    rw [← hwt e]
    dsimp [p]
    linarith
  have hmeas_eq : (bernoulliVecMeasure m p).real E =
      ((Cslib.Probability.PMF.pi p_vec).toOuterMeasure E).toReal := by
    rw [bernoulliVecMeasure, show (fun _ : Fin m ↦ (bernoulliBitPMF p).toMeasure) =
      (fun i : Fin m ↦ (p_vec i).toMeasure) from rfl,
      ← Cslib.Probability.PMF.toMeasure_pi p_vec, measureReal_def,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite E).measurableSet]
  have hrate : -(1 ^ 2 * ((p : ℝ) * (m : ℝ)) / 3) = -η * (m : ℝ) / 6 := by
    dsimp [p]; ring
  calc (bernoulliVecMeasure m p).real S
      ≤ (bernoulliVecMeasure m p).real E := measureReal_mono hsub_E
    _ = ((Cslib.Probability.PMF.pi p_vec).toOuterMeasure E).toReal := hmeas_eq
    _ ≤ Real.exp (-(1 ^ 2 * ((p : ℝ) * (m : ℝ)) / 3)) := hcher
    _ = Real.exp (-η * (m : ℝ) / 6) := congrArg Real.exp hrate

private lemma map_add_right_uniformVecMeasure (m : ℕ) (v : Fin m → ZMod 2) :
    (uniformVecMeasure m).map (fun r ↦ r + v) = uniformVecMeasure m := by
  apply Measure.ext_of_singleton
  intro u
  have hpre : (fun r : Fin m → ZMod 2 ↦ r + v) ⁻¹' {u} = {u - v} := by
    ext r; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact eq_sub_iff_add_eq.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u), hpre]
  have hs : (uniformVecMeasure m).real {u - v} = (uniformVecMeasure m).real {u} := by
    rw [uniformVecMeasure_real_singleton, uniformVecMeasure_real_singleton]
  simp only [measureReal_def] at hs
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hs

private lemma uniformVecMeasure_not_isBetaSeparated_prob_lt {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    let β := 3 * Real.sqrt ((n : ℝ) / (m : ℝ))
    (uniformVecMeasure m).real {r : Fin m → ZMod 2 | ¬ IsBetaSeparated β (codeOfMatrix C) r} <
      2 * Real.exp (-3 * (n : ℝ)) := by
  intro β
  have hβ : 0 ≤ β := by positivity
  have hsub : {r : Fin m → ZMod 2 | ¬ IsBetaSeparated β (codeOfMatrix C) r} ⊆
      ⋃ x : Fin n → ZMod 2, {r | ¬ IsBalancedVec β (r + C *ᵥ x)} := by
    intro r hr
    change ¬ IsBetaSeparated β (codeOfMatrix C) r at hr
    rw [isBetaSeparated_def, not_forall] at hr
    obtain ⟨v, hv⟩ := hr; rw [not_imp] at hv
    obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff C v).mp hv.1
    exact Set.mem_iUnion.mpr ⟨x, hv.2⟩
  have hunion : (uniformVecMeasure m).real
      {r | ¬ IsBetaSeparated β (codeOfMatrix C) r} ≤
      ∑ x : Fin n → ZMod 2, (uniformVecMeasure m).real {r | ¬ IsBalancedVec β (r + C *ᵥ x)} := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _))
  have hterm : ∀ x : Fin n → ZMod 2,
      (uniformVecMeasure m).real {r | ¬ IsBalancedVec β (r + C *ᵥ x)} ≤
        2 * Real.exp (-β ^ 2 * (m : ℝ) / 2) := by
    intro x
    have hmap : (uniformVecMeasure m).real {r | ¬ IsBalancedVec β (r + C *ᵥ x)} =
        (uniformVecMeasure m).real {r | ¬ IsBalancedVec β r} := by
      conv_rhs => rw [← map_add_right_uniformVecMeasure m (C *ᵥ x)]
      simp only [measureReal_def]
      rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]; rfl
    rw [hmap]
    exact uniformVec_not_isBalanced_prob_le hm hβ
  have hsum_le : (uniformVecMeasure m).real {r | ¬ IsBetaSeparated β (codeOfMatrix C) r} ≤
      (2 : ℝ) ^ n * (2 * Real.exp (-β ^ 2 * (m : ℝ) / 2)) := by
    refine hunion.trans ((Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; rfl
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbeta_sq : -β ^ 2 * (m : ℝ) / 2 = -(9 / 2 : ℝ) * (n : ℝ) := by
    dsimp [β]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm0.ne']; ring
  have h2n : (2 : ℝ) ^ n * (2 * Real.exp (-β ^ 2 * (m : ℝ) / 2)) =
      2 * Real.exp ((Real.log 2 - 9 / 2) * (n : ℝ)) := by
    rw [hbeta_sq, ← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos two_pos,
      mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hlog : Real.log 2 - 9 / 2 < -3 := by linarith [Real.log_two_lt_d9]
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp_lt : 2 * Real.exp ((Real.log 2 - 9 / 2) * (n : ℝ)) < 2 * Real.exp (-3 * (n : ℝ)) := by
    nlinarith [Real.exp_strictMono (show (Real.log 2 - 9 / 2) * (n : ℝ) < -3 * (n : ℝ) by
      nlinarith)]
  exact (hsum_le.trans_eq h2n).trans_lt hexp_lt

private lemma exists_isBetaSeparated_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    let β := 3 * Real.sqrt ((n : ℝ) / (m : ℝ))
    ∃ r : Fin m → ZMod 2, IsBetaSeparated β (codeOfMatrix C) r := by
  intro β
  have hprob := uniformVecMeasure_not_isBetaSeparated_prob_lt hm hn C
  have hexp : 2 * Real.exp (-3 * (n : ℝ)) < 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : Real.exp (-3 * (n : ℝ)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    have hexp1 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]; nlinarith [sq_nonneg (Real.exp 1 - 2)]
    have hinv : Real.exp (-3) < 1 / 8 := by
      rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 3)).mpr (by linarith)
    linarith
  have hlt1 := hprob.trans hexp
  by_contra hall
  push Not at hall
  have heq : {r : Fin m → ZMod 2 | ¬ IsBetaSeparated β (codeOfMatrix C) r} = Set.univ := by
    ext r; simp [hall r]
  rw [heq, measureReal_def, measure_univ, ENNReal.toReal_one] at hlt1
  linarith

private lemma integral_row_noise_sub_uniform {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : Fin m → ZMod 2) (b : ZMod 2) :
    let p : unitInterval := ⟨η / 2, by linarith, by linarith⟩
    let μw := (uniformVecMeasure n).prod (bernoulliVecMeasure m p)
    ∫ xe : (Fin n → ZMod 2) × (Fin m → ZMod 2),
        (bitSign (bitInner h (C *ᵥ xe.1 + xe.2) + b) : ℝ) ∂μw ≤
      (∫ r : Fin m → ZMod 2, (bitSign (bitInner h r + b) : ℝ) ∂(uniformVecMeasure m)) +
        Real.exp (-η * (dualMinDist C : ℝ)) := by
  intro p μw
  have hsplit_w : (fun xe : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦
      (bitSign (bitInner h (C *ᵥ xe.1 + xe.2) + b) : ℝ)) =
      fun xe ↦ ((bitSign b : ℝ) * (bitSign (bitInner (Cᵀ *ᵥ h) xe.1) : ℝ)) *
        (bitSign (bitInner h xe.2) : ℝ) := by
    funext xe
    rw [bitInner_add_right]
    have hb : bitInner h (C *ᵥ xe.1) = bitInner (Cᵀ *ᵥ h) xe.1 := by
      rw [bitInner_def, bitInner_def, dotProduct_mulVec, mulVec_transpose]
    rw [hb, add_assoc, bitSign_add, bitSign_add]; push_cast; ring
  have hint_w : ∫ xe, (bitSign (bitInner h (C *ᵥ xe.1 + xe.2) + b) : ℝ) ∂μw =
      ((bitSign b : ℝ) * (if Cᵀ *ᵥ h = 0 then (1 : ℝ) else 0)) *
        (1 - 2 * (p : ℝ)) ^ hammingNorm h := by
    rw [hsplit_w, integral_prod_mul
      (fun x ↦ (bitSign b : ℝ) * (bitSign (bitInner (Cᵀ *ᵥ h) x) : ℝ))
      (fun e ↦ (bitSign (bitInner h e) : ℝ)),
      integral_const_mul, integral_bitSign_bitInner_uniform, integral_bitSign_bitInner_bernoulli]
  have hint_r : ∫ r : Fin m → ZMod 2, (bitSign (bitInner h r + b) : ℝ) ∂(uniformVecMeasure m) =
      (bitSign b : ℝ) * (if h = 0 then (1 : ℝ) else 0) := by
    have hsplit_r : (fun r : Fin m → ZMod 2 ↦ (bitSign (bitInner h r + b) : ℝ)) =
        fun r ↦ (bitSign b : ℝ) * (bitSign (bitInner h r) : ℝ) := by
      funext r; rw [add_comm, bitSign_add]; push_cast; rfl
    rw [hsplit_r, integral_const_mul, integral_bitSign_bitInner_uniform]
  rw [hint_w, hint_r, show 1 - 2 * (p : ℝ) = 1 - η by dsimp [p]; ring]
  by_cases hh0 : h = 0
  · subst hh0
    simp only [mulVec_zero, ↓reduceIte, mul_one, hammingNorm_zero, pow_zero]
    linarith [Real.exp_pos (-η * (dualMinDist C : ℝ))]
  · rw [ite_eq_right_iff.mpr fun eq ↦ absurd eq hh0, mul_zero, zero_add]
    by_cases hdual : h ∈ dualCodeOfMatrix C
    · have hCt : Cᵀ *ᵥ h = 0 := (mem_dualCodeOfMatrix_iff_transpose_mulVec C h).mp hdual
      simp only [hCt, ↓reduceIte, mul_one]
      have h1eta0 : 0 ≤ 1 - η := sub_nonneg.mpr hη1
      have hpow_le : (1 - η) ^ hammingNorm h ≤ (1 - η) ^ dualMinDist C :=
        pow_le_pow_of_le_one h1eta0 (sub_le_self 1 hη0) (dualMinDist_le_hammingNorm hdual hh0)
      have hexp_pow : (1 - η) ^ dualMinDist C ≤ Real.exp (-η * (dualMinDist C : ℝ)) := by
        calc (1 - η) ^ dualMinDist C
            ≤ (Real.exp (-η)) ^ dualMinDist C :=
              pow_le_pow_left₀ h1eta0 (by linarith [Real.add_one_le_exp (-η)]) _
          _ = Real.exp (-η * (dualMinDist C : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have hbs : (bitSign b : ℝ) ≤ 1 := by
        rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp [bitSign_zero, bitSign_one]
      calc (bitSign b : ℝ) * (1 - η) ^ hammingNorm h
          ≤ 1 * (1 - η) ^ hammingNorm h :=
            mul_le_mul_of_nonneg_right hbs (pow_nonneg h1eta0 _)
        _ = (1 - η) ^ hammingNorm h := one_mul _
        _ ≤ (1 - η) ^ dualMinDist C := hpow_le
        _ ≤ Real.exp (-η * (dualMinDist C : ℝ)) := hexp_pow
    · have hCt : Cᵀ *ᵥ h ≠ 0 := by rwa [mem_dualCodeOfMatrix_iff_transpose_mulVec C h] at hdual
      simp only [ite_eq_right_iff.mpr fun eq ↦ absurd eq hCt, mul_zero, zero_mul]
      exact (Real.exp_pos _).le

/-- **Threshold distinguisher lower bound**:
For `0 < m`, `0 < n`, `0 < η ≤ 1`, `β = 3 * √(n / m)`, and any binary generator matrix
`C : Matrix (Fin m) (Fin n) (ZMod 2)` with dual minimum distance `d = dualMinDist C`, no
threshold distinguisher of size `N ≤ (1/7) * exp (min (η * d / 6) (3 * n))` correctly decides
between `η`-close and `β`-separated words for `codeOfMatrix C`. -/
theorem thresholdDistinguisher_not_decidesCorrectly {m n N : ℕ} {η : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (hN : (N : ℝ) ≤ (1 / 7 : ℝ) *
      Real.exp (min (η * (dualMinDist C : ℝ) / 6) (3 * (n : ℝ))))
    (D : ThresholdDistinguisher m N) :
    ¬ DecidesCorrectly (3 * Real.sqrt ((n : ℝ) / (m : ℝ))) η C D := by
  intro hdec
  set β := 3 * Real.sqrt ((n : ℝ) / (m : ℝ))
  rcases (decidesCorrectly_def β η C D).mp hdec with ⟨hdec1, hdec2⟩
  have h0_close : IsEtaClose η (codeOfMatrix C) 0 := by
    rw [isEtaClose_iff_exists]
    refine ⟨0, (codeOfMatrix C).zero_mem, ?_⟩
    simp only [add_zero, hammingNorm_zero, Nat.cast_zero]; positivity
  obtain ⟨r₀, hr₀⟩ := exists_isBetaSeparated_of_pos hm hn C
  by_cases hN0 : N = 0
  · subst hN0
    have hconst : thresholdEval D r₀ = thresholdEval D 0 := by
      rw [thresholdEval_def, thresholdEval_def]
      have hsc : ∀ w, thresholdScore D w = 0 := fun w ↦ by rw [thresholdScore_def]; simp
      rw [hsc r₀, hsc 0]
    rw [hdec1 0 h0_close, hdec2 r₀ hr₀] at hconst
    exact Bool.false_ne_true hconst
  · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    let D' : ThresholdDistinguisher m N := if D.acceptGe then D else D.flipShifts
    have hD'_acc : D'.acceptGe = true := by
      dsimp [D']; split_ifs with h <;> [exact h; simp [ThresholdDistinguisher.flipShifts, h]]
    have hD'_eval : ∀ w, thresholdEval D' w = thresholdEval D w := fun w ↦ by
      dsimp [D']; split_ifs <;> simp
    have hdec'1 : ∀ w, IsEtaClose η (codeOfMatrix C) w → thresholdEval D' w = true :=
      fun w hw ↦ (hD'_eval w).trans (hdec1 w hw)
    have hdec'2 : ∀ w, IsBetaSeparated β (codeOfMatrix C) w → thresholdEval D' w = false :=
      fun w hw ↦ (hD'_eval w).trans (hdec2 w hw)
    let k : ℤ := Int.ceil D'.threshold
    have hclose_ge : ∀ w, IsEtaClose η (codeOfMatrix C) w → k ≤ thresholdScore D' w := fun w hw ↦
      Int.ceil_le.mpr ((thresholdEval_acceptGe_true D' hD'_acc w).mp (hdec'1 w hw))
    have hsep_le : ∀ w, IsBetaSeparated β (codeOfMatrix C) w → thresholdScore D' w ≤ k - 1 := by
      intro w hw
      have hfalse := hdec'2 w hw
      have hnot : ¬ D'.threshold ≤ (thresholdScore D' w : ℝ) := fun hle ↦ by
        rw [(thresholdEval_acceptGe_true D' hD'_acc w).mpr hle] at hfalse; cases hfalse
      have hlt : (thresholdScore D' w : ℝ) < D'.threshold := lt_of_not_ge hnot
      have hk_lt : thresholdScore D' w < k := by
        by_contra hge; push Not at hge
        have : (k : ℝ) ≤ (thresholdScore D' w : ℝ) := by exact_mod_cast hge
        linarith [Int.le_ceil D'.threshold]
      omega
    have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (hclose_ge 0 h0_close).trans (abs_le.mp (thresholdScore_abs_le D' 0)).2
    have hneg_N_le_k1 : -(N : ℝ) ≤ (k - 1 : ℝ) := by
      exact_mod_cast (abs_le.mp (thresholdScore_abs_le D' r₀)).1.trans (hsep_le r₀ hr₀)
    let p : unitInterval := ⟨η / 2, by linarith, by linarith⟩
    let μw := (uniformVecMeasure n).prod (bernoulliVecMeasure m p)
    have hscore_sum : ∀ w, (thresholdScore D' w : ℝ) =
        ∑ i : Fin N, (bitSign (bitInner (D'.rows i) w + D'.shifts i) : ℝ) := fun w ↦ by
      rw [thresholdScore_eq_sum_bitSign, Int.cast_sum]
    have hE_diff : ∫ xe, (thresholdScore D' (C *ᵥ xe.1 + xe.2) : ℝ) ∂μw ≤
        (∫ r, (thresholdScore D' r : ℝ) ∂(uniformVecMeasure m)) +
          (N : ℝ) * Real.exp (-η * (dualMinDist C : ℝ)) := by
      simp_rw [hscore_sum]
      rw [integral_finset_sum_finite μw, integral_finset_sum_finite (uniformVecMeasure m)]
      have hsum_le : ∑ i : Fin N,
          ∫ xe, (bitSign (bitInner (D'.rows i) (C *ᵥ xe.1 + xe.2) + D'.shifts i) : ℝ) ∂μw ≤
          ∑ i : Fin N, ((∫ r, (bitSign (bitInner (D'.rows i) r + D'.shifts i) : ℝ)
            ∂(uniformVecMeasure m)) + Real.exp (-η * (dualMinDist C : ℝ))) :=
        Finset.sum_le_sum fun i _ ↦
          integral_row_noise_sub_uniform C hη0.le hη1 (D'.rows i) (D'.shifts i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
      exact hsum_le
    let FAR : Set ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
      {xe | η * (m : ℝ) < (hammingNorm xe.2 : ℝ)}
    have hFAR_prob : μw.real FAR ≤ Real.exp (-η * (m : ℝ) / 6) := by
      have hset : FAR = Set.univ ×ˢ {e : Fin m → ZMod 2 | η * (m : ℝ) < (hammingNorm e : ℝ)} := by
        ext xe; simp [FAR]
      rw [hset, measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
      exact bernoulliVecMeasure_far_prob_le hη0.le hη1
    have hpt_w : ∀ xe : (Fin n → ZMod 2) × (Fin m → ZMod 2),
        (k : ℝ) + (-2 * (N : ℝ)) * FAR.indicator (fun _ ↦ (1 : ℝ)) xe ≤
          (thresholdScore D' (C *ᵥ xe.1 + xe.2) : ℝ) := by
      intro xe
      have hmin : -(N : ℝ) ≤ (thresholdScore D' (C *ᵥ xe.1 + xe.2) : ℝ) := by
        exact_mod_cast (abs_le.mp (thresholdScore_abs_le D' _)).1
      by_cases hxe : xe ∈ FAR
      · simp only [Set.indicator_of_mem hxe, mul_one]; linarith
      · simp only [Set.indicator_of_notMem hxe, mul_zero, add_zero]
        have hclose : IsEtaClose η (codeOfMatrix C) (C *ᵥ xe.1 + xe.2) := by
          rw [isEtaClose_iff_exists]
          refine ⟨C *ᵥ xe.1, (mem_codeOfMatrix_iff C _).mpr ⟨xe.1, rfl⟩, ?_⟩
          have hadd : C *ᵥ xe.1 + (C *ᵥ xe.1 + xe.2) = xe.2 := by
            ext i; simp only [Pi.add_apply]
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          simpa [hadd] using le_of_not_gt hxe
        exact_mod_cast hclose_ge _ hclose
    have hE_w_lb : (k : ℝ) - 2 * (N : ℝ) * Real.exp (-η * (m : ℝ) / 6) ≤
        ∫ xe, (thresholdScore D' (C *ᵥ xe.1 + xe.2) : ℝ) ∂μw := by
      have hint_lb := integral_mono (μ := μw) Integrable.of_finite Integrable.of_finite hpt_w
      rw [integral_const_add_mul_indicator] at hint_lb
      nlinarith
    let SEP_bar : Set (Fin m → ZMod 2) := {r | ¬ IsBetaSeparated β (codeOfMatrix C) r}
    have hSEP_prob : (uniformVecMeasure m).real SEP_bar < 2 * Real.exp (-3 * (n : ℝ)) :=
      uniformVecMeasure_not_isBetaSeparated_prob_lt hm hn C
    have hpt_r : ∀ r : Fin m → ZMod 2,
        (thresholdScore D' r : ℝ) ≤
          (k - 1 : ℝ) + 2 * (N : ℝ) * SEP_bar.indicator (fun _ ↦ (1 : ℝ)) r := by
      intro r
      have hmax : (thresholdScore D' r : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (abs_le.mp (thresholdScore_abs_le D' r)).2
      by_cases hr : r ∈ SEP_bar
      · simp only [Set.indicator_of_mem hr, mul_one]; linarith
      · simp only [Set.indicator_of_notMem hr, mul_zero, add_zero]
        exact_mod_cast hsep_le r (by by_contra hns; exact hr hns)
    have hE_r_ub : ∫ r, (thresholdScore D' r : ℝ) ∂(uniformVecMeasure m) <
        (k - 1 : ℝ) + 4 * (N : ℝ) * Real.exp (-3 * (n : ℝ)) := by
      have hint_ub := integral_mono (μ := uniformVecMeasure m)
        Integrable.of_finite Integrable.of_finite hpt_r
      rw [integral_const_add_mul_indicator] at hint_ub
      nlinarith
    have hcomb : 1 < (N : ℝ) * (Real.exp (-η * (dualMinDist C : ℝ)) +
        2 * Real.exp (-η * (m : ℝ) / 6) + 4 * Real.exp (-3 * (n : ℝ))) := by linarith
    set M := min (η * (dualMinDist C : ℝ) / 6) (3 * (n : ℝ))
    have he1 : Real.exp (-η * (dualMinDist C : ℝ)) ≤ Real.exp (-M) := by
      apply Real.exp_le_exp.mpr
      have : M ≤ η * (dualMinDist C : ℝ) / 6 := min_le_left _ _
      have : 0 ≤ η * (dualMinDist C : ℝ) := by positivity
      linarith
    have he2 : Real.exp (-η * (m : ℝ) / 6) ≤ Real.exp (-M) := by
      apply Real.exp_le_exp.mpr
      have h1 : M ≤ η * (dualMinDist C : ℝ) / 6 := min_le_left _ _
      have h2 : (dualMinDist C : ℝ) ≤ (m : ℝ) := by exact_mod_cast dualMinDist_le_m C
      have h3 : η * (dualMinDist C : ℝ) / 6 ≤ η * (m : ℝ) / 6 := by nlinarith
      linarith
    have he3 : Real.exp (-3 * (n : ℝ)) ≤ Real.exp (-M) :=
      Real.exp_le_exp.mpr (by linarith [min_le_right (η * (dualMinDist C : ℝ) / 6) (3 * (n : ℝ))])
    have hsum7 : Real.exp (-η * (dualMinDist C : ℝ)) +
        2 * Real.exp (-η * (m : ℝ) / 6) + 4 * Real.exp (-3 * (n : ℝ)) ≤
        7 * Real.exp (-M) := by linarith
    have hbound := mul_le_mul hN hsum7 (by positivity) (by positivity)
    have hcancel : ((1 / 7 : ℝ) * Real.exp M) * (7 * Real.exp (-M)) = 1 := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos M).ne']
    linarith

/-! ### Random linear codes (`cor:lower-random`) -/

/-- The number of nonzero binary strings of length `m` and Hamming weight at most `d₀` is at most
`m ^ d₀`. -/
lemma card_nonzero_hammingNorm_le_pow (m d₀ : ℕ) :
    (Finset.univ.filter (fun h : Fin m → ZMod 2 ↦ h ≠ 0 ∧ hammingNorm h ≤ d₀)).card ≤
      m ^ d₀ := by
  classical
  by_cases hd : d₀ = 0
  · subst hd
    have hempty : Finset.univ.filter
        (fun h : Fin m → ZMod 2 ↦ h ≠ 0 ∧ hammingNorm h ≤ 0) = ∅ := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, Nat.le_zero, hammingNorm_eq_zero]
      exact fun hne h0 ↦ hne h0
    rw [hempty, Finset.card_empty]; simp
  · let φ : (Fin d₀ → Fin m) → (Fin m → ZMod 2) :=
      fun f i ↦ if i ∈ Finset.image f Finset.univ then 1 else 0
    have hsub : Finset.univ.filter
        (fun h : Fin m → ZMod 2 ↦ h ≠ 0 ∧ hammingNorm h ≤ d₀) ⊆
        Finset.image φ Finset.univ := by
      intro h hh
      obtain ⟨hne, hwt⟩ := (Finset.mem_filter.mp hh).2
      let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ h i = 1)
      have hS_card : S.card = hammingNorm h := by
        rw [TauCeti.hammingNorm_eq_card_toFinset_support]
        congr 1; ext i
        simp only [Set.mem_toFinset, Function.mem_support, ne_eq, Finset.mem_filter,
          Finset.mem_univ, true_and, S]
        rcases zmod_two_eq_zero_or_one (h i) with hi | hi <;> simp [hi]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i₀, (zmod_two_eq_zero_or_one (h i₀)).resolve_left hi₀⟩
      let e := S.equivFin
      let f : Fin d₀ → Fin m := fun t ↦
        if ht : t.val < S.card then (e.symm ⟨t.val, ht⟩).1 else i₀
      refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
      ext i; dsimp [φ]
      have himg : i ∈ Finset.image f Finset.univ ↔ i ∈ S := by
        constructor
        · intro himg
          rw [Finset.mem_image] at himg
          obtain ⟨t, _, ht_eq⟩ := himg
          rw [← ht_eq]
          dsimp [f]
          split_ifs with ht
          · exact (e.symm ⟨t.val, ht⟩).2
          · exact hi₀_mem
        · intro hi
          let t0 := e ⟨i, hi⟩
          have ht0 : t0.val < d₀ := lt_of_lt_of_le t0.isLt (hS_card ▸ hwt)
          refine Finset.mem_image.mpr ⟨⟨t0.val, ht0⟩, Finset.mem_univ _, ?_⟩
          dsimp [f]
          split_ifs with hlt
          · exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)
          · exact absurd t0.isLt hlt
      rw [if_congr himg rfl rfl]
      split_ifs with hi
      · exact ((Finset.mem_filter.mp hi).2).symm
      · have hnot : h i ≠ 1 := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        exact ((zmod_two_eq_zero_or_one (h i)).resolve_right hnot).symm
    calc (Finset.univ.filter (fun h : Fin m → ZMod 2 ↦ h ≠ 0 ∧ hammingNorm h ≤ d₀)).card
        ≤ (Finset.image φ Finset.univ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d₀ → Fin m)).card := Finset.card_image_le
      _ = m ^ d₀ := by simp

/-- Each fixed nonzero `h : Fin m → ZMod 2` lies in `dualCodeOfMatrix C` with probability `2^{-n}`
under `uniformMatrixMeasure m n`. -/
lemma prob_mem_dualCodeOfMatrix_eq {m n : ℕ} {h : Fin m → ZMod 2} (hh : h ≠ 0) :
    (uniformMatrixMeasure m n).real {C : Matrix (Fin m) (Fin n) (ZMod 2) |
      h ∈ dualCodeOfMatrix C} = (2 : ℝ) ^ (-(n : ℝ)) := by
  classical
  let _ := measurableSingletonClass_bitMatrix_lb m n
  let S : Set (Matrix (Fin m) (Fin n) (ZMod 2)) := {C | h ∈ dualCodeOfMatrix C}
  have h_ind : ∀ C : Matrix (Fin m) (Fin n) (ZMod 2),
      S.indicator (fun _ ↦ (1 : ℝ)) C =
        (2 : ℝ) ^ (-(n : ℝ)) * ∑ x : Fin n → ZMod 2, (bitSign (bitInner h (C *ᵥ x)) : ℝ) := by
    intro C
    have hsum := sum_bitSign_bitInner_eq (Cᵀ *ᵥ h)
    have hinner : ∀ x : Fin n → ZMod 2, bitInner (Cᵀ *ᵥ h) x = bitInner h (C *ᵥ x) := fun x ↦ by
      rw [bitInner_def, bitInner_def, dotProduct_mulVec, mulVec_transpose]
    simp_rw [hinner] at hsum
    rw [hsum]
    by_cases hC : C ∈ S
    · have hCt : Cᵀ *ᵥ h = 0 := (mem_dualCodeOfMatrix_iff_transpose_mulVec C h).mp hC
      rw [Set.indicator_of_mem hC, ite_eq_left_iff.mpr (fun hne ↦ absurd hCt hne),
        ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    · have hCt : Cᵀ *ᵥ h ≠ 0 := fun heq ↦
        hC ((mem_dualCodeOfMatrix_iff_transpose_mulVec C h).mpr heq)
      rw [Set.indicator_of_notMem hC, ite_eq_right_iff.mpr (fun eq ↦ absurd eq hCt), mul_zero]
  have hint_lhs : ∫ C, S.indicator (fun _ ↦ (1 : ℝ)) C ∂(uniformMatrixMeasure m n) =
      (uniformMatrixMeasure m n).real S := by
    have h1 : S.indicator (fun _ ↦ (1 : ℝ)) = S.indicator 1 := rfl
    rw [h1, integral_indicator_one (Set.toFinite _).measurableSet]
  have hint_rhs : ∫ C, ((2 : ℝ) ^ (-(n : ℝ)) *
        ∑ x : Fin n → ZMod 2, (bitSign (bitInner h (C *ᵥ x)) : ℝ))
      ∂(uniformMatrixMeasure m n) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [integral_const_mul, integral_finset_sum_finite (uniformMatrixMeasure m n)]
    have hsum1 : ∑ x : Fin n → ZMod 2,
        ∫ C, (bitSign (bitInner h (C *ᵥ x)) : ℝ) ∂(uniformMatrixMeasure m n) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
      · simp [mulVec_zero, bitInner_zero_right, bitSign_zero]
      · intro x _ hx0
        have hmap := map_mulVec_uniformMatrixMeasure (m := m) hx0
        have hmeas := measurable_mulVec_bitMatrix_lb m n x
        calc ∫ C, (bitSign (bitInner h (C *ᵥ x)) : ℝ) ∂(uniformMatrixMeasure m n)
            = ∫ v, (bitSign (bitInner h v) : ℝ)
                ∂((uniformMatrixMeasure m n).map (fun C ↦ C *ᵥ x)) := by
              rw [integral_map hmeas.aemeasurable
                (measurable_of_countable _).aestronglyMeasurable]
          _ = ∫ v, (bitSign (bitInner h v) : ℝ) ∂(uniformVecMeasure m) := by rw [hmap]
          _ = if h = 0 then 1 else 0 := integral_bitSign_bitInner_uniform h
          _ = 0 := ite_eq_right_iff.mpr fun eq ↦ absurd eq hh
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    rw [hsum1, mul_one]
  rw [← hint_lhs, ← hint_rhs]
  congr 1; funext C; exact h_ind C

/-- **Dual minimum distance tail bound for random linear codes**:
For `0 < n < m` (so `2 ≤ m`), the probability under `uniformMatrixMeasure m n` that
`dualMinDist C ≤ n / (2 * log₂ m)` is at most `2 ^ (-n / 2)` (so all but a `2 ^ (-n / 2)`
fraction of codes have dual distance strictly greater than, hence at least,
`n / (2 * log₂ m)`). -/
theorem randomCode_dualMinDist_le_prob_le {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    (uniformMatrixMeasure m n).real {C : Matrix (Fin m) (Fin n) (ZMod 2) |
      (dualMinDist C : ℝ) ≤ (n : ℝ) / (2 * Real.logb 2 (m : ℝ))} ≤
      (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  classical
  let _ := measurableSingletonClass_bitMatrix_lb m n
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_trans zero_lt_one hm1
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hlogb : 0 < Real.logb 2 (m : ℝ) := Real.logb_pos (by norm_num) hm1
  let B : ℝ := (n : ℝ) / (2 * Real.logb 2 (m : ℝ))
  let d₀ : ℕ := Nat.floor B
  let S : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter fun h : Fin m → ZMod 2 ↦ h ≠ 0 ∧ hammingNorm h ≤ d₀
  have hsub : {C : Matrix (Fin m) (Fin n) (ZMod 2) | (dualMinDist C : ℝ) ≤ B} ⊆
      ⋃ h ∈ S, {C | h ∈ dualCodeOfMatrix C} := by
    intro C hC
    obtain ⟨h, hh, hh0, hwt⟩ := exists_dualCodeword_hammingNorm_eq_dualMinDist hnm C
    exact Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨Finset.mem_univ h, hh0, hwt ▸ Nat.le_floor hC⟩) hh
  have hunion : (uniformMatrixMeasure m n).real
      {C : Matrix (Fin m) (Fin n) (ZMod 2) | (dualMinDist C : ℝ) ≤ B} ≤
      ∑ h ∈ S, (uniformMatrixMeasure m n).real {C | h ∈ dualCodeOfMatrix C} := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
  have hsum_eq : ∑ h ∈ S, (uniformMatrixMeasure m n).real {C | h ∈ dualCodeOfMatrix C} =
      (S.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
    have hterm : ∀ h ∈ S, (uniformMatrixMeasure m n).real {C | h ∈ dualCodeOfMatrix C} =
        (2 : ℝ) ^ (-(n : ℝ)) := fun h hh ↦
      prob_mem_dualCodeOfMatrix_eq (Finset.mem_filter.mp hh).2.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (S.card : ℝ) ≤ (m : ℝ) ^ d₀ := by
    exact_mod_cast card_nonzero_hammingNorm_le_pow m d₀
  have hpow_le : (m : ℝ) ^ d₀ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
    calc (m : ℝ) ^ d₀
        = (m : ℝ) ^ (d₀ : ℝ) := (Real.rpow_natCast (m : ℝ) d₀).symm
      _ ≤ (m : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hm1.le (Nat.floor_le (by positivity))
      _ = Real.exp (Real.log (m : ℝ) * B) := Real.rpow_def_of_pos hm0 B
      _ = Real.exp (Real.log 2 * ((n : ℝ) / 2)) := by
          congr 1; dsimp [B]
          have hlogb_eq : Real.logb 2 (m : ℝ) = Real.log (m : ℝ) / Real.log 2 := rfl
          rw [hlogb_eq]; field_simp [hlogm.ne']
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) := (Real.rpow_def_of_pos two_pos _).symm
  have h2_prod : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ)) =
      (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc (uniformMatrixMeasure m n).real
        {C : Matrix (Fin m) (Fin n) (ZMod 2) | (dualMinDist C : ℝ) ≤ B}
      ≤ (S.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := hunion.trans_eq hsum_eq
    _ ≤ (m : ℝ) ^ d₀ * (2 : ℝ) ^ (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℝ) / 2) := h2_prod

/-- **Impossibility of threshold distinguishers for random linear codes**:
For `0 < n < m` and `0 < η ≤ 1`, setting `β = 3 * √(n / m)`, the probability over a uniformly
random `C : Matrix (Fin m) (Fin n) (ZMod 2)` that there exists a threshold distinguisher of size
`N ≤ (1/7) * exp (min (η * n / (12 * log₂ m)) (3 * n))` deciding `(β, η)`-separation for
`codeOfMatrix C` is at most `2 ^ (-n / 2)`. -/
theorem randomCode_thresholdDistinguisher_fail_prob_le {m n : ℕ} {η : ℝ}
    (hn : 0 < n) (hnm : n < m) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let β := 3 * Real.sqrt ((n : ℝ) / (m : ℝ))
    (uniformMatrixMeasure m n).real {C : Matrix (Fin m) (Fin n) (ZMod 2) |
      ∃ (N : ℕ) (D : ThresholdDistinguisher m N),
        (N : ℝ) ≤ (1 / 7 : ℝ) *
          Real.exp (min (η * (n : ℝ) / (12 * Real.logb 2 (m : ℝ))) (3 * (n : ℝ))) ∧
        DecidesCorrectly β η C D} ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  intro β
  have hm : 0 < m := lt_trans hn hnm
  have hsub : {C : Matrix (Fin m) (Fin n) (ZMod 2) |
      ∃ (N : ℕ) (D : ThresholdDistinguisher m N),
        (N : ℝ) ≤ (1 / 7 : ℝ) *
          Real.exp (min (η * (n : ℝ) / (12 * Real.logb 2 (m : ℝ))) (3 * (n : ℝ))) ∧
        DecidesCorrectly β η C D} ⊆
      {C : Matrix (Fin m) (Fin n) (ZMod 2) |
        (dualMinDist C : ℝ) ≤ (n : ℝ) / (2 * Real.logb 2 (m : ℝ))} := by
    rintro C ⟨N, D, hN, hdec⟩
    by_contra hnot
    have hgt : (n : ℝ) / (2 * Real.logb 2 (m : ℝ)) < (dualMinDist C : ℝ) := lt_of_not_ge hnot
    have hexp_le : min (η * (n : ℝ) / (12 * Real.logb 2 (m : ℝ))) (3 * (n : ℝ)) ≤
        min (η * (dualMinDist C : ℝ) / 6) (3 * (n : ℝ)) := by
      refine min_le_min ?_ le_rfl
      rw [show η * (n : ℝ) / (12 * Real.logb 2 (m : ℝ)) =
        η * ((n : ℝ) / (2 * Real.logb 2 (m : ℝ))) / 6 by ring]
      gcongr
    have hN' : (N : ℝ) ≤ (1 / 7 : ℝ) *
        Real.exp (min (η * (dualMinDist C : ℝ) / 6) (3 * (n : ℝ))) :=
      hN.trans (by gcongr)
    exact thresholdDistinguisher_not_decidesCorrectly hm hn hη0 hη1 C hN' D hdec
  exact (measureReal_mono hsub).trans (randomCode_dualMinDist_le_prob_le hn hnm)

/-! ### `k`-Interval distinguisher simulation and lower bound (`imposs.tex:142-178`) -/

private def constSignDistinguisher (m : ℕ) (b : ZMod 2) : ThresholdDistinguisher m 1 where
  rows _ := (0 : Fin m → ZMod 2)
  shifts _ := b
  threshold := 1
  acceptGe := true

private lemma thresholdScore_constSign (m : ℕ) (b : ZMod 2) (w : Fin m → ZMod 2) :
    thresholdScore (constSignDistinguisher m b) w = bitSign b := by
  rw [thresholdScore_eq_sum_bitSign]; simp [constSignDistinguisher]

private def prodSignListDistinguisher (m : ℕ) (b : ZMod 2) :
    List (Σ N : ℕ, ThresholdDistinguisher m N) → Σ N' : ℕ, ThresholdDistinguisher m N'
  | [] => ⟨1, constSignDistinguisher m b⟩
  | ⟨_, D⟩ :: ds =>
      let ⟨_, Drest⟩ := prodSignListDistinguisher m b ds
      ⟨_, D.prod Drest⟩

private lemma prodSignListDistinguisher_size (m : ℕ) (b : ZMod 2)
    (l : List (Σ N : ℕ, ThresholdDistinguisher m N)) :
    (prodSignListDistinguisher m b l).1 = (l.map Sigma.fst).prod := by
  induction l with
  | nil => simp [prodSignListDistinguisher]
  | cons hd tl ih =>
    rcases hd with ⟨N, D⟩
    simp only [prodSignListDistinguisher, List.map_cons, List.prod_cons]; rw [ih]

private lemma prodSignListDistinguisher_score (m : ℕ) (b : ZMod 2)
    (l : List (Σ N : ℕ, ThresholdDistinguisher m N)) (w : Fin m → ZMod 2) :
    thresholdScore (prodSignListDistinguisher m b l).2 w =
      (l.map fun x ↦ thresholdScore x.2 w).prod * bitSign b := by
  induction l with
  | nil => simp [prodSignListDistinguisher, thresholdScore_constSign]
  | cons hd tl ih =>
    rcases hd with ⟨N, D⟩
    simp only [prodSignListDistinguisher, List.map_cons, List.prod_cons, thresholdScore_prod]
    rw [ih, mul_assoc]

private lemma list_prod_le_pow (B : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) → l.prod ≤ B ^ l.length
  | [], _ => by simp
  | x :: xs, hx => by
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hx x (by simp)) (list_prod_le_pow B xs fun z hz ↦ hx z (by simp [hz]))

private lemma poly_step_prod_pos (s : ℕ → ℤ)
    (N : ℕ) (a : ℤ) (v t : ℕ) (ha : a = -(N : ℤ) + 2 * (v : ℤ) + 1)
    (hs_eq : ∀ u : ℕ, s u = -(N : ℤ) + 2 * (u : ℤ)) (hne : v ≠ t) :
    0 < (s (t + 1) - a) * (s t - a) := by
  have hid : (s (t + 1) - a) * (s t - a) = 4 * ((t : ℤ) - (v : ℤ)) ^ 2 - 1 := by
    rw [hs_eq (t + 1), hs_eq t, ha]; push_cast; ring
  have hdiff : (t : ℤ) - (v : ℤ) ≤ -1 ∨ 1 ≤ (t : ℤ) - (v : ℤ) := by omega
  have hsq : 1 ≤ ((t : ℤ) - (v : ℤ)) ^ 2 := by
    rcases hdiff with h | h <;> nlinarith
  rw [hid]; linarith

/-- **Interval simulation lemma**:
Every `k`-interval distinguisher (`k ≥ 1`) of size `N` is simulated on all `w : Fin m → ZMod 2`
by a `ThresholdDistinguisher` of size `N' ≤ (2 * N) ^ (k - 1)`.
The construction uses the parity invariant `intervalScore D w ≡ N [ZMOD 2]` to place polynomial
roots `a_i` strictly between consecutive attainable scores in `[-N, N]` with opposite parity to
`N`, so that `∏ (score - a_i)` never vanishes on attainable scores. -/
theorem exists_thresholdDistinguisher_simulating_interval {m N k : ℕ} (hk : 1 ≤ k)
    (D : IntervalDistinguisher m N k) :
    ∃ N' : ℕ, N' ≤ (2 * N) ^ (k - 1) ∧
      ∃ D' : ThresholdDistinguisher m N', ∀ w : Fin m → ZMod 2,
        thresholdEval D' w = intervalEval D w := by
  classical
  have hkpos : 0 < k := hk
  let D₀ : ThresholdDistinguisher m N := ⟨D.rows, D.shifts, 0, true⟩
  have hscore0 : ∀ w, intervalScore D w = thresholdScore D₀ w := fun w ↦ by
    rw [intervalScore_def, thresholdScore_def]
  let f : ℤ → Bool := fun z ↦
    D.acceptInterval ⟨intervalIndex D (z : ℝ), intervalIndex_lt hkpos D _⟩
  have heval_f : ∀ w, intervalEval D w = f (intervalScore D w) := fun w ↦ by
    rw [intervalEval_def]; simp [hkpos, f]
  let s : ℕ → ℤ := fun r ↦ -(N : ℤ) + 2 * (r : ℤ)
  have hscore_eq_s : ∀ w, ∃ r : ℕ, r ≤ N ∧ intervalScore D w = s r := by
    intro w; rw [hscore0]
    have habs := abs_le.mp (thresholdScore_abs_le D₀ w)
    have hmod : thresholdScore D₀ w ≡ (N : ℤ) [ZMOD 2] := thresholdScore_modeq D₀ w
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ thresholdScore D₀ w + (N : ℤ) := by rw [Int.ModEq] at hmod; omega
    refine ⟨t.toNat, by omega, ?_⟩
    have hnat : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by linarith)
    dsimp [s]; linarith
  let R : Finset (Fin N) := Finset.univ.filter fun r : Fin N ↦ f (s r.val) ≠ f (s (r.val + 1))
  have hR_card : R.card ≤ k - 1 := by
    let g : Fin N → ℕ := fun r ↦ intervalIndex D (s r.val : ℝ)
    have hstep_lt : ∀ r ∈ R, g r < intervalIndex D (s (r.val + 1) : ℝ) := by
      intro r hr
      have hne : f (s r.val) ≠ f (s (r.val + 1)) := (Finset.mem_filter.mp hr).2
      have hle : g r ≤ intervalIndex D (s (r.val + 1) : ℝ) :=
        intervalIndex_mono D (by dsimp [s]; norm_num)
      refine lt_of_le_of_ne hle fun heq ↦ hne ?_
      dsimp [f, g] at heq ⊢; simp_rw [heq]
    have hg_lt : ∀ r ∈ R, g r ∈ Finset.range (k - 1) := fun r hr ↦
      Finset.mem_range.mpr (Nat.lt_sub_of_add_lt
        (lt_of_le_of_lt (hstep_lt r hr) (intervalIndex_lt hkpos D _)))
    have hmono_pair : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁.val < r₂.val → g r₁ < g r₂ := by
      intro r₁ hr₁ r₂ _ hlt
      have hs_le : (s (r₁.val + 1) : ℝ) ≤ (s r₂.val : ℝ) := by
        exact_mod_cast (show s (r₁.val + 1) ≤ s r₂.val by dsimp [s]; omega)
      exact lt_of_lt_of_le (hstep_lt r₁ hr₁) (intervalIndex_mono D hs_le)
    have hg_inj : Set.InjOn g (R : Set (Fin N)) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact (hmono_pair r₁ hr₁ r₂ hr₂ hlt).ne heq
      · exact (hmono_pair r₂ hr₂ r₁ hr₁ hlt).ne heq.symm
    exact (Finset.card_le_card_of_injOn g hg_lt hg_inj).trans_eq (Finset.card_range _)
  by_cases hd0 : R.card = 0
  · have hR_empty : R = ∅ := Finset.card_eq_zero.mp hd0
    have hf_const : ∀ r : ℕ, r ≤ N → f (s r) = f (s 0) := by
      intro r hr; induction r with
      | zero => rfl
      | succ r ih =>
        have hnot : (⟨r, by omega⟩ : Fin N) ∉ R := by rw [hR_empty]; exact Finset.notMem_empty _
        have heq : f (s r) = f (s (r + 1)) := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        exact heq.symm.trans (ih (by omega))
    let D_const : ThresholdDistinguisher m 0 :=
      ⟨Fin.elim0, Fin.elim0, if f (s 0) then 0 else 1, true⟩
    refine ⟨0, Nat.zero_le _, D_const, fun w ↦ ?_⟩
    obtain ⟨r, hr, hsr⟩ := hscore_eq_s w
    rw [heval_f, hsr, hf_const r hr]
    have hsc : thresholdScore D_const w = 0 := by rw [thresholdScore_def]; simp
    have hev : thresholdEval D_const w = true ↔ f (s 0) = true := by
      rw [thresholdEval_acceptGe_true D_const rfl, hsc, Int.cast_zero]
      dsimp [D_const]
      cases f (s 0) <;> norm_num
    cases hb1 : thresholdEval D_const w <;> cases hb2 : f (s 0)
    · rfl
    · exact absurd (hev.mpr hb2) (by rw [hb1]; exact Bool.false_ne_true)
    · exact absurd (hev.mp hb1) (by rw [hb2]; exact Bool.false_ne_true)
    · rfl
  · have hNpos : 0 < N := (Finset.card_pos.mp (Nat.pos_of_ne_zero hd0)).choose.pos
    let d := R.card
    let e : Fin d ≃ R := R.equivFin.symm
    let a : Fin d → ℤ := fun i ↦ s (e i).1.val + 1
    have ha_abs : ∀ i : Fin d, (a i).natAbs ≤ N := fun i ↦ by
      have hi : (e i).1.val < N := (e i).1.isLt
      dsimp [a, s]; omega
    let b : ZMod 2 :=
      if f (s 0) then (if Even d then 0 else 1) else (if Even d then 1 else 0)
    let factors : List (Σ N₀ : ℕ, ThresholdDistinguisher m N₀) :=
      List.ofFn fun i : Fin d ↦ ⟨N + (a i).natAbs, D₀.subConst (a i)⟩
    let res := prodSignListDistinguisher m b factors
    let D' : ThresholdDistinguisher m res.1 := ⟨res.2.rows, res.2.shifts, 1, true⟩
    have hN'_le : res.1 ≤ (2 * N) ^ (k - 1) := by
      rw [prodSignListDistinguisher_size]
      have hlen : (factors.map Sigma.fst).length = d := by simp [factors]
      have hmem : ∀ x ∈ factors.map Sigma.fst, x ≤ 2 * N := by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
        rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy
        dsimp only; have := ha_abs i; omega
      exact ((list_prod_le_pow (2 * N) _ hmem).trans_eq (by rw [hlen])).trans
        (Nat.pow_le_pow_right (by omega) hR_card)
    have hscore_D' : ∀ w, thresholdScore D' w =
        (∏ i : Fin d, (intervalScore D w - a i)) * bitSign b := by
      intro w
      have hD'_eq : thresholdScore D' w = thresholdScore res.2 w := by
        rw [thresholdScore_def, thresholdScore_def]
      rw [hD'_eq, prodSignListDistinguisher_score]
      congr 1; dsimp [factors]; rw [List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [hscore0]
    have hpoly_sign : ∀ r : ℕ, r ≤ N →
        (1 ≤ (∏ i : Fin d, (s r - a i)) * bitSign b ↔ f (s r) = true) := by
      intro r hr
      let P : ℕ → ℤ := fun t ↦ ∏ i : Fin d, (s t - a i)
      have hP_ne : ∀ t : ℕ, P t ≠ 0 := fun t ↦
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by dsimp [a, s]; omega
      have hP0 : 0 < P 0 * bitSign b ↔ f (s 0) = true := by
        have hprod_pos : 0 < (-1 : ℤ) ^ d * P 0 := by
          have hpow : (-1 : ℤ) ^ d = ∏ _i : Fin d, (-1 : ℤ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have heq : (-1 : ℤ) ^ d * P 0 = ∏ i : Fin d, -(s 0 - a i) := by
            dsimp [P]; rw [hpow, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ ↦ by ring
          rw [heq]; exact Finset.prod_pos fun i _ ↦ by dsimp [a, s]; omega
        have hb_eq : bitSign b = if f (s 0) then (-1 : ℤ) ^ d else -((-1 : ℤ) ^ d) := by
          dsimp [b]
          rcases Nat.even_or_odd d with hev | hod
          · rw [hev.neg_one_pow,
              ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
            cases f (s 0) <;> decide
          · have hnot : ¬ Even d := Nat.not_even_iff_odd.mpr hod
            rw [hod.neg_one_pow,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
            cases f (s 0) <;> decide
        rw [hb_eq]
        cases hf0 : f (s 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg]
          exact ⟨fun h ↦ by rw [mul_comm] at hprod_pos; linarith, False.elim⟩
        · simp only [↓reduceIte]
          exact ⟨fun _ ↦ trivial, fun _ ↦ by rw [mul_comm]; exact hprod_pos⟩
      have hbs_ne : bitSign b ≠ 0 := by
        rcases zmod_two_eq_zero_or_one b with hb | hb <;> simp [hb, bitSign_zero, bitSign_one]
      have hbs_sq : bitSign b * bitSign b = 1 := by
        rcases zmod_two_eq_zero_or_one b with hb | hb <;> simp [hb, bitSign_zero, bitSign_one]
      have hind : ∀ t : ℕ, t ≤ N → (0 < P t * bitSign b ↔ f (s t) = true) := by
        intro t ht; induction t with
        | zero => exact hP0
        | succ t ih =>
          have ih' := ih (by omega)
          have hP_t := hP_ne t
          by_cases hmem : (⟨t, ht⟩ : Fin N) ∈ R
          · have hf_flip : f (s t) ≠ f (s (t + 1)) := (Finset.mem_filter.mp hmem).2
            let i₀ : Fin d := e.symm ⟨⟨t, ht⟩, hmem⟩
            have hi₀_val : (e i₀).1.val = t := by simp [i₀]
            have hprod_neg : P (t + 1) * P t < 0 := by
              have hsplit : P (t + 1) * P t =
                  ((s (t + 1) - a i₀) * (s t - a i₀)) *
                    ∏ i ∈ Finset.univ.erase i₀, ((s (t + 1) - a i) * (s t - a i)) := by
                dsimp [P]
                rw [← Finset.prod_mul_distrib,
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              have hfac0 : (s (t + 1) - a i₀) * (s t - a i₀) = -1 := by
                dsimp [a, s]; rw [hi₀_val]; ring
              have hfac_pos : 0 < ∏ i ∈ Finset.univ.erase i₀,
                  ((s (t + 1) - a i) * (s t - a i)) := by
                refine Finset.prod_pos fun i hi ↦ poly_step_prod_pos s
                  N (a i) (e i).1.val t rfl (fun _ ↦ rfl) fun hv ↦
                  (Finset.mem_erase.mp hi).1
                    (e.injective (Subtype.ext (Fin.ext (hv.trans hi₀_val.symm))))
              rw [hsplit, hfac0]; linarith
            have hmul_neg : (P (t + 1) * bitSign b) * (P t * bitSign b) < 0 := by
              nlinarith [show (P (t + 1) * bitSign b) * (P t * bitSign b) =
                (P (t + 1) * P t) * (bitSign b * bitSign b) by ring]
            have hopp : 0 < P (t + 1) * bitSign b ↔ ¬ (0 < P t * bitSign b) := by
              constructor
              · intro h1 h2; linarith [mul_pos h1 h2]
              · intro hnot
                have hlt : P t * bitSign b < 0 :=
                  lt_of_le_of_ne (le_of_not_gt hnot) (mul_ne_zero hP_t hbs_ne)
                nlinarith
            rw [hopp, ih']
            cases hft : f (s t) <;> cases hft1 : f (s (t + 1))
            · exact absurd (hft.trans hft1.symm) hf_flip
            · simp
            · simp
            · exact absurd (hft.trans hft1.symm) hf_flip
          · have hf_eq : f (s t) = f (s (t + 1)) := by
              by_contra hne; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            have hprod_pos : 0 < P (t + 1) * P t := by
              dsimp [P]; rw [← Finset.prod_mul_distrib]
              refine Finset.prod_pos fun i _ ↦ poly_step_prod_pos s
                N (a i) (e i).1.val t rfl (fun _ ↦ rfl) fun hv ↦
                hmem (by
                  rw [show (⟨t, ht⟩ : Fin N) = (e i).1 from Fin.ext hv.symm]
                  exact (e i).2)
            have hmul_pos : 0 < (P (t + 1) * bitSign b) * (P t * bitSign b) := by
              nlinarith [show (P (t + 1) * bitSign b) * (P t * bitSign b) =
                (P (t + 1) * P t) * (bitSign b * bitSign b) by ring]
            have hsame : 0 < P (t + 1) * bitSign b ↔ 0 < P t * bitSign b := by
              constructor <;> intro h1 <;> by_contra hnot <;>
                linarith [mul_nonpos_of_nonneg_of_nonpos h1.le (le_of_not_gt hnot)]
            rw [hsame, ih', hf_eq]
      change (1 : ℤ) ≤ P r * bitSign b ↔ f (s r) = true
      exact (show (1 : ℤ) ≤ P r * bitSign b ↔ 0 < P r * bitSign b by omega).trans (hind r hr)
    refine ⟨res.1, hN'_le, D', fun w ↦ ?_⟩
    obtain ⟨r, hr, hsr⟩ := hscore_eq_s w
    rw [heval_f, hsr]
    have hev : thresholdEval D' w = true ↔ f (s r) = true := by
      rw [thresholdEval_acceptGe_true D' rfl, hscore_D' w, hsr]
      rw [show ((1 : ℝ) ≤ ((∏ i : Fin d, (s r - a i)) * bitSign b : ℤ)) ↔
        (1 : ℤ) ≤ (∏ i : Fin d, (s r - a i)) * bitSign b by norm_cast]
      exact hpoly_sign r hr
    cases hb1 : thresholdEval D' w <;> cases hb2 : f (s r)
    · rfl
    · exact absurd (hev.mpr hb2) (by rw [hb1]; exact Bool.false_ne_true)
    · exact absurd (hev.mp hb1) (by rw [hb2]; exact Bool.false_ne_true)
    · rfl

/-- **`k`-Interval distinguisher lower bound**:
For `2 ≤ k`, `0 < m`, `0 < n`, `0 < η ≤ 1`, `β = 3 * √(n / m)`, and any binary generator
matrix `C : Matrix (Fin m) (Fin n) (ZMod 2)` with dual minimum distance `d = dualMinDist C`, no
`k`-interval distinguisher of size `N ≤ (1/14) * exp (min (η * d / 6) (3 * n) / (k - 1))`
correctly decides `(β, η)`-separation for `codeOfMatrix C`. -/
theorem intervalDistinguisher_not_decidesCorrectly {m n N k : ℕ} {η : ℝ}
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (hN : (N : ℝ) ≤ (1 / 14 : ℝ) *
      Real.exp (min (η * (dualMinDist C : ℝ) / 6) (3 * (n : ℝ)) / ((k : ℝ) - 1)))
    (D : IntervalDistinguisher m N k) :
    ¬ IntervalDecidesCorrectly (3 * Real.sqrt ((n : ℝ) / (m : ℝ))) η C D := by
  intro hdec
  rcases (intervalDecidesCorrectly_def _ η C D).mp hdec with ⟨hdec1, hdec2⟩
  obtain ⟨N', hN'_le, D', hsim⟩ :=
    exists_thresholdDistinguisher_simulating_interval (by omega : 1 ≤ k) D
  have hdec' : DecidesCorrectly (3 * Real.sqrt ((n : ℝ) / (m : ℝ))) η C D' :=
    (decidesCorrectly_def _ η C D').mpr
      ⟨fun w hw ↦ (hsim w).trans (hdec1 w hw),
       fun w hw ↦ (hsim w).trans (hdec2 w hw)⟩
  set M := min (η * (dualMinDist C : ℝ) / 6) (3 * (n : ℝ))
  have hk_real : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2N : 2 * (N : ℝ) ≤ (1 / 7 : ℝ) * Real.exp (M / ((k : ℝ) - 1)) := by linarith
  have hN'_real : (N' : ℝ) ≤ (1 / 7 : ℝ) * Real.exp M := by
    calc (N' : ℝ)
        ≤ ((2 * N : ℕ) : ℝ) ^ (k - 1) := by exact_mod_cast hN'_le
      _ = (2 * (N : ℝ)) ^ (k - 1) := by push_cast; rfl
      _ ≤ ((1 / 7 : ℝ) * Real.exp (M / ((k : ℝ) - 1))) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) h2N _
      _ = (1 / 7 : ℝ) ^ (k - 1) * (Real.exp (M / ((k : ℝ) - 1))) ^ (k - 1) := mul_pow _ _ _
      _ ≤ (1 / 7 : ℝ) * Real.exp M := by
          have h17 : (1 / 7 : ℝ) ^ (k - 1) ≤ (1 / 7 : ℝ) :=
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k - 1)).trans_eq
              (pow_one _)
          have hexp : (Real.exp (M / ((k : ℝ) - 1))) ^ (k - 1) = Real.exp M := by
            rw [← Real.exp_nat_mul, hk_real, mul_div_cancel₀ _ hk_pos.ne']
          rw [hexp]
          exact mul_le_mul_of_nonneg_right h17 (Real.exp_pos M).le
  exact thresholdDistinguisher_not_decidesCorrectly hm hn hη0 hη1 C hN'_real D' hdec'

end Papers.arxiv_2510_14347
