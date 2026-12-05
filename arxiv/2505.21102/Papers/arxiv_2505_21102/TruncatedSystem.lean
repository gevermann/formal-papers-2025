module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes, Alex Dytso, H. Vincent
   Poor, "Linearity-Inducing Priors for Poisson Parameter Estimation Under $L^{1}$ Loss",
   arXiv:2505.21102, https://arxiv.org/abs/2505.21102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Split-Moment Systems, Matrix Invertibility, and Tail Bounds

This module formalizes the finite-dimensional truncated split-moment system, the nonsingularity of
the associated sign-flipped Vandermonde-type matrix, the discrete truncated moment measure, and its
concentration bounds under standard Lean axioms for `arXiv:2505.21102`.

## Main declarations

* `Papers.arxiv_2505_21102.IsSplitMomentProbVec`, `exists_isSplitMomentProbVec`, and
  `exists_prob_vec_split_moment_Icc`: split-moment probability vectors and inductive existence.
* `Papers.arxiv_2505_21102.IsSplitMomentProbVec.apply_zero_eq_one_half`, `interior_lower_bound`,
  and `pos`: strict positivity and explicit lower bounds on every coordinate.
* `Papers.arxiv_2505_21102.splitMomentMatrix`, `isUnit_splitMomentMatrix`,
  `existsUnique_isSplitMomentProbVec`, and `splitMomentProbVec`: system matrix `A_M`,
  invertibility, uniqueness, and `A_M⁻¹ e_0` representation.
* `Papers.arxiv_2505_21102.IsIncreasingUpTo`, `supportSet`, `truncatedSupportSet`, and
  `truncatedMomentMeasure`: estimator regularity up to `c₀ : ℕ∞`, support sets, and `P_W^M`.
* `Papers.arxiv_2505_21102.integral_truncatedMomentMeasure_Iic_eq_Ioi` and
  `exists_truncated_moment_measure`: truncated split-moment integral equations and saturation.
* `Papers.arxiv_2505_21102.truncatedMomentMeasure_real_Ici_le_pow_floor`,
  `truncatedMomentMeasure_real_Ici_le_mul_rpow`, and
  `exists_truncatedMomentMeasure_real_Ici_gt_rpow`: floored and compensated real-exponent tail
  bounds, plus a concrete counterexample to the unfloored real-exponent bound.

## Source correspondence

* Estimator regularity and support sets (`IsIncreasingUpTo`, `supportSet`, `truncatedSupportSet`):
  Section II, Theorem 1 (`\label{thm:main_theorem}`, eq. (10)) and Section III-B, eq. (33) of
  `arXiv:2505.21102v1`.
* Helper existence result (`exists_isSplitMomentProbVec`, `exists_prob_vec_split_moment_Icc`):
  Section III-B, Lemma 2 (`\label{lem:helperlemma}`, eq. (25), lines 468–509).
* Truncated moment measure (`truncatedMomentMeasure`, `exists_truncated_moment_measure`,
  `integral_truncatedMomentMeasure_Iic_eq_Ioi`): Section III-B, Theorem 3
  (`\label{thm:truncated_version}`, eqs. (24), (33)–(35), lines 511–529).
* Tail concentration bound (`truncatedMomentMeasure_real_Ici_le_pow_floor`): Section III-B,
  Lemma 3 (`\label{lem:tail_bound}`, lines 534–549).
* Matrix representation and invertibility (`splitMomentMatrix`, `isUnit_splitMomentMatrix`,
  `splitMomentProbVec`): Section IV, eqs. (64)–(65), lines 639–658.

## Formalization Notes

* In Section III-B, Lemma 3 (`\label{lem:tail_bound}`, eq. (36), line 536 of `arXiv:2505.21102v1`),
  the displayed right-hand side writes the unfloored exponent `i / κ` whereas the proof's final
  line (eq. (41), line 546) derives the floored integer exponent `⌊i / κ⌋`. Because
  `f(⌊i / κ⌋) / f(i) ≤ 1` and `⌊i / κ⌋ ≤ i / κ`, raising this ratio in `(0, 1]` to `i / κ` can
  strictly underestimate `P[W ≥ w_{i+1}]`: `exists_truncatedMomentMeasure_real_Ici_gt_rpow` exhibits
  the affine estimator `f(y) = y / 5 + 1 / 1000` with `M = 2`, `κ = 2`, `i = 1`, where
  `P[W ≥ f(1)] = 1 / 2` exceeds `(f(0) / f(1))^{1/2} = (1 / 201)^{1/2}`. Both the sharp floored
  bound `truncatedMomentMeasure_real_Ici_le_pow_floor` and the valid real-exponent bound
  `truncatedMomentMeasure_real_Ici_le_mul_rpow` are proved here.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2505_21102

/-! ### Split-moment probability vectors and inductive existence -/

/-- A vector `p : Fin (M + 1) → ℝ` is a split-moment probability vector for support points
`w : Fin (M + 1) → ℝ` if its entries are nonnegative, sum to `1`, and balance lower and upper
`k`-th partial moments around index `k` for every `k < M`. -/
def IsSplitMomentProbVec {M : ℕ} (w p : Fin (M + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    ∀ k : ℕ, k < M →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ k), p i * w i ^ k) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ k + 1 ≤ i.1), p i * w i ^ k

/-- Definitional unfolding of `IsSplitMomentProbVec`. -/
theorem isSplitMomentProbVec_def {M : ℕ} (w p : Fin (M + 1) → ℝ) :
    IsSplitMomentProbVec w p =
      ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        ∀ k : ℕ, k < M →
          (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ k), p i * w i ^ k) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ k + 1 ≤ i.1), p i * w i ^ k) := rfl

/-- Characterization of `IsSplitMomentProbVec` by nonnegativity, unit sum, and split moments. -/
@[simp, grind =]
theorem isSplitMomentProbVec_iff {M : ℕ} {w p : Fin (M + 1) → ℝ} :
    IsSplitMomentProbVec w p ↔
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        ∀ k : ℕ, k < M →
          (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ k), p i * w i ^ k) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ k + 1 ≤ i.1), p i * w i ^ k := Iff.rfl

private def skipPenult (M : ℕ) (i : Fin (M + 1)) : Fin (M + 2) :=
  if h : i.1 < M then ⟨i.1, by omega⟩ else Fin.last (M + 1)

private theorem strictMono_skipPenult (M : ℕ) : StrictMono (skipPenult M) := by
  intro i j hij; rw [Fin.lt_def] at hij ⊢; dsimp [skipPenult]
  split_ifs with hi hj hj <;> simp_all [Fin.last] <;> omega

private theorem filter_Ige_last {M : ℕ} (hM : 1 ≤ M) :
    Finset.univ.filter (fun i : Fin (M + 1) ↦ M - 1 + 1 ≤ i.1) = {Fin.last M} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_last]
  omega

private theorem sum_extend_castSucc {M : ℕ} (p : Fin (M + 1) → ℝ) (g : Fin (M + 2) → ℝ)
    (S : Fin (M + 2) → Prop) [DecidablePred S] :
    (∑ i ∈ Finset.univ.filter S, (if h : i.1 < M + 1 then p ⟨i.1, h⟩ else 0) * g i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ S i.castSucc), p i * g i.castSucc := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last (M + 1)).1 < M + 1 := by simp
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, hlast, zero_mul, ite_self,
    add_zero, ← Finset.sum_filter]

private theorem sum_extend_skipPenult {M : ℕ} (q : Fin (M + 1) → ℝ) (g : Fin (M + 2) → ℝ)
    (S : Fin (M + 2) → Prop) [DecidablePred S] :
    (∑ i ∈ Finset.univ.filter S,
        (if h : i.1 < M then q ⟨i.1, by omega⟩
         else if i.1 = M then 0 else q (Fin.last M)) * g i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ S (skipPenult M i)),
        q i * g (skipPenult M i) := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 :
      (∑ i : Fin M,
        if S i.castSucc.castSucc then
          (if h : i.castSucc.castSucc.1 < M then q ⟨i.castSucc.castSucc.1, by omega⟩
           else if i.castSucc.castSucc.1 = M then 0 else q (Fin.last M)) * g i.castSucc.castSucc
        else 0) =
      ∑ i : Fin M,
        if S (skipPenult M i.castSucc) then q i.castSucc * g (skipPenult M i.castSucc) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < M := i.is_lt
    have hskip : skipPenult M i.castSucc = i.castSucc.castSucc := by ext; simp [skipPenult, hi]
    have hq_eq : (⟨i.1, by omega⟩ : Fin (M + 1)) = i.castSucc := rfl
    rw [hskip]; simp [hi, hq_eq]
  have h2 :
      (if S (Fin.last M).castSucc then
        (if h : ((Fin.last M).castSucc).1 < M then q ⟨((Fin.last M).castSucc).1, by omega⟩
         else if ((Fin.last M).castSucc).1 = M then 0 else q (Fin.last M)) *
          g (Fin.last M).castSucc
      else 0) = 0 := by simp
  have h3 :
      (if S (Fin.last (M + 1)) then
        (if h : (Fin.last (M + 1)).1 < M then q ⟨(Fin.last (M + 1)).1, by omega⟩
         else if (Fin.last (M + 1)).1 = M then 0 else q (Fin.last M)) * g (Fin.last (M + 1))
      else 0) =
      if S (skipPenult M (Fin.last M)) then
        q (Fin.last M) * g (skipPenult M (Fin.last M)) else 0 := by
    have hskip : skipPenult M (Fin.last M) = Fin.last (M + 1) := by ext; simp [skipPenult]
    have hlt : ¬ (M + 1 < M) := by omega
    rw [hskip]; simp [Fin.val_last, hlt]
  rw [h1, h2, add_zero, h3, ← Fin.sum_univ_castSucc
    (fun i : Fin (M + 1) ↦ if S (skipPenult M i) then q i * g (skipPenult M i) else 0),
    ← Finset.sum_filter]

/-- For every `M ≥ 1` and strictly increasing positive vector `w : Fin (M + 1) → ℝ`, there exists
a split-moment probability vector `p` solving all `M` split-moment equations. -/
theorem exists_isSplitMomentProbVec {M : ℕ} (hM : 1 ≤ M) {w : Fin (M + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) :
    ∃ p : Fin (M + 1) → ℝ, IsSplitMomentProbVec w p := by
  have hmain : ∀ m : ℕ, 1 ≤ m → ∀ w : Fin (m + 1) → ℝ,
      (∀ i, 0 < w i) → StrictMono w → ∃ p : Fin (m + 1) → ℝ, IsSplitMomentProbVec w p := by
    refine Nat.le_induction ?_ ?_
    · intro w _ _
      refine ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      have hl : Finset.univ.filter (fun i : Fin 2 ↦ i.1 ≤ 0) = {0} := by decide
      have hr : Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1) = {1} := by decide
      rw [hl, hr]; simp
    · intro m hm1 ih w hw_pos hw_mono
      let w₁ : Fin (m + 1) → ℝ := fun i ↦ w i.castSucc
      have hw₁_pos : ∀ i, 0 < w₁ i := fun i ↦ hw_pos i.castSucc
      obtain ⟨p, hp_nn, hp_sum, hp_eq⟩ := ih w₁ hw₁_pos (fun _ _ hij ↦ hw_mono hij)
      let w₂ : Fin (m + 1) → ℝ := fun i ↦ w (skipPenult m i)
      have hw₂_pos : ∀ i, 0 < w₂ i := fun i ↦ hw_pos (skipPenult m i)
      have hw₂_mono : StrictMono w₂ := hw_mono.comp (strictMono_skipPenult m)
      obtain ⟨q, hq_nn, hq_sum, hq_eq⟩ := ih w₂ hw₂_pos hw₂_mono
      let p' : Fin (m + 2) → ℝ := fun i ↦ if h : i.1 < m + 1 then p ⟨i.1, h⟩ else 0
      let q' : Fin (m + 2) → ℝ := fun i ↦
        if h : i.1 < m then q ⟨i.1, by omega⟩ else if i.1 = m then 0 else q (Fin.last m)
      let A : ℝ := ∑ i : Fin (m + 1), p i * w₁ i ^ m
      let B : ℝ := ∑ i : Fin m, q i.castSucc * w₂ i.castSucc ^ m
      let C : ℝ := q (Fin.last m) * w₂ (Fin.last m) ^ m
      have hA_pos : 0 < A := by
        have hex : ∃ i : Fin (m + 1), 0 < p i := by
          by_contra! hall
          simp [fun i ↦ le_antisymm (hall i) (hp_nn i)] at hp_sum
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp_nn i) (pow_nonneg (hw₁_pos i).le m))
          ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (pow_pos (hw₁_pos i₀) m)⟩
      have hBC : B ≤ C := by
        have hqM := hq_eq (m - 1) (by omega)
        have hfl : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ m - 1) =
            Finset.univ.image Fin.castSucc := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi ↦ ⟨⟨i.1, by omega⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ Nat.le_sub_one_of_lt j.is_lt⟩
        rw [hfl, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h), filter_Ige_last hm1,
          Finset.sum_singleton] at hqM
        have hpow : ∀ x : ℝ, x ^ m = x ^ (m - 1) * x := fun x ↦ by
          rw [← pow_succ, Nat.sub_add_cancel hm1]
        have hB_le :
            B ≤ (∑ i : Fin m, q i.castSucc * w₂ i.castSucc ^ (m - 1)) * w₂ (Fin.last m) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hpow (w₂ i.castSucc), ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hw₂_mono.monotone (Fin.le_last i.castSucc))
            (mul_nonneg (hq_nn i.castSucc) (pow_nonneg (hw₂_pos i.castSucc).le (m - 1)))
        calc
          B ≤ (∑ i : Fin m, q i.castSucc * w₂ i.castSucc ^ (m - 1)) * w₂ (Fin.last m) := hB_le
          _ = q (Fin.last m) * w₂ (Fin.last m) ^ (m - 1) * w₂ (Fin.last m) := by rw [hqM]
          _ = C := by dsimp [C]; rw [mul_assoc, ← hpow (w₂ (Fin.last m))]
      have hdenom_pos : 0 < A + (C - B) := by linarith
      let α : ℝ := (C - B) / (A + (C - B))
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hBC) hdenom_pos.le
      have h1α0 : 0 ≤ 1 - α := by
        have h1α : 1 - α = A / (A + (C - B)) := by dsimp [α]; field_simp [hdenom_pos.ne']; ring
        exact h1α ▸ div_nonneg hA_pos.le hdenom_pos.le
      refine ⟨fun i ↦ α * p' i + (1 - α) * q' i, fun i ↦ ?_, ?_, fun k hk ↦ ?_⟩
      · have hp'_nn : 0 ≤ p' i := by dsimp [p']; split_ifs with h <;> [exact hp_nn _; exact le_rfl]
        have hq'_nn : 0 ≤ q' i := by
          dsimp [q']; split_ifs with h1 h2 <;> [exact hq_nn _; exact le_rfl; exact hq_nn _]
        exact add_nonneg (mul_nonneg hα0 hp'_nn) (mul_nonneg h1α0 hq'_nn)
      · have hp'_sum : ∑ i : Fin (m + 2), p' i = 1 := by
          have h := sum_extend_castSucc p (fun _ ↦ 1) (fun _ ↦ True)
          simp only [Finset.filter_true_of_mem (fun _ _ ↦ trivial), mul_one] at h
          exact h.trans hp_sum
        have hq'_sum : ∑ i : Fin (m + 2), q' i = 1 := by
          have h := sum_extend_skipPenult q (fun _ ↦ 1) (fun _ ↦ True)
          simp only [Finset.filter_true_of_mem (fun _ _ ↦ trivial), mul_one] at h
          exact h.trans hq_sum
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp'_sum, hq'_sum]; ring
      · have hsplit (S : Fin (m + 2) → Prop) [DecidablePred S] :
            (∑ i ∈ Finset.univ.filter S, (α * p' i + (1 - α) * q' i) * w i ^ k) =
              α * (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ S i.castSucc),
                    p i * w₁ i ^ k) +
              (1 - α) * (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ S (skipPenult m i)),
                    q i * w₂ i ^ k) := by
          simp_rw [add_mul, mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_extend_castSucc, sum_extend_skipPenult]
        rw [hsplit (fun i ↦ i.1 ≤ k), hsplit (fun i ↦ k + 1 ≤ i.1)]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkM | hk_eq
        · have hp_l : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.castSucc.1 ≤ k) =
              Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k) := rfl
          have hp_r : Finset.univ.filter (fun i : Fin (m + 1) ↦ k + 1 ≤ i.castSucc.1) =
              Finset.univ.filter (fun i : Fin (m + 1) ↦ k + 1 ≤ i.1) := rfl
          have hq_l : Finset.univ.filter (fun i : Fin (m + 1) ↦ (skipPenult m i).1 ≤ k) =
              Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp [skipPenult]
            split_ifs with hi <;> [rfl; (simp only [Fin.val_last]; omega)]
          have hq_r : Finset.univ.filter (fun i : Fin (m + 1) ↦ k + 1 ≤ (skipPenult m i).1) =
              Finset.univ.filter (fun i : Fin (m + 1) ↦ k + 1 ≤ i.1) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp [skipPenult]
            split_ifs with hi <;> [rfl; (simp only [Fin.val_last]; omega)]
          rw [hp_l, hp_r, hq_l, hq_r, hp_eq k hkM, hq_eq k hkM]
        · rw [hk_eq]
          have hp_l : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.castSucc.1 ≤ m) = Finset.univ :=
            by ext i; simp [Nat.le_of_lt_succ i.is_lt]
          have hp_r : Finset.univ.filter (fun i : Fin (m + 1) ↦ m + 1 ≤ i.castSucc.1) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, Fin.val_castSucc]; omega
          have hq_l : Finset.univ.filter (fun i : Fin (m + 1) ↦ (skipPenult m i).1 ≤ m) =
              Finset.univ.image Fin.castSucc := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            dsimp [skipPenult]; split_ifs with hi
            · exact ⟨fun _ ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun _ ↦ hi.le⟩
            · simp only [Fin.val_last]
              exact ⟨fun h ↦ by omega, fun ⟨j, hj⟩ ↦ absurd (hj ▸ j.is_lt) hi⟩
          have hq_r : Finset.univ.filter (fun i : Fin (m + 1) ↦ m + 1 ≤ (skipPenult m i).1) =
              {Fin.last m} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            dsimp [skipPenult]
            split_ifs with hi <;> simp only [Fin.val_last, Fin.ext_iff] <;> omega
          rw [hp_l, hp_r, hq_l, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
            hq_r, Finset.sum_empty, Finset.sum_singleton]
          change α * A + (1 - α) * B = α * 0 + (1 - α) * C
          dsimp [α]; field_simp [hdenom_pos.ne']; ring
  exact hmain M hM w hw_pos hw_mono

private theorem sum_Icc_eq_filter_fin {M a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ M + 1) (F : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc a b, F i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b), F (j.1 + 1) := by
  refine Finset.sum_bij (fun i hi ↦ ⟨i - 1, by rw [Finset.mem_Icc] at hi; omega⟩)
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_Icc] at hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [Finset.mem_Icc] at hi₁ hi₂; apply_fun Fin.val at h; dsimp at h; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.1 + 1, Finset.mem_Icc.mpr hj, by ext; simp⟩
  · rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel (ha.trans hi.1)]

/-- 1-indexed `Finset.Icc` formulation of split-moment probability vector existence: for `M ≥ 1`
and `0 < w 1 < ... < w (M + 1)`, there exist nonnegative weights `p 1, ..., p (M + 1)` summing to
`1` that balance the `k`-th partial moments for all `0 ≤ k ≤ M - 1`. -/
theorem exists_prob_vec_split_moment_Icc {M : ℕ} (hM : 1 ≤ M) {w : ℕ → ℝ}
    (hw_pos : ∀ i ∈ Finset.Icc 1 (M + 1), 0 < w i)
    (hw_mono : StrictMonoOn w (Set.Icc 1 (M + 1))) :
    ∃ p : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 (M + 1), 0 ≤ p i) ∧
      (∑ i ∈ Finset.Icc 1 (M + 1), p i = 1) ∧
      ∀ k ∈ Finset.Icc 0 (M - 1),
        (∑ i ∈ Finset.Icc 1 (k + 1), p i * w i ^ k) =
          ∑ i ∈ Finset.Icc (k + 2) (M + 1), p i * w i ^ k := by
  let w' : Fin (M + 1) → ℝ := fun j ↦ w (j.1 + 1)
  have hw'_pos : ∀ j, 0 < w' j := fun j ↦ hw_pos _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hw'_mono : StrictMono w' := fun _ _ hij ↦
    hw_mono ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Nat.add_lt_add_right (Fin.lt_def.mp hij) 1)
  obtain ⟨p₀, hp₀_nn, hp₀_sum, hp₀_eq⟩ := exists_isSplitMomentProbVec hM hw'_pos hw'_mono
  let p : ℕ → ℝ := fun i ↦ if h : 1 ≤ i ∧ i ≤ M + 1 then p₀ ⟨i - 1, by omega⟩ else 0
  have hp_eval : ∀ j : Fin (M + 1), p (j.1 + 1) = p₀ j := fun j ↦ by
    have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ M + 1 := ⟨by omega, by omega⟩; simp [p, hj]
  refine ⟨p, fun i hi ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [Finset.mem_Icc] at hi; simp [p, hi, hp₀_nn]
  · rw [sum_Icc_eq_filter_fin (M := M) le_rfl le_rfl]
    have huniv : Finset.univ.filter (fun j : Fin (M + 1) ↦ 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ M + 1) =
        Finset.univ := by ext j; simp [Nat.le_of_lt_succ j.is_lt]
    rw [huniv]; simp_rw [hp_eval]; exact hp₀_sum
  · rw [Finset.mem_Icc] at hk
    rw [sum_Icc_eq_filter_fin (M := M) le_rfl (by omega),
      sum_Icc_eq_filter_fin (M := M) (by omega) le_rfl]
    have hfl : Finset.univ.filter (fun j : Fin (M + 1) ↦ 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ k + 1) =
        Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 ≤ k) := by ext j; simp
    have hfr : Finset.univ.filter (fun j : Fin (M + 1) ↦ k + 2 ≤ j.1 + 1 ∧ j.1 + 1 ≤ M + 1) =
        Finset.univ.filter (fun j : Fin (M + 1) ↦ k + 1 ≤ j.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfl, hfr]; simp_rw [hp_eval]; exact hp₀_eq k (by omega)

/-! ### Uniform lower bounds and strict positivity of split-moment solutions -/

/-- For any `M ≥ 1`, the `0`-th coordinate of any split-moment probability vector equals `1 / 2`. -/
theorem IsSplitMomentProbVec.apply_zero_eq_one_half {M : ℕ} (hM : 1 ≤ M)
    {w p : Fin (M + 1) → ℝ} (hp : IsSplitMomentProbVec w p) : p 0 = 1 / 2 := by
  have hk0 := hp.2.2 0 hM; simp only [pow_zero, mul_one] at hk0
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (M + 1) ↦ i.1 ≤ 0) p
  have hnot : Finset.univ.filter (fun i : Fin (M + 1) ↦ ¬ i.1 ≤ 0) =
      Finset.univ.filter (fun i : Fin (M + 1) ↦ 1 ≤ i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hzero : Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ 0) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
  rw [hnot, ← hk0, hzero, Finset.sum_singleton, hp.2.1] at hpart; linarith

/-- Explicit positive lower bound on every interior coordinate `1 ≤ y ≤ M - 1` of any split-moment
probability vector `p`, depending only on `w 0`, `w (y - 1)`, `w y`, and `w (y + 1)`. -/
theorem IsSplitMomentProbVec.interior_lower_bound {M : ℕ} {w p : Fin (M + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) (hp : IsSplitMomentProbVec w p)
    {y : ℕ} (hy1 : 1 ≤ y) (hyM : y + 1 ≤ M) :
    (w ⟨y + 1, by omega⟩ - w ⟨y - 1, by omega⟩) * w 0 ^ (y - 1) /
        (2 * w ⟨y, by omega⟩ ^ (y - 1) * (w ⟨y, by omega⟩ + w ⟨y + 1, by omega⟩)) ≤
      p ⟨y, by omega⟩ := by
  let iy : Fin (M + 1) := ⟨y, by omega⟩
  let iym1 : Fin (M + 1) := ⟨y - 1, by omega⟩
  let iyp1 : Fin (M + 1) := ⟨y + 1, by omega⟩
  let Fl : Finset (Fin (M + 1)) := Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ y - 1)
  let Fr : Finset (Fin (M + 1)) := Finset.univ.filter (fun i : Fin (M + 1) ↦ y + 1 ≤ i.1)
  let S : ℝ := ∑ i ∈ Fl, p i * w i ^ (y - 1)
  let R : ℝ := ∑ i ∈ Fr, p i * w i ^ (y - 1)
  have hpow_split : ∀ x : ℝ, x ^ y = x ^ (y - 1) * x := fun x ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hy1]
  have hS_lower : (1 / 2 : ℝ) * w 0 ^ (y - 1) ≤ S := by
    rw [← hp.apply_zero_eq_one_half (by omega)]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp.1 i) (pow_nonneg (hw_pos i).le _))
      (by simp [Fl] : (0 : Fin (M + 1)) ∈ Fl)
  have hSR : S = p iy * w iy ^ (y - 1) + R := by
    have hk1 := hp.2.2 (y - 1) (by omega)
    have hfr_eq : Finset.univ.filter (fun i : Fin (M + 1) ↦ y - 1 + 1 ≤ i.1) = insert iy Fr := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fr, Fin.ext_iff,
        iy]; omega
    rwa [hfr_eq, Finset.sum_insert (by simp [Fr, iy])] at hk1
  have hk2 := hp.2.2 y (by omega)
  have hfl_eq : Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ y) = insert iy Fl := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fl, Fin.ext_iff, iy]
    omega
  rw [hfl_eq, Finset.sum_insert (by simp [Fl, iy]; omega)] at hk2
  have hl_upper : ∑ i ∈ Fl, p i * w i ^ y ≤ S * w iym1 := by
    dsimp [S]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [hpow_split (w i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw_mono.monotone (Fin.le_def.mpr (Finset.mem_filter.mp hi).2))
      (mul_nonneg (hp.1 i) (pow_nonneg (hw_pos i).le _))
  have hr_lower : R * w iyp1 ≤ ∑ i ∈ Fr, p i * w i ^ y := by
    dsimp [R]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [hpow_split (w i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw_mono.monotone (Fin.le_def.mpr (Finset.mem_filter.mp hi).2))
      (mul_nonneg (hp.1 i) (pow_nonneg (hw_pos i).le _))
  have hkey : S * (w iyp1 - w iym1) ≤ p iy * (w iy ^ (y - 1) * (w iy + w iyp1)) := by
    have hcomb : R * w iyp1 ≤ p iy * (w iy ^ (y - 1) * w iy) + S * w iym1 := by
      rw [← hpow_split (w iy)]; linarith [hr_lower, hk2, hl_upper]
    have hR_eq : R = S - p iy * w iy ^ (y - 1) := by linarith [hSR]
    rw [hR_eq] at hcomb; nlinarith
  have hdiff_pos : 0 < w iyp1 - w iym1 :=
    sub_pos.mpr (hw_mono (Fin.lt_def.mpr (by dsimp [iym1, iyp1]; omega)))
  have hden_pos : 0 < 2 * w iy ^ (y - 1) * (w iy + w iyp1) := by
    have := hw_pos iy; have := hw_pos iyp1; positivity
  rw [div_le_iff₀ hden_pos]
  linarith [mul_le_mul_of_nonneg_left hS_lower hdiff_pos.le]

/-- Every entry of a split-moment probability vector for strictly increasing positive weights is
strictly positive. -/
theorem IsSplitMomentProbVec.pos {M : ℕ} (hM : 1 ≤ M) {w p : Fin (M + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) (hp : IsSplitMomentProbVec w p)
    (i : Fin (M + 1)) : 0 < p i := by
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    rw [hi_eq, hp.apply_zero_eq_one_half hM]; norm_num
  · by_cases hiM : i.1 + 1 ≤ M
    · have hlb := hp.interior_lower_bound hw_pos hw_mono (by omega) hiM
      have hdiff_pos : 0 < w ⟨i.1 + 1, by omega⟩ - w ⟨i.1 - 1, by omega⟩ :=
        sub_pos.mpr (hw_mono (Fin.lt_def.mpr (by dsimp; omega)))
      have := hw_pos 0; have := hw_pos ⟨i.1, by omega⟩; have := hw_pos ⟨i.1 + 1, by omega⟩
      exact lt_of_lt_of_le (by positivity) hlb
    · have hi_last : i = Fin.last M := by ext; simp only [Fin.val_last]; omega
      rw [hi_last]
      have hk := hp.2.2 (M - 1) (by omega)
      rw [filter_Ige_last hM, Finset.sum_singleton] at hk
      have hp0_pos : 0 < p 0 * w 0 ^ (M - 1) := by
        rw [hp.apply_zero_eq_one_half hM]; have := hw_pos 0; positivity
      have hprod_pos : 0 < p (Fin.last M) * w (Fin.last M) ^ (M - 1) := by
        rw [← hk]
        exact hp0_pos.trans_le (Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hp.1 j) (pow_nonneg (hw_pos j).le _)) (by simp))
      exact pos_of_mul_pos_left hprod_pos (pow_nonneg (hw_pos (Fin.last M)).le _)

/-! ### Split-moment matrix, nonsingularity, and unique inverse representation -/

/-- The `(M + 1) × (M + 1)` matrix encoding the normalization equation in row `0` and the `M`
split-moment equations `∑_{c ≥ r} p_c w_c^{r-1} - ∑_{c ≤ r-1} p_c w_c^{r-1} = 0` in rows
`1 ≤ r ≤ M`. -/
def splitMomentMatrix (M : ℕ) (w : Fin (M + 1) → ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 then 1 else if c.1 ≤ r.1 - 1 then -(w c ^ (r.1 - 1)) else w c ^ (r.1 - 1)

/-- Definitional unfolding of `splitMomentMatrix`. -/
theorem splitMomentMatrix_def (M : ℕ) (w : Fin (M + 1) → ℝ) :
    splitMomentMatrix M w = Matrix.of fun r c ↦
      if r.1 = 0 then 1 else if c.1 ≤ r.1 - 1 then -(w c ^ (r.1 - 1)) else w c ^ (r.1 - 1) := rfl

/-- Entrywise evaluation of `splitMomentMatrix`. -/
@[simp, grind =]
theorem splitMomentMatrix_apply (M : ℕ) (w : Fin (M + 1) → ℝ) (r c : Fin (M + 1)) :
    splitMomentMatrix M w r c =
      if r.1 = 0 then 1 else if c.1 ≤ r.1 - 1 then -(w c ^ (r.1 - 1)) else w c ^ (r.1 - 1) := rfl

/-- `p` is a split-moment probability vector for `w` if and only if `p ≥ 0` entrywise and
`splitMomentMatrix M w *ᵥ p = Pi.single 0 1`. -/
theorem isSplitMomentProbVec_iff_mulVec {M : ℕ} {w p : Fin (M + 1) → ℝ} :
    IsSplitMomentProbVec w p ↔
      (∀ i, 0 ≤ p i) ∧ splitMomentMatrix M w *ᵥ p = Pi.single 0 1 := by
  rw [isSplitMomentProbVec_iff]
  refine and_congr_right fun _ ↦ ?_
  have hrow_pos {r : Fin (M + 1)} (hr : r.1 ≠ 0) :
      (splitMomentMatrix M w *ᵥ p) r =
        (∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1) ↦ r.1 ≤ c.1), p c * w c ^ (r.1 - 1)) -
        (∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1) ↦ c.1 ≤ r.1 - 1),
          p c * w c ^ (r.1 - 1)) := by
    simp only [Matrix.mulVec, dotProduct, splitMomentMatrix_apply, hr, ↓reduceIte]
    rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin (M + 1) ↦ c.1 ≤ r.1 - 1)
      (fun c ↦ (if c.1 ≤ r.1 - 1 then -(w c ^ (r.1 - 1)) else w c ^ (r.1 - 1)) * p c)).symm]
    have h1 :
        (∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1) ↦ c.1 ≤ r.1 - 1),
          (if c.1 ≤ r.1 - 1 then -(w c ^ (r.1 - 1)) else w c ^ (r.1 - 1)) * p c) =
        -(∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1) ↦ c.1 ≤ r.1 - 1),
          p c * w c ^ (r.1 - 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2, mul_comm]
    have h2 :
        (∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1) ↦ ¬ c.1 ≤ r.1 - 1),
          (if c.1 ≤ r.1 - 1 then -(w c ^ (r.1 - 1)) else w c ^ (r.1 - 1)) * p c) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1) ↦ r.1 ≤ c.1), p c * w c ^ (r.1 - 1) := by
      have hfilt : Finset.univ.filter (fun c : Fin (M + 1) ↦ ¬ c.1 ≤ r.1 - 1) =
          Finset.univ.filter (fun c : Fin (M + 1) ↦ r.1 ≤ c.1) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt]; refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hnc : ¬ c.1 ≤ r.1 - 1 := by have := (Finset.mem_filter.mp hc).2; omega
      simp [hnc, mul_comm]
    rw [h1, h2]; ring
  constructor
  · rintro ⟨hsum, hmom⟩; ext r
    by_cases hr0 : r = 0
    · subst hr0; simpa [Matrix.mulVec, dotProduct] using hsum
    · have hr_val : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      rw [Pi.single_eq_of_ne hr0, hrow_pos hr_val]
      have hk := hmom (r.1 - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r.1)] at hk; linarith
  · intro hvec
    refine ⟨by simpa [Matrix.mulVec, dotProduct] using congr_fun hvec 0, fun k hk ↦ ?_⟩
    let r : Fin (M + 1) := ⟨k + 1, by omega⟩
    have hrow := congr_fun hvec r
    rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff, r]), hrow_pos (by simp [r])] at hrow
    dsimp [r] at hrow; linarith

/-- The kernel of `splitMomentMatrix M w` is trivial whenever `M ≥ 1` and `w` is strictly
increasing with positive entries. -/
theorem mulVec_splitMomentMatrix_eq_zero {M : ℕ} (hM : 1 ≤ M) {w v : Fin (M + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w)
    (hv : splitMomentMatrix M w *ᵥ v = 0) : v = 0 := by
  by_contra hv_ne
  have hv_sum : ∑ i, v i = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hv 0
  have hex_neg : ∃ j : Fin (M + 1), v j < 0 := by
    by_contra! hall_nn
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hall_nn i).mp hv_sum
    exact hv_ne (funext fun i ↦ hall_zero i (Finset.mem_univ i))
  obtain ⟨p, hp⟩ := exists_isSplitMomentProbVec hM hw_pos hw_mono
  have hp_pos : ∀ i, 0 < p i := hp.pos hM hw_pos hw_mono
  let S : Finset (Fin (M + 1)) := Finset.univ.filter (fun i : Fin (M + 1) ↦ v i < 0)
  have hS_ne : S.Nonempty :=
    let ⟨j, hj⟩ := hex_neg; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S (fun i ↦ p i / (-v i)) hS_ne
  have hvi₀ : v i₀ < 0 := (Finset.mem_filter.mp hi₀S).2
  let t : ℝ := p i₀ / (-v i₀)
  let q : Fin (M + 1) → ℝ := p + t • v
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by
    change 0 ≤ p i + t * v i
    by_cases hvi : v i < 0
    · have ht_le : t ≤ p i / (-v i) := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
      linarith [(le_div_iff₀ (neg_pos.mpr hvi)).mp ht_le]
    · push Not at hvi
      exact add_nonneg (hp_pos i).le
        (mul_nonneg (div_nonneg (hp_pos i₀).le (neg_pos.mpr hvi₀).le) hvi)
  have hq_vec : splitMomentMatrix M w *ᵥ q = Pi.single 0 1 := by
    dsimp [q]; rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      (isSplitMomentProbVec_iff_mulVec.mp hp).2, hv, smul_zero, add_zero]
  have hqi₀_pos : 0 < q i₀ :=
    (isSplitMomentProbVec_iff_mulVec.mpr ⟨hq_nn, hq_vec⟩).pos hM hw_pos hw_mono i₀
  have hqi₀_zero : q i₀ = 0 := by
    change p i₀ + (p i₀ / (-v i₀)) * v i₀ = 0; field_simp [hvi₀.ne]; ring
  linarith

/-- For `M ≥ 1` and strictly increasing positive weights `w`, the determinant of
`splitMomentMatrix M w` is a unit in `ℝ` (i.e., nonzero). -/
theorem isUnit_det_splitMomentMatrix {M : ℕ} (hM : 1 ≤ M) {w : Fin (M + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) : IsUnit (splitMomentMatrix M w).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (mulVec_splitMomentMatrix_eq_zero hM hw_pos hw_mono hv_zero)

/-- For `M ≥ 1` and strictly increasing positive weights `w`, `splitMomentMatrix M w` is
invertible. -/
theorem isUnit_splitMomentMatrix {M : ℕ} (hM : 1 ≤ M) {w : Fin (M + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) : IsUnit (splitMomentMatrix M w) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_splitMomentMatrix hM hw_pos hw_mono)

/-- Existence and uniqueness of the split-moment probability vector for `M ≥ 1` and strictly
increasing positive weights `w`. -/
theorem existsUnique_isSplitMomentProbVec {M : ℕ} (hM : 1 ≤ M) {w : Fin (M + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) :
    ∃! p : Fin (M + 1) → ℝ, IsSplitMomentProbVec w p := by
  obtain ⟨p, hp⟩ := exists_isSplitMomentProbVec hM hw_pos hw_mono
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have hdiff : splitMomentMatrix M w *ᵥ (q - p) = 0 := by
    rw [Matrix.mulVec_sub, (isSplitMomentProbVec_iff_mulVec.mp hq).2,
      (isSplitMomentProbVec_iff_mulVec.mp hp).2, sub_self]
  exact sub_eq_zero.mp (mulVec_splitMomentMatrix_eq_zero hM hw_pos hw_mono hdiff)

/-- Explicit matrix-inverse construction `p_M = A_M⁻¹ e_0` of the split-moment probability
vector. -/
noncomputable def splitMomentProbVec (M : ℕ) (w : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  (splitMomentMatrix M w)⁻¹ *ᵥ Pi.single 0 1

/-- Definitional unfolding of `splitMomentProbVec`. -/
theorem splitMomentProbVec_def (M : ℕ) (w : Fin (M + 1) → ℝ) :
    splitMomentProbVec M w = (splitMomentMatrix M w)⁻¹ *ᵥ Pi.single 0 1 := rfl

/-- For `M ≥ 1` and strictly increasing positive weights `w`, `splitMomentProbVec M w` is the
unique split-moment probability vector for `w`. -/
theorem isSplitMomentProbVec_splitMomentProbVec {M : ℕ} (hM : 1 ≤ M) {w : Fin (M + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) :
    IsSplitMomentProbVec w (splitMomentProbVec M w) := by
  obtain ⟨p, hp⟩ := exists_isSplitMomentProbVec hM hw_pos hw_mono
  have heq : splitMomentProbVec M w = p := by
    rw [splitMomentProbVec_def, ← (isSplitMomentProbVec_iff_mulVec.mp hp).2, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_splitMomentMatrix hM hw_pos hw_mono), Matrix.one_mulVec]
  rwa [heq]

/-- Any split-moment probability vector for strictly increasing positive weights coincides with
`splitMomentProbVec M w`. -/
theorem IsSplitMomentProbVec.eq_splitMomentProbVec {M : ℕ} (hM : 1 ≤ M)
    {w p : Fin (M + 1) → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w)
    (hp : IsSplitMomentProbVec w p) : p = splitMomentProbVec M w :=
  (existsUnique_isSplitMomentProbVec hM hw_pos hw_mono).unique hp
    (isSplitMomentProbVec_splitMomentProbVec hM hw_pos hw_mono)

/-! ### Estimator regularity, support sets, and the truncated moment measure -/

/-- A function `f : ℕ → ℝ` is positive, strictly increasing up to `c₀ : ℕ∞`, and constant from
`c₀` onward when `c₀` is finite. -/
def IsIncreasingUpTo (c₀ : ℕ∞) (f : ℕ → ℝ) : Prop :=
  (∀ y : ℕ, 0 < f y) ∧
    (∀ i : ℕ, 1 ≤ i → (i : ℕ∞) ≤ c₀ → f (i - 1) < f i) ∧
    (∀ c : ℕ, c₀ = (c : ℕ∞) → ∀ i : ℕ, c ≤ i → f (i + 1) = f c)

/-- Definitional unfolding of `IsIncreasingUpTo`. -/
theorem isIncreasingUpTo_def (c₀ : ℕ∞) (f : ℕ → ℝ) :
    IsIncreasingUpTo c₀ f =
      ((∀ y : ℕ, 0 < f y) ∧
        (∀ i : ℕ, 1 ≤ i → (i : ℕ∞) ≤ c₀ → f (i - 1) < f i) ∧
        (∀ c : ℕ, c₀ = (c : ℕ∞) → ∀ i : ℕ, c ≤ i → f (i + 1) = f c)) := rfl

/-- Characterization of `IsIncreasingUpTo` by positivity, strict growth up to `c₀`, and
constancy past a finite cutoff. -/
@[simp, grind =]
theorem isIncreasingUpTo_iff {c₀ : ℕ∞} {f : ℕ → ℝ} :
    IsIncreasingUpTo c₀ f ↔
      (∀ y : ℕ, 0 < f y) ∧
        (∀ i : ℕ, 1 ≤ i → (i : ℕ∞) ≤ c₀ → f (i - 1) < f i) ∧
        (∀ c : ℕ, c₀ = (c : ℕ∞) → ∀ i : ℕ, c ≤ i → f (i + 1) = f c) := Iff.rfl

/-- Every value of an `IsIncreasingUpTo` function is strictly positive. -/
theorem IsIncreasingUpTo.pos {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f) (y : ℕ) :
    0 < f y := hf.1 y

/-- When `c₀ = (c : ℕ∞)` is finite, `f y = f c` for all `y ≥ c`. -/
theorem IsIncreasingUpTo.eq_of_ge {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    {c y : ℕ} (hc : c₀ = (c : ℕ∞)) (hcy : c ≤ y) : f y = f c := by
  rcases eq_or_lt_of_le hcy with rfl | hlt
  · rfl
  · rw [← Nat.sub_add_cancel (by omega : 1 ≤ y)]; exact hf.2.2 c hc (y - 1) (by omega)

/-- Any function satisfying `IsIncreasingUpTo c₀ f` is monotone on all of `ℕ`. -/
theorem IsIncreasingUpTo.monotone {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f) :
    Monotone f := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases c₀ with
  | top => exact (by simpa using hf.2.1 (n + 1) (by omega) le_top : f n < f (n + 1)).le
  | coe c =>
    by_cases hnc : n + 1 ≤ c
    · exact (by simpa using hf.2.1 (n + 1) (by omega) (Nat.cast_le.mpr hnc) : f n < f (n + 1)).le
    · rw [hf.eq_of_ge rfl (by omega), hf.eq_of_ge rfl (by omega : c ≤ n + 1)]

/-- On `{0, ..., M}` with `(M : ℕ∞) ≤ c₀`, `f` is strictly increasing. -/
theorem IsIncreasingUpTo.strictMonoOn_Iic {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    {M : ℕ} (hMc : (M : ℕ∞) ≤ c₀) : StrictMono (fun i : Fin (M + 1) ↦ f i.1) := by
  have haux : ∀ a b : ℕ, a < b → b ≤ M → f a < f b := fun a b hab hbM ↦ by
    induction b, hab using Nat.le_induction with
    | base => simpa using hf.2.1 (a + 1) (by omega) ((Nat.cast_le.mpr hbM).trans hMc)
    | succ k _ ih =>
      exact (ih (by omega)).trans
        (by simpa using hf.2.1 (k + 1) (by omega) ((Nat.cast_le.mpr hbM).trans hMc))
  exact fun i j hij ↦ haux i.1 j.1 (Fin.lt_def.mp hij) (Nat.le_of_lt_succ j.is_lt)

/-- At `c₀ = ⊤`, `IsIncreasingUpTo ⊤ f` is equivalent to positivity and `StrictMono f`.
Tagged `@[simp high]` so it simplifies before `isIncreasingUpTo_iff` expands the conjunction. -/
@[simp high]
theorem isIncreasingUpTo_top_iff {f : ℕ → ℝ} :
    IsIncreasingUpTo ⊤ f ↔ (∀ y : ℕ, 0 < f y) ∧ StrictMono f := by
  rw [isIncreasingUpTo_iff]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨hinc, _⟩ ↦ strictMono_nat_of_lt_succ (fun n ↦ by
    simpa using hinc (n + 1) (by omega) le_top),
    fun hmono ↦ ⟨fun i hi _ ↦ hmono (by omega), fun _ hc ↦ nomatch hc⟩⟩

/-- The full prescribed discrete support set `W = {w_i : w_i = f(i - 1), i ≥ 1}`. -/
def supportSet (f : ℕ → ℝ) : Set ℝ := {w : ℝ | ∃ i : ℕ, 1 ≤ i ∧ w = f (i - 1)}

/-- Definitional unfolding of `supportSet`. -/
theorem supportSet_def (f : ℕ → ℝ) : supportSet f = {w : ℝ | ∃ i : ℕ, 1 ≤ i ∧ w = f (i - 1)} := rfl

/-- Membership in `supportSet f`. -/
@[simp, grind =]
theorem mem_supportSet_iff {f : ℕ → ℝ} {w : ℝ} :
    w ∈ supportSet f ↔ ∃ i : ℕ, 1 ≤ i ∧ w = f (i - 1) := Iff.rfl

/-- `supportSet f` coincides with `Set.range f`. -/
theorem supportSet_eq_range (f : ℕ → ℝ) : supportSet f = Set.range f := by
  ext w; simp only [mem_supportSet_iff, Set.mem_range]
  exact ⟨fun ⟨i, _, hw⟩ ↦ ⟨i - 1, hw.symm⟩, fun ⟨y, hw⟩ ↦ ⟨y + 1, by omega, hw.symm⟩⟩

/-- The `M`-truncated discrete support set `W^M = {w_i : w_i = f(i - 1), 1 ≤ i ≤ M + 1}`. -/
def truncatedSupportSet (f : ℕ → ℝ) (M : ℕ) : Set ℝ :=
  {w : ℝ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ M + 1 ∧ w = f (i - 1)}

/-- Definitional unfolding of `truncatedSupportSet`. -/
theorem truncatedSupportSet_def (f : ℕ → ℝ) (M : ℕ) :
    truncatedSupportSet f M = {w : ℝ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ M + 1 ∧ w = f (i - 1)} := rfl

/-- Membership in `truncatedSupportSet f M`. -/
@[simp, grind =]
theorem mem_truncatedSupportSet_iff {f : ℕ → ℝ} {M : ℕ} {w : ℝ} :
    w ∈ truncatedSupportSet f M ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ M + 1 ∧ w = f (i - 1) := Iff.rfl

/-- Every truncated support set is contained in the full support set `supportSet f`. -/
theorem truncatedSupportSet_subset_supportSet (f : ℕ → ℝ) (M : ℕ) :
    truncatedSupportSet f M ⊆ supportSet f := fun _ ⟨i, hi1, _, hw⟩ ↦ ⟨i, hi1, hw⟩

/-- The discrete measure `P_W^M` placing split-moment probability weight `p_M(i)` at `f(i)` for
`0 ≤ i ≤ M`. -/
noncomputable def truncatedMomentMeasure (f : ℕ → ℝ) (M : ℕ) : Measure ℝ :=
  ∑ i : Fin (M + 1),
    ENNReal.ofReal (splitMomentProbVec M (fun j ↦ f j.1) i) • Measure.dirac (f i.1)

/-- Definitional unfolding of `truncatedMomentMeasure`. -/
theorem truncatedMomentMeasure_def (f : ℕ → ℝ) (M : ℕ) :
    truncatedMomentMeasure f M =
      ∑ i : Fin (M + 1),
        ENNReal.ofReal (splitMomentProbVec M (fun j ↦ f j.1) i) • Measure.dirac (f i.1) := rfl

private theorem truncatedMomentMeasure_eq_zero_of_disjoint {f : ℕ → ℝ} {M : ℕ} {s : Set ℝ}
    (hs : ∀ i : Fin (M + 1), f i.1 ∉ s) : truncatedMomentMeasure f M s = 0 := by
  rw [truncatedMomentMeasure_def, sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [Set.indicator_of_notMem (hs i)]

/-- Under `IsIncreasingUpTo c₀ f` and `1 ≤ M ≤ c₀`, `truncatedMomentMeasure f M` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_truncatedMomentMeasure {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) :
    IsProbabilityMeasure (truncatedMomentMeasure f M) := by
  have hp := isSplitMomentProbVec_splitMomentProbVec hM1 (fun i ↦ hf.pos i.1)
    (hf.strictMonoOn_Iic hMc)
  refine ⟨?_⟩; rw [truncatedMomentMeasure_def, sum_apply]
  have hterm : ∀ i : Fin (M + 1),
      (ENNReal.ofReal (splitMomentProbVec M (fun j ↦ f j.1) i) • Measure.dirac (f i.1))
        Set.univ = ENNReal.ofReal (splitMomentProbVec M (fun j ↦ f j.1) i) := fun _ ↦ by simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp.1 i), hp.2.1, ENNReal.ofReal_one]

/-- Real measure of any set `s : Set ℝ` under `truncatedMomentMeasure f M` expressed via
`s.indicator`. -/
theorem truncatedMomentMeasure_real_apply {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) (s : Set ℝ) :
    (truncatedMomentMeasure f M).real s =
      ∑ i : Fin (M + 1),
        s.indicator (fun _ ↦ splitMomentProbVec M (fun j ↦ f j.1) i) (f i.1) := by
  classical
  have hp := isSplitMomentProbVec_splitMomentProbVec hM1 (fun i ↦ hf.pos i.1)
    (hf.strictMonoOn_Iic hMc)
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin (M + 1))),
      (ENNReal.ofReal (splitMomentProbVec M (fun j ↦ f j.1) i) • Measure.dirac (f i.1)) s ≠ ⊤ := by
    intro i _; simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_; rw [Set.indicator_apply]; split_ifs <;> simp
  rw [measureReal_def, truncatedMomentMeasure_def, sum_apply, ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  split_ifs <;> simp [ENNReal.toReal_ofReal (hp.1 i)]

private theorem truncatedMomentMeasure_real_apply_filter {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) (s : Set ℝ)
    [DecidablePred (· ∈ s)] :
    (truncatedMomentMeasure f M).real s =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ f i.1 ∈ s),
        splitMomentProbVec M (fun j ↦ f j.1) i := by
  rw [truncatedMomentMeasure_real_apply hf hM1 hMc s, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : f i.1 ∈ s <;> simp [hi]

/-- Real measure assigned by `truncatedMomentMeasure f M` to the `j`-th support atom `{f j.1}`. -/
theorem truncatedMomentMeasure_real_singleton {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) (j : Fin (M + 1)) :
    (truncatedMomentMeasure f M).real {f j.1} = splitMomentProbVec M (fun i ↦ f i.1) j := by
  classical
  rw [truncatedMomentMeasure_real_apply_filter hf hM1 hMc]
  have hfilt : Finset.univ.filter (fun i : Fin (M + 1) ↦ f i.1 ∈ ({f j.1} : Set ℝ)) = {j} := by
    ext i; simp [(hf.strictMonoOn_Iic hMc).injective.eq_iff]
  rw [hfilt, Finset.sum_singleton]

/-- `truncatedMomentMeasure f M` assigns zero measure to the complement of
`truncatedSupportSet f M`. -/
theorem truncatedMomentMeasure_compl_eq_zero {f : ℕ → ℝ} {M : ℕ} :
    truncatedMomentMeasure f M (truncatedSupportSet f M)ᶜ = 0 :=
  truncatedMomentMeasure_eq_zero_of_disjoint fun i ↦ by
    simp only [Set.mem_compl_iff, not_not]; exact ⟨i.1 + 1, by omega, by omega, by simp⟩

/-- `truncatedMomentMeasure f M` is supported on `[0, ∞)` (assigns zero mass to `(-∞, 0)`). -/
theorem truncatedMomentMeasure_Iio_zero {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    {M : ℕ} : truncatedMomentMeasure f M (Set.Iio 0) = 0 :=
  truncatedMomentMeasure_eq_zero_of_disjoint fun i ↦ by simp [(hf.pos i.1).le]

/-- The set of atoms with nonzero mass under `truncatedMomentMeasure f M` is exactly
`truncatedSupportSet f M`. -/
theorem setOf_truncatedMomentMeasure_singleton_ne_zero {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) :
    {w : ℝ | truncatedMomentMeasure f M {w} ≠ 0} = truncatedSupportSet f M := by
  have hp_pos := (isSplitMomentProbVec_splitMomentProbVec hM1 (fun i ↦ hf.pos i.1)
    (hf.strictMonoOn_Iic hMc)).pos hM1 (fun i ↦ hf.pos i.1) (hf.strictMonoOn_Iic hMc)
  ext w; simp only [Set.mem_ofPred_eq, mem_truncatedSupportSet_iff]
  constructor
  · intro hne; by_contra hnot
    refine hne (truncatedMomentMeasure_eq_zero_of_disjoint fun i ↦ ?_)
    simp only [Set.mem_singleton_iff]; rintro rfl; exact hnot ⟨i.1 + 1, by omega, by omega, by simp⟩
  · rintro ⟨i, hi1, hiM, rfl⟩ hzero
    let j : Fin (M + 1) := ⟨i - 1, by omega⟩
    have hreal : (truncatedMomentMeasure f M).real {f j.1} = 0 := by
      simp [measureReal_def, j, hzero]
    rw [truncatedMomentMeasure_real_singleton hf hM1 hMc j] at hreal; exact (hp_pos j).ne' hreal

/-- Bochner integral of any function `g : ℝ → ℝ` with respect to `truncatedMomentMeasure f M`. -/
theorem integral_truncatedMomentMeasure {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) (g : ℝ → ℝ) :
    ∫ w, g w ∂truncatedMomentMeasure f M =
      ∑ i : Fin (M + 1), splitMomentProbVec M (fun j ↦ f j.1) i * g (f i.1) := by
  have hp := isSplitMomentProbVec_splitMomentProbVec hM1 (fun i ↦ hf.pos i.1)
    (hf.strictMonoOn_Iic hMc)
  rw [truncatedMomentMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hp.1 i)]
  · exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Set Bochner integral of any function `g : ℝ → ℝ` over a measurable set `s` with respect to
`truncatedMomentMeasure f M`. -/
theorem setIntegral_truncatedMomentMeasure {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) {s : Set ℝ} (hs : MeasurableSet s) (g : ℝ → ℝ) :
    ∫ w in s, g w ∂truncatedMomentMeasure f M =
      ∑ i : Fin (M + 1),
        s.indicator (fun w ↦ splitMomentProbVec M (fun j ↦ f j.1) i * g w) (f i.1) := by
  rw [← integral_indicator hs, integral_truncatedMomentMeasure hf hM1 hMc]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : f i.1 ∈ s <;> simp [hi]

private theorem setIntegral_truncatedMomentMeasure_filter {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀)
    {s : Set ℝ} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] (g : ℝ → ℝ) :
    ∫ w in s, g w ∂truncatedMomentMeasure f M =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ f i.1 ∈ s),
        splitMomentProbVec M (fun j ↦ f j.1) i * g (f i.1) := by
  rw [setIntegral_truncatedMomentMeasure hf hM1 hMc hs, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : f i.1 ∈ s <;> simp [hi]

/-- Truncated split-moment theorem: for every `y < M`, `truncatedMomentMeasure f M` balances the
`y`-th partial moment on `(-∞, f y]` against that on `(f y, ∞)`. -/
theorem integral_truncatedMomentMeasure_Iic_eq_Ioi {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀)
    {y : ℕ} (hy : y < M) :
    ∫ w in Set.Iic (f y), w ^ y ∂truncatedMomentMeasure f M =
      ∫ w in Set.Ioi (f y), w ^ y ∂truncatedMomentMeasure f M := by
  classical
  rw [setIntegral_truncatedMomentMeasure_filter hf hM1 hMc measurableSet_Iic,
    setIntegral_truncatedMomentMeasure_filter hf hM1 hMc measurableSet_Ioi]
  have hmono := hf.strictMonoOn_Iic hMc
  have hp := isSplitMomentProbVec_splitMomentProbVec hM1 (fun i ↦ hf.pos i.1) hmono
  let jy : Fin (M + 1) := ⟨y, by omega⟩
  have hfl : Finset.univ.filter (fun i : Fin (M + 1) ↦ f i.1 ∈ Set.Iic (f y)) =
      Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ y) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic]
    constructor
    · intro h
      have h' : (fun j : Fin (M + 1) ↦ f j.1) i ≤ (fun j : Fin (M + 1) ↦ f j.1) jy := h
      exact Fin.le_def.mp (hmono.le_iff_le.mp h')
    · intro h; have hle : i ≤ jy := Fin.le_def.mpr h; exact hmono.monotone hle
  have hfr : Finset.univ.filter (fun i : Fin (M + 1) ↦ f i.1 ∈ Set.Ioi (f y)) =
      Finset.univ.filter (fun i : Fin (M + 1) ↦ y + 1 ≤ i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioi]
    constructor
    · intro h
      have h' : (fun j : Fin (M + 1) ↦ f j.1) jy < (fun j : Fin (M + 1) ↦ f j.1) i := h
      have hlt : y < i.1 := Fin.lt_def.mp (hmono.lt_iff_lt.mp h'); omega
    · intro h; have hyi : jy.1 < i.1 := by change y < i.1; omega
      exact hmono (Fin.lt_def.mpr hyi)
  rw [hfl, hfr]; exact hp.2.2 y hy

/-- Existential formulation of the truncated moment theorem: when `f` satisfies
`IsIncreasingUpTo c₀ f` and `1 ≤ M ≤ c₀`, there exists a discrete probability measure `P_W`
supported on `truncatedSupportSet f M` (with every support point carrying positive mass) that
satisfies all `M` split-moment equations for `y < M`. -/
theorem exists_truncated_moment_measure {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) :
    ∃ P_W : Measure ℝ, IsProbabilityMeasure P_W ∧ P_W (truncatedSupportSet f M)ᶜ = 0 ∧
      {w : ℝ | P_W {w} ≠ 0} = truncatedSupportSet f M ∧
      ∀ y < M, ∫ w in Set.Iic (f y), w ^ y ∂P_W = ∫ w in Set.Ioi (f y), w ^ y ∂P_W :=
  ⟨truncatedMomentMeasure f M, isProbabilityMeasure_truncatedMomentMeasure hf hM1 hMc,
    truncatedMomentMeasure_compl_eq_zero, setOf_truncatedMomentMeasure_singleton_ne_zero hf hM1 hMc,
    fun _ hy ↦ integral_truncatedMomentMeasure_Iic_eq_Ioi hf hM1 hMc hy⟩

/-- Upper-saturation strict moment inequality: for every `y ≥ M` and `0 ≤ x < f M`, the lower
partial `y`-th moment of `truncatedMomentMeasure f M` on `(-∞, x]` is strictly smaller than the
upper partial `y`-th moment on `(x, ∞)`. -/
theorem integral_truncatedMomentMeasure_Iic_lt_Ioi_of_ge {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀)
    {y : ℕ} (hy : M ≤ y) {x : ℝ} (hx0 : 0 ≤ x) (hxf : x < f M) :
    ∫ w in Set.Iic x, w ^ y ∂truncatedMomentMeasure f M <
      ∫ w in Set.Ioi x, w ^ y ∂truncatedMomentMeasure f M := by
  classical
  have hx_fM : 0 < f M := lt_of_le_of_lt hx0 hxf
  rw [setIntegral_truncatedMomentMeasure_filter hf hM1 hMc measurableSet_Iic,
    setIntegral_truncatedMomentMeasure_filter hf hM1 hMc measurableSet_Ioi]
  let w : Fin (M + 1) → ℝ := fun j ↦ f j.1
  let p : Fin (M + 1) → ℝ := splitMomentProbVec M w
  have hw_pos : ∀ i, 0 < w i := fun i ↦ if hi : i = Fin.last M then by simpa [w, hi] using hx_fM
    else hf.pos i.1
  have hw_mono : StrictMono w := hf.strictMonoOn_Iic hMc
  have hp : IsSplitMomentProbVec w p := isSplitMomentProbVec_splitMomentProbVec hM1 hw_pos hw_mono
  have hp_pos : ∀ i, 0 < p i := hp.pos hM1 hw_pos hw_mono
  let d : ℕ := y - (M - 1)
  have hd_ne : d ≠ 0 := by dsimp [d]; omega
  have hy_eq : (M - 1) + d = y := by dsimp [d]; omega
  let Fl : Finset (Fin (M + 1)) := Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ M - 1)
  have hsub : Finset.univ.filter (fun i : Fin (M + 1) ↦ f i.1 ∈ Set.Iic x) ⊆ Fl := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic] at hi
    simp only [Fl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot; have hi_last : i.1 = M := by omega
    rw [hi_last] at hi; linarith
  have hstep1 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ f i.1 ∈ Set.Iic x), p i * f i.1 ^ y) ≤
        ∑ i ∈ Fl, p i * f i.1 ^ y :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
      mul_nonneg (hp.1 i) (pow_nonneg (hw_pos i).le y)
  have hstep2 : ∑ i ∈ Fl, p i * f i.1 ^ y <
      (∑ i ∈ Fl, p i * w i ^ (M - 1)) * w (Fin.last M) ^ d := by
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty ⟨0, by simp [Fl]⟩ fun i hi ↦ ?_
    simp only [Fl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi_lt : i < Fin.last M := by rw [Fin.lt_def, Fin.val_last]; omega
    have hpow_i : f i.1 ^ y = w i ^ (M - 1) * w i ^ d := by dsimp [w]; rw [← pow_add, hy_eq]
    rw [hpow_i, ← mul_assoc]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hw_mono hi_lt) (hw_pos i).le hd_ne)
      (mul_pos (hp_pos i) (pow_pos (hw_pos i) (M - 1)))
  have hk := hp.2.2 (M - 1) (by omega)
  rw [filter_Ige_last hM1, Finset.sum_singleton] at hk
  have hstep3 : (∑ i ∈ Fl, p i * w i ^ (M - 1)) * w (Fin.last M) ^ d = p (Fin.last M) * f M ^ y :=
    by rw [hk, mul_assoc, ← pow_add, hy_eq]; rfl
  have hstep4 : p (Fin.last M) * f M ^ y ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ f i.1 ∈ Set.Ioi x), p i * f i.1 ^ y := by
    simpa [Fin.val_last] using Finset.single_le_sum (f := fun i : Fin (M + 1) ↦ p i * f i.1 ^ y)
      (fun i _ ↦ mul_nonneg (hp.1 i) (pow_nonneg (hw_pos i).le y)) (by simp [hxf] : Fin.last M ∈ _)
  exact (hstep1.trans_lt hstep2).trans_le (hstep3.le.trans hstep4)

/-- For every `y ≥ M`, the upper partial `y`-th moment integral of `truncatedMomentMeasure f M` on
`(f y, ∞)` vanishes (and in particular on `(f M, ∞)` when `y = M` or `c₀ = (M : ℕ∞)`). -/
theorem integral_truncatedMomentMeasure_Ioi_eq_zero_of_ge {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M y : ℕ} (hy : M ≤ y) :
    ∫ w in Set.Ioi (f y), w ^ y ∂truncatedMomentMeasure f M = 0 := by
  have hzero := truncatedMomentMeasure_eq_zero_of_disjoint (f := f) (M := M) (s := Set.Ioi (f y))
    fun i ↦ not_lt_of_ge (hf.monotone ((Nat.le_of_lt_succ i.is_lt).trans hy))
  rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]

/-- Because all atoms of `truncatedMomentMeasure f M` lie in `(-∞, f M]`, the upper partial
moment integral on `(f M, ∞)` vanishes for every `y`. -/
theorem integral_truncatedMomentMeasure_Ioi_f_M_eq_zero {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) (M y : ℕ) :
    ∫ w in Set.Ioi (f M), w ^ y ∂truncatedMomentMeasure f M = 0 := by
  have hzero := truncatedMomentMeasure_eq_zero_of_disjoint (f := f) (M := M) (s := Set.Ioi (f M))
    fun i ↦ not_lt_of_ge (hf.monotone (Nat.le_of_lt_succ i.is_lt))
  rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]

/-! ### Concentration tail bounds and unfloored-exponent counterexample -/

/-- Sharp floored-exponent tail bound for `truncatedMomentMeasure f M`: for every `κ ≥ 1` and
`i : ℕ`, `(truncatedMomentMeasure f M).real (Set.Ici (f i)) ≤ (f ⌊i / κ⌋₊ / f i) ^ ⌊i / κ⌋₊`. -/
theorem truncatedMomentMeasure_real_Ici_le_pow_floor {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀)
    {κ : ℝ} (hκ : 1 ≤ κ) (i : ℕ) :
    (truncatedMomentMeasure f M).real (Set.Ici (f i)) ≤
      (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ (⌊(i : ℝ) / κ⌋₊ : ℕ) := by
  classical
  let k : ℕ := ⌊(i : ℝ) / κ⌋₊
  have hk_le_i : k ≤ i := Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg i) hκ)
  have hfi_pos : 0 < f i := hf.pos i
  have hfk_pos : 0 < f k := hf.pos k
  have hprob : IsProbabilityMeasure (truncatedMomentMeasure f M) :=
    isProbabilityMeasure_truncatedMomentMeasure hf hM1 hMc
  rcases eq_or_lt_of_le (hf.monotone hk_le_i) with hfk_eq | hfk_lt
  · rw [hfk_eq, div_self hfi_pos.ne', one_pow]; exact measureReal_le_one
  · by_cases hfM_lt : f M < f i
    · rw [truncatedMomentMeasure_real_apply_filter hf hM1 hMc]
      have hempty : Finset.univ.filter (fun j : Fin (M + 1) ↦ f j.1 ∈ Set.Ici (f i)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ici, Finset.notMem_empty,
          iff_false, not_le]
        exact (hf.monotone (Nat.le_of_lt_succ j.is_lt)).trans_lt hfM_lt
      rw [hempty, Finset.sum_empty]; positivity
    · push Not at hfM_lt
      have hkM : k < M := by
        by_contra hnot; exact (not_le_of_gt (hfk_lt.trans_le hfM_lt)) (hf.monotone (by omega))
      let w : Fin (M + 1) → ℝ := fun j ↦ f j.1
      let p : Fin (M + 1) → ℝ := splitMomentProbVec M w
      have hp : IsSplitMomentProbVec w p :=
        isSplitMomentProbVec_splitMomentProbVec hM1 (fun j ↦ hf.pos j.1) (hf.strictMonoOn_Iic hMc)
      rw [truncatedMomentMeasure_real_apply_filter hf hM1 hMc]
      change ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ f j.1 ∈ Set.Ici (f i)), p j ≤
        (f k / f i) ^ k
      have hstep1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ f j.1 ∈ Set.Ici (f i)), p j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ f j.1 ∈ Set.Ici (f i)),
            p j * (w j / f i) ^ k :=
        Finset.sum_le_sum fun j hj ↦ le_mul_of_one_le_right (hp.1 j)
          (one_le_pow₀ ((one_le_div hfi_pos).mpr (Finset.mem_filter.mp hj).2))
      have hsub : Finset.univ.filter (fun j : Fin (M + 1) ↦ f j.1 ∈ Set.Ici (f i)) ⊆
          Finset.univ.filter (fun j : Fin (M + 1) ↦ k + 1 ≤ j.1) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ici] at hj ⊢
        by_contra hnot; exact (not_le_of_gt (hfk_lt.trans_le hj)) (hf.monotone (by omega))
      have hstep2 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ f j.1 ∈ Set.Ici (f i)),
              p j * (w j / f i) ^ k ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ k + 1 ≤ j.1),
              p j * (w j / f i) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
          mul_nonneg (hp.1 j) (pow_nonneg (div_nonneg (hf.pos j.1).le hfi_pos.le) k)
      have hstep3 : ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ k + 1 ≤ j.1),
            p j * (w j / f i) ^ k =
          (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 ≤ k), p j * w j ^ k) / f i ^ k := by
        simp_rw [div_pow, ← mul_div_assoc]; rw [← Finset.sum_div, ← hp.2.2 k hkM]
      have hstep4 :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 ≤ k), p j * w j ^ k) ≤ f k ^ k := by
        calc
          (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 ≤ k), p j * w j ^ k)
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 ≤ k), p j * f k ^ k :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hf.pos j.1).le (hf.monotone (Finset.mem_filter.mp hj).2) k)
                (hp.1 j)
          _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 ≤ k), p j) * f k ^ k := by
              rw [← Finset.sum_mul]
          _ ≤ (∑ j : Fin (M + 1), p j) * f k ^ k :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun j _ _ ↦ hp.1 j)
                (pow_nonneg hfk_pos.le k)
          _ = f k ^ k := by rw [hp.2.1, one_mul]
      calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ f j.1 ∈ Set.Ici (f i)), p j
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ k + 1 ≤ j.1),
              p j * (w j / f i) ^ k := hstep1.trans hstep2
        _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 ≤ k),
              p j * w j ^ k) / f i ^ k := hstep3
        _ ≤ f k ^ k / f i ^ k := div_le_div_of_nonneg_right hstep4 (pow_nonneg hfi_pos.le k)
        _ = (f k / f i) ^ k := (div_pow (f k) (f i) k).symm

/-- Real-exponent tail bound corollary: compensating for replacing `⌊i / κ⌋₊` by `(i : ℝ) / κ`
introduces at most one factor of `f i / f ⌊i / κ⌋₊`. -/
theorem truncatedMomentMeasure_real_Ici_le_mul_rpow {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀)
    {κ : ℝ} (hκ : 1 ≤ κ) (i : ℕ) :
    (truncatedMomentMeasure f M).real (Set.Ici (f i)) ≤
      (f i / f ⌊(i : ℝ) / κ⌋₊) * (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) := by
  let k : ℕ := ⌊(i : ℝ) / κ⌋₊
  have hk_le_i : k ≤ i := Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg i) hκ)
  have hfi_pos : 0 < f i := hf.pos i
  have hfk_pos : 0 < f k := hf.pos k
  let r : ℝ := f k / f i
  have hr_pos : 0 < r := div_pos hfk_pos hfi_pos
  have hr_le_one : r ≤ 1 := (div_le_one hfi_pos).mpr (hf.monotone hk_le_i)
  have hexp : (i : ℝ) / κ - 1 ≤ (k : ℝ) := by linarith [Nat.lt_floor_add_one ((i : ℝ) / κ)]
  calc
    (truncatedMomentMeasure f M).real (Set.Ici (f i))
      ≤ r ^ k := truncatedMomentMeasure_real_Ici_le_pow_floor hf hM1 hMc hκ i
    _ = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
    _ ≤ r ^ ((i : ℝ) / κ - 1) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one hexp
    _ = r ^ ((i : ℝ) / κ) / r := Real.rpow_sub_one hr_pos.ne' ((i : ℝ) / κ)
    _ = (f i / f k) * r ^ ((i : ℝ) / κ) := by dsimp [r]; field_simp [hfk_pos.ne', hfi_pos.ne']

/-- Counterexample showing that the unfloored real-exponent bound
`P[W ≥ f(i)] ≤ (f(⌊i / κ⌋) / f(i))^{i / κ}` can fail on genuine affine estimators satisfying all
standing and local hypotheses (`f(y) = y / 5 + 1 / 1000`, `c₀ = ⊤`, `M = 2`, `κ = 2`, `i = 1`). -/
theorem exists_truncatedMomentMeasure_real_Ici_gt_rpow :
    let f : ℕ → ℝ := fun y ↦ (1 / 5 : ℝ) * y + 1 / 1000
    IsIncreasingUpTo ⊤ f ∧ (1 : ℝ) ≤ 2 ∧ ((1 : ℝ) / 2 ≤ (2 : ℕ) + 1) ∧
      (f ⌊(1 : ℝ) / 2⌋₊ / f 1) ^ ((1 : ℝ) / 2) <
        (truncatedMomentMeasure f 2).real (Set.Ici (f 1)) := by
  classical
  intro f
  have hf : IsIncreasingUpTo ⊤ f := by
    rw [isIncreasingUpTo_top_iff]
    refine ⟨fun y ↦ by dsimp [f]; positivity, fun a b hab ↦ ?_⟩
    have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab; dsimp [f]; linarith
  refine ⟨hf, by norm_num, by norm_num, ?_⟩
  have hfloor : ⌊(1 : ℝ) / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hratio : f ⌊(1 : ℝ) / 2⌋₊ / f 1 = 1 / 201 := by rw [hfloor]; dsimp [f]; norm_num
  have hlhs : (f ⌊(1 : ℝ) / 2⌋₊ / f 1) ^ ((1 : ℝ) / 2) < 1 / 2 := by
    rw [hratio, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrhs : (truncatedMomentMeasure f 2).real (Set.Ici (f 1)) = 1 / 2 := by
    rw [truncatedMomentMeasure_real_apply_filter hf (by omega) le_top]
    let w : Fin 3 → ℝ := fun j ↦ f j.1
    let p : Fin 3 → ℝ := splitMomentProbVec 2 w
    have hp : IsSplitMomentProbVec w p :=
      isSplitMomentProbVec_splitMomentProbVec (by omega) (fun j ↦ hf.pos j.1)
        (hf.strictMonoOn_Iic le_top)
    have hp0 : p 0 = 1 / 2 := hp.apply_zero_eq_one_half (by omega)
    have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hp.2.1
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ f i.1 ∈ Set.Ici (f 1)) = {1, 2} := by
      ext i; fin_cases i <;> simp [f, Set.mem_Ici]
    rw [hfilt, Finset.sum_pair (by decide)]
    change p 1 + p 2 = 1 / 2; linarith
  linarith

end Papers.arxiv_2505_21102
