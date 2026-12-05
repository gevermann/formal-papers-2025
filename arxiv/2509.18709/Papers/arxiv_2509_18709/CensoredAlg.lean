module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18709.GeneralOpt
public import Papers.arxiv_2509_18709.CensoredBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Censored Nonstationary Newsvendor: Repaired Algorithm 2 and Epoch Bounds

Definitions, measurability proofs, epoch-count upper bounds (`\label{le:censoredlemmaS}`),
sequential censored-feedback (`alg2RepCensored`) and lost-sale (`alg2RepLostSale`) realizations,
pointwise/a.s. equivalences, collision-null proof, and discrete zero-demand counterexample for
repaired Algorithm 2 (`alg2Rep`) in Section `\ref{sec:censored}` of `arXiv:2509.18709v1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 4. Repaired Algorithm 2 (`alg2Rep`) and Measurability -/

section RepairedAlg2

/-- Recursive state `(epochStart, activeSet)` of repaired Algorithm 2 (`alg2Rep`) with symmetric
lower-gradient restart at `sSup X'`. -/
def alg2RepState (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) : ℕ → ℕ × Set ℝ
  | 0 => (0, Set.Icc 0 xBar)
  | t + 1 =>
      let (l, X) := alg2RepState T xBar h b δ D t
      let x := sSup X
      let X' := {y ∈ X | empGradInterval (newsvendorSubgrad h b) D l t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}
      if X' = ∅ ∨
          (l < t ∧ ∃ s ∈ Finset.Icc l t,
            detectThreshold T δ (t - l) (t - s + 1) < empKsDiffOn D x l (t - 1) s t) ∨
          (l ≤ t ∧ empGradInterval (newsvendorSubgrad h b) D l t (sSup X') <
            -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))) then
        (t + 1, Set.Icc 0 xBar)
      else
        (l, X')

/-- Current epoch start index `l_t` maintained by `alg2Rep`. -/
def alg2RepEpochStart (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : ℕ :=
  (alg2RepState T xBar h b δ D t).1

/-- Current active candidate set `X_t` maintained by `alg2Rep`. -/
def alg2RepActiveSet (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : Set ℝ :=
  (alg2RepState T xBar h b δ D t).2

/-- Order quantity `x_t = sSup X_t` produced by `alg2Rep`. -/
def alg2RepDecision (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : ℝ :=
  sSup (alg2RepActiveSet T xBar h b δ D t)

lemma alg2RepDecision_def (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RepDecision T xBar h b δ D t = sSup (alg2RepActiveSet T xBar h b δ D t) := rfl

/-- Restart trigger predicate at step `t` for `alg2Rep`. -/
def alg2RepRestartAt (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : Prop :=
  let l := alg2RepEpochStart T xBar h b δ D t
  let X := alg2RepActiveSet T xBar h b δ D t
  let x := sSup X
  let X' := {y ∈ X | empGradInterval (newsvendorSubgrad h b) D l t y ≤
    2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}
  X' = ∅ ∨
    (l < t ∧ ∃ s ∈ Finset.Icc l t,
      detectThreshold T δ (t - l) (t - s + 1) < empKsDiffOn D x l (t - 1) s t) ∨
    (l ≤ t ∧ empGradInterval (newsvendorSubgrad h b) D l t (sSup X') <
      -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ)))

lemma alg2RepRestartAt_iff (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RepRestartAt T xBar h b δ D t ↔
      let l := alg2RepEpochStart T xBar h b δ D t
      let X := alg2RepActiveSet T xBar h b δ D t
      let x := sSup X
      let X' := {y ∈ X | empGradInterval (newsvendorSubgrad h b) D l t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}
      X' = ∅ ∨
        (l < t ∧ ∃ s ∈ Finset.Icc l t,
          detectThreshold T δ (t - l) (t - s + 1) < empKsDiffOn D x l (t - 1) s t) ∨
        (l ≤ t ∧ empGradInterval (newsvendorSubgrad h b) D l t (sSup X') <
          -2 * (h + b) *
            Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))) :=
  Iff.rfl

private lemma alg2RepEpochStart_zero (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) :
    alg2RepEpochStart T xBar h b δ D 0 = 0 := rfl

attribute [local instance] Classical.propDecidable in
lemma alg2RepEpochStart_succ (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RepEpochStart T xBar h b δ D (t + 1) =
      if alg2RepRestartAt T xBar h b δ D t then t + 1
      else alg2RepEpochStart T xBar h b δ D t := by
  dsimp only [alg2RepEpochStart, alg2RepRestartAt, alg2RepActiveSet, alg2RepState]
  split_ifs with h1 <;> simp_all

lemma alg2RepEpochStart_le (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RepEpochStart T xBar h b δ D t ≤ t := by
  classical
  induction t with
  | zero => simp [alg2RepEpochStart_zero]
  | succ m ih => rw [alg2RepEpochStart_succ]; split_ifs <;> omega

private lemma alg2RepEpochStart_step (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RepEpochStart T xBar h b δ D (t + 1) = t + 1 ∨
      alg2RepEpochStart T xBar h b δ D (t + 1) = alg2RepEpochStart T xBar h b δ D t := by
  classical
  rw [alg2RepEpochStart_succ]; split_ifs <;> simp

private lemma alg2RepEpochStart_mono (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) :
    Monotone (alg2RepEpochStart T xBar h b δ D) :=
  monotone_of_step (alg2RepEpochStart_le T xBar h b δ D) (alg2RepEpochStart_step T xBar h b δ D)

private lemma alg2RepEpochStart_idemp (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RepEpochStart T xBar h b δ D (alg2RepEpochStart T xBar h b δ D t) =
      alg2RepEpochStart T xBar h b δ D t :=
  idemp_of_step (alg2RepEpochStart_le T xBar h b δ D) (alg2RepEpochStart_step T xBar h b δ D) t

/-- Contiguous epoch partition of `[0, T)` induced by `alg2Rep`. -/
noncomputable def alg2RepEpochPartition (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) :
    IntervalPartition T :=
  mkEpochPartition T (alg2RepEpochStart T xBar h b δ D) (alg2RepEpochStart_le T xBar h b δ D)

lemma alg2RepEpochStart_eq_partStart {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    (τ : Fin (alg2RepEpochPartition T xBar h b δ D).numParts) {t : ℕ}
    (ht1 : (alg2RepEpochPartition T xBar h b δ D).partStart τ ≤ t)
    (ht2 : t < (alg2RepEpochPartition T xBar h b δ D).partEnd τ) :
    alg2RepEpochStart T xBar h b δ D t = (alg2RepEpochPartition T xBar h b δ D).partStart τ :=
  startFn_eq_partStart_of_mk (alg2RepEpochStart_zero T xBar h b δ D)
    (alg2RepEpochStart_mono T xBar h b δ D) (alg2RepEpochStart_idemp T xBar h b δ D) τ ht1 ht2

private lemma alg2RepEpochStart_partEnd_eq_self {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    (τ : Fin (alg2RepEpochPartition T xBar h b δ D).numParts)
    (hτ : τ.val + 1 < (alg2RepEpochPartition T xBar h b δ D).numParts) :
    alg2RepEpochStart T xBar h b δ D ((alg2RepEpochPartition T xBar h b δ D).partEnd τ) =
      (alg2RepEpochPartition T xBar h b δ D).partEnd τ :=
  startFn_partEnd_eq_self_of_mk (alg2RepEpochStart_zero T xBar h b δ D)
    (alg2RepEpochStart_idemp T xBar h b δ D) τ hτ

lemma not_alg2RepRestartAt_of_interior {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    (τ : Fin (alg2RepEpochPartition T xBar h b δ D).numParts) {t : ℕ}
    (ht1 : (alg2RepEpochPartition T xBar h b δ D).partStart τ ≤ t)
    (ht2 : t + 1 < (alg2RepEpochPartition T xBar h b δ D).partEnd τ) :
    ¬ alg2RepRestartAt T xBar h b δ D t := by
  classical
  intro hres
  have h1 := alg2RepEpochStart_eq_partStart τ (ht1.trans (Nat.le_succ t)) ht2
  rw [alg2RepEpochStart_succ, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hres)] at h1
  omega

private lemma alg2RepRestartAt_pred_partEnd {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    (τ : Fin (alg2RepEpochPartition T xBar h b δ D).numParts)
    (hτ : τ.val + 1 < (alg2RepEpochPartition T xBar h b δ D).numParts) :
    alg2RepRestartAt T xBar h b δ D ((alg2RepEpochPartition T xBar h b δ D).partEnd τ - 1) := by
  classical
  let r := (alg2RepEpochPartition T xBar h b δ D).partEnd τ
  have hr_pos : 1 ≤ r :=
    Nat.one_le_of_lt ((alg2RepEpochPartition T xBar h b δ D).partStart_lt_partEnd τ)
  have h1 := alg2RepEpochStart_partEnd_eq_self τ hτ
  have h2 := alg2RepEpochStart_eq_partStart τ
    (Nat.le_sub_one_of_lt ((alg2RepEpochPartition T xBar h b δ D).partStart_lt_partEnd τ))
    (Nat.sub_lt hr_pos Nat.one_pos)
  change alg2RepEpochStart T xBar h b δ D r = r at h1
  rw [show r = (r - 1) + 1 by omega, alg2RepEpochStart_succ] at h1
  by_contra hnot
  rw [ite_eq_right_iff.mpr fun hres ↦ False.elim (hnot hres)] at h1
  have := (alg2RepEpochPartition T xBar h b δ D).partStart_lt_partEnd τ
  dsimp only [r] at h1 h2 hr_pos
  omega

lemma alg2RepActiveSet_eq (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RepActiveSet T xBar h b δ D t =
      alg2ActiveSet T xBar h b δ D (alg2RepEpochStart T xBar h b δ D t) t := by
  induction t with
  | zero => simp [alg2RepActiveSet, alg2RepState]
  | succ m ih =>
    have hm_le := alg2RepEpochStart_le T xBar h b δ D m
    dsimp only [alg2RepActiveSet, alg2RepEpochStart, alg2RepState] at ih hm_le ⊢
    split_ifs with hres
    · exact (alg2ActiveSet_of_le le_rfl).symm
    · simp only [ih, alg2ActiveSet_succ_of_ge hm_le]

private lemma alg2RepActiveSet_nonempty {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar)
    (D : ℕ → ℝ) (t : ℕ) : (alg2RepActiveSet T xBar h b δ D t).Nonempty := by
  induction t with
  | zero => exact ⟨0, ⟨le_rfl, hxBar⟩⟩
  | succ m _ =>
    dsimp only [alg2RepActiveSet, alg2RepState]
    split_ifs with hres
    · exact ⟨0, ⟨le_rfl, hxBar⟩⟩
    · push Not at hres; exact hres.1

lemma alg2RepDecision_mem_Icc {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar)
    (D : ℕ → ℝ) (t : ℕ) : alg2RepDecision T xBar h b δ D t ∈ Set.Icc 0 xBar := by
  rw [alg2RepDecision, alg2RepActiveSet_eq]
  exact sSup_alg2ActiveSet_mem_Icc
    (alg2RepActiveSet_eq T xBar h b δ D t ▸ alg2RepActiveSet_nonempty hxBar D t)

private lemma measurable_empCdfInterval_comp {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ → Ω → ℝ} {s t : ℕ} (hD : ∀ k ≤ t, Measurable (D k)) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable (fun ω ↦ empCdfInterval (fun k ↦ D k ω) s t (x ω)) := by
  rw [show (fun ω ↦ empCdfInterval (fun k ↦ D k ω) s t (x ω)) =
      fun ω ↦ ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t,
        (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (D k ω - x ω) by
    ext ω; rw [empCdfInterval_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hkx : D k ω ≤ x ω <;> simp [hkx]]
  exact measurable_const.mul (Finset.measurable_sum _ fun k hk ↦
    (measurable_const.indicator measurableSet_Iic).comp
      ((hD k (Finset.mem_Icc.mp hk).2).sub hx))

private lemma empCdfInterval_rightContinuous (d : ℕ → ℝ) (s t : ℕ) (y : ℝ) :
    ∃ ε > 0, ∀ z ∈ Set.Ico y (y + ε), empCdfInterval d s t z = empCdfInterval d s t y := by
  let S := (Finset.Icc s t).filter (fun k ↦ y < d k)
  by_cases hS : S.Nonempty
  · let ε := (S.image (fun k ↦ d k - y)).min' (hS.image _)
    have hε : 0 < ε := by
      rw [Finset.lt_min'_iff]; intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact sub_pos.mpr (Finset.mem_filter.mp hk).2
    refine ⟨ε, hε, fun z hz ↦ ?_⟩
    rw [empCdfInterval_def, empCdfInterval_def]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hdy : d k ≤ y
    · simp [hdy, hdy.trans hz.1]
    · push Not at hdy
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hk, hdy⟩
      have hε_le : ε ≤ d k - y := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hkS)
      simp [not_le.mpr hdy, not_le.mpr (by linarith [hz.2] : z < d k)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
    rw [empCdfInterval_def, empCdfInterval_def]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hdy : d k ≤ y := by
      by_contra hgt; push Not at hgt
      have : k ∈ S := Finset.mem_filter.mpr ⟨hk, hgt⟩
      simp [hS] at this
    simp [hdy, hdy.trans hz.1]

private lemma empKsDiffOn_eq_max_iSup_rat (d : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) (s₁ t₁ s₂ t₂ : ℕ) :
    empKsDiffOn d u s₁ t₁ s₂ t₂ =
      max |empCdfInterval d s₁ t₁ u - empCdfInterval d s₂ t₂ u|
        (⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ u then
          |empCdfInterval d s₁ t₁ q - empCdfInterval d s₂ t₂ q| else 0) := by
  have hcdf_bd : ∀ a b y, |empCdfInterval d a b y| ≤ 1 := fun a b y ↦ by
    rw [abs_le, empCdfInterval_def]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc a b, (if d k ≤ y then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
    refine ⟨(by linarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (b - a + 1))) hsum_nn]), ?_⟩
    have hsum : ∑ k ∈ Finset.Icc a b, (if d k ≤ y then (1 : ℝ) else 0) ≤
        ((b - a + 1 : ℕ) : ℝ) := by
      have hle1 : ∑ k ∈ Finset.Icc a b, (if d k ≤ y then (1 : ℝ) else 0) ≤
          ∑ _k ∈ Finset.Icc a b, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
      refine hle1.trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : b + 1 - a ≤ b - a + 1)
    calc ((b - a + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc a b, (if d k ≤ y then (1 : ℝ) else 0)
        ≤ ((b - a + 1 : ℕ) : ℝ)⁻¹ * ((b - a + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hbdd : BddAbove (Set.range fun q : ℚ ↦ if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ u then
      |empCdfInterval d s₁ t₁ q - empCdfInterval d s₂ t₂ q| else 0) := by
    refine ⟨2, ?_⟩; rintro _ ⟨q, rfl⟩; dsimp only; split_ifs
    · exact (abs_sub _ _).trans (by linarith [hcdf_bd s₁ t₁ q, hcdf_bd s₂ t₂ q])
    · norm_num
  refine le_antisymm ((empKsDiffOn_le_iff hu).mpr fun y hy ↦ ?_) (max_le
    (abs_empCdf_sub_le_empKsDiffOn d ⟨hu, le_rfl⟩ s₁ t₁ s₂ t₂)
    (ciSup_le fun q ↦ by
      split_ifs with hq
      · exact abs_empCdf_sub_le_empKsDiffOn d hq s₁ t₁ s₂ t₂
      · exact empKsDiffOn_nonneg d u s₁ t₁ s₂ t₂))
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · exact le_max_left _ _
  · obtain ⟨ε₁, hε₁, hrc₁⟩ := empCdfInterval_rightContinuous d s₁ t₁ y
    obtain ⟨ε₂, hε₂, hrc₂⟩ := empCdfInterval_rightContinuous d s₂ t₂ y
    let hi := min u (min (y + ε₁) (y + ε₂))
    have hy_hi : y < hi := lt_min hlt (lt_min (by linarith) (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hy_hi
    have hq_mem : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ u :=
      ⟨hy.1.trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
    have hq_ico₁ : (q : ℝ) ∈ Set.Ico y (y + ε₁) :=
      ⟨hq1.le, hq2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hq_ico₂ : (q : ℝ) ∈ Set.Ico y (y + ε₂) :=
      ⟨hq1.le, hq2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    calc |empCdfInterval d s₁ t₁ y - empCdfInterval d s₂ t₂ y|
        = |empCdfInterval d s₁ t₁ q - empCdfInterval d s₂ t₂ q| := by
          rw [hrc₁ q hq_ico₁, hrc₂ q hq_ico₂]
      _ ≤ ⨆ q' : ℚ, if 0 ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ u then
            |empCdfInterval d s₁ t₁ q' - empCdfInterval d s₂ t₂ q'| else 0 := by
          have hterm : |empCdfInterval d s₁ t₁ q - empCdfInterval d s₂ t₂ q| =
              if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ u then
                |empCdfInterval d s₁ t₁ q - empCdfInterval d s₂ t₂ q| else 0 :=
            (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hq_mem)).symm
          rw [hterm]; exact le_ciSup hbdd q
      _ ≤ _ := le_max_right _ _

private lemma measurable_empKsDiffOn_comp {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ → Ω → ℝ} {s₁ t₁ s₂ t₂ : ℕ} (hD : ∀ k ≤ max t₁ t₂, Measurable (D k))
    {x : Ω → ℝ} (hx : Measurable x) (hx_nn : ∀ ω, 0 ≤ x ω) :
    Measurable (fun ω ↦ empKsDiffOn (fun k ↦ D k ω) (x ω) s₁ t₁ s₂ t₂) := by
  rw [show (fun ω ↦ empKsDiffOn (fun k ↦ D k ω) (x ω) s₁ t₁ s₂ t₂) =
      fun ω ↦ max |empCdfInterval (fun k ↦ D k ω) s₁ t₁ (x ω) -
          empCdfInterval (fun k ↦ D k ω) s₂ t₂ (x ω)|
        (⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ x ω then
          |empCdfInterval (fun k ↦ D k ω) s₁ t₁ q -
            empCdfInterval (fun k ↦ D k ω) s₂ t₂ q| else 0) by
    ext ω; exact empKsDiffOn_eq_max_iSup_rat (fun k ↦ D k ω) (hx_nn ω) s₁ t₁ s₂ t₂]
  have hm1 : Measurable (fun ω ↦ |empCdfInterval (fun k ↦ D k ω) s₁ t₁ (x ω) -
      empCdfInterval (fun k ↦ D k ω) s₂ t₂ (x ω)|) :=
    ((measurable_empCdfInterval_comp (fun k hk ↦ hD k (hk.trans (le_max_left _ _))) hx).sub
      (measurable_empCdfInterval_comp (fun k hk ↦ hD k (hk.trans (le_max_right _ _))) hx)).norm
  refine hm1.max (Measurable.iSup fun q ↦ ?_)
  have hcond : MeasurableSet {ω | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ x ω} :=
    MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le measurable_const hx)
  refine Measurable.ite hcond ?_ measurable_const
  exact ((measurable_empCdfInterval_comp (fun k hk ↦ hD k (hk.trans (le_max_left _ _)))
      measurable_const).sub
    (measurable_empCdfInterval_comp (fun k hk ↦ hD k (hk.trans (le_max_right _ _)))
      measurable_const)).norm

private lemma measurable_empGradInterval_comp {Ω : Type*} [MeasurableSpace Ω]
    {h b : ℝ} {D : ℕ → Ω → ℝ} {l k : ℕ} (hlk : l ≤ k) (hD : ∀ j ≤ k, Measurable (D j))
    {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (fun ω ↦ empGradInterval (newsvendorSubgrad h b) (fun j ↦ D j ω) l k (g ω)) := by
  have heq : (fun ω ↦ empGradInterval (newsvendorSubgrad h b) (fun j ↦ D j ω) l k (g ω)) =
      fun ω ↦ (h + b) * empCdfInterval (fun j ↦ D j ω) l k (g ω) - b :=
    funext fun ω ↦ empGradInterval_newsvendorSubgrad h b (fun j ↦ D j ω) hlk (g ω)
  rw [heq]
  exact (measurable_const.mul (measurable_empCdfInterval_comp hD hg)).sub measurable_const

private lemma measurable_sSup_alg2ActiveSet {Ω : Type*} [MeasurableSpace Ω]
    {T l m : ℕ} {xBar h b δ : ℝ} (_hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < m, Measurable (D k)) :
    Measurable (fun ω ↦ sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m)) := by
  refine measurable_of_Ioi fun r ↦ ?_
  change MeasurableSet {ω | r < sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m)}
  by_cases hr0 : r < 0
  · have huniv : {ω | r < sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hne : (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m).Nonempty
      · exact hr0.trans_le (sSup_alg2ActiveSet_mem_Icc hne).1
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne, Real.sSup_empty]; exact hr0
    rw [huniv]; exact MeasurableSet.univ
  · push Not at hr0
    have heq : {ω | r < sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m)} =
        ⋃ q : ℚ, if r < (q : ℝ) then
          {ω | (q : ℝ) ∈ alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m} else ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hlt
        have hne : (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m).Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
          rw [hem, Real.sSup_empty] at hlt; linarith
        obtain ⟨z, hz, hrz⟩ := exists_lt_of_lt_csSup hne hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrz
        refine ⟨q, ?_⟩; rw [ite_eq_left_of_eq_true _ _ (eq_true hq1)]
        exact alg2ActiveSet_downward hhb hz (hr0.trans hq1.le) hq2.le
      · rintro ⟨q, hq⟩; split_ifs at hq with hq1
        · exact hq1.trans_le (le_csSup ⟨xBar, fun _ hy ↦
            (alg2ActiveSet_subset_Icc T xBar h b δ (fun k ↦ D k ω) l m hy).2⟩ hq)
        · exact False.elim (Set.notMem_empty ω hq)
    rw [heq]; refine MeasurableSet.iUnion fun q ↦ ?_; split_ifs with hq1
    · have hmem : {ω | (q : ℝ) ∈ alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m} =
          {ω | (q : ℝ) ∈ Set.Icc 0 xBar} ∩ ⋂ k ∈ Finset.Ico l m,
            {ω | empGradInterval (newsvendorSubgrad h b) (fun j ↦ D j ω) l k q ≤
              2 * (h + b) * Real.sqrt
                (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((k - l + 1 : ℕ) : ℝ))} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          mem_alg2ActiveSet_iff]
      rw [hmem]; refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.biInter
        (Finset.Ico l m).countable_toSet fun k hk ↦ ?_)
      have hk' := Finset.mem_Ico.mp (Finset.mem_coe.mp hk)
      exact measurableSet_le (measurable_empGradInterval_comp hk'.1
        (fun j hj ↦ hD j (hj.trans_lt hk'.2)) measurable_const) measurable_const
    · exact MeasurableSet.empty

private lemma measurable_alg2RepEpochStart_and_decision {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k)) :
    ∀ t < T, Measurable (fun ω ↦ alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) t) ∧
      Measurable (fun ω ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨measurable_const, ?_⟩
    simp only [alg2RepDecision, alg2RepActiveSet, alg2RepState]; exact measurable_const
  | succ m ih =>
    obtain ⟨hm_start, hm_dec⟩ := ih (Nat.lt_of_succ_lt ht)
    have hres_meas : MeasurableSet {ω | alg2RepRestartAt T xBar h b δ (fun k ↦ D k ω) m} := by
      have hdecomp : {ω | alg2RepRestartAt T xBar h b δ (fun k ↦ D k ω) m} =
          ⋃ l ∈ Finset.Icc 0 m, ({ω | alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) m = l} ∩
            ({ω | ¬ ((0 : ℝ) ∈ alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l (m + 1))} ∪
              {ω | l < m ∧ ∃ s ∈ Finset.Icc l m,
                detectThreshold T δ (m - l) (m - s + 1) <
                  empKsDiffOn (fun k ↦ D k ω) (alg2RepDecision T xBar h b δ (fun k ↦ D k ω) m)
                    l (m - 1) s m} ∪
              {ω | l ≤ m ∧
                empGradInterval (newsvendorSubgrad h b) (fun k ↦ D k ω) l m
                    (sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l (m + 1))) <
                  -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
                    ((m - l + 1 : ℕ) : ℝ))})) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union]
        constructor
        · intro hres
          refine ⟨alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) m,
            Finset.mem_Icc.mpr ⟨Nat.zero_le _, alg2RepEpochStart_le T xBar h b δ _ m⟩, rfl, ?_⟩
          set l := alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) m
          have hact : alg2RepActiveSet T xBar h b δ (fun k ↦ D k ω) m =
              alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m :=
            alg2RepActiveSet_eq _ _ _ _ _ _ m
          have hX' : {y ∈ alg2RepActiveSet T xBar h b δ (fun k ↦ D k ω) m |
              empGradInterval (newsvendorSubgrad h b) (fun k ↦ D k ω) l m y ≤
                2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
                  ((m - l + 1 : ℕ) : ℝ))} =
              alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l (m + 1) := by
            rw [hact, alg2ActiveSet_succ_of_ge (alg2RepEpochStart_le _ _ _ _ _ _ m)]
          dsimp only [alg2RepRestartAt] at hres
          change _ ∨ _ ∨ _ at hres; rw [hX'] at hres
          rcases hres with hem | hks | hgrad
          · left; left; intro h0; rw [hem] at h0; exact h0
          · left; right; rw [← alg2RepDecision] at hks; exact hks
          · right; exact hgrad
        · rintro ⟨l, hl, hl_eq, hbody⟩
          have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2
          subst hl_eq
          set l := alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) m
          have hact : alg2RepActiveSet T xBar h b δ (fun k ↦ D k ω) m =
              alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m :=
            alg2RepActiveSet_eq _ _ _ _ _ _ m
          have hX' : {y ∈ alg2RepActiveSet T xBar h b δ (fun k ↦ D k ω) m |
              empGradInterval (newsvendorSubgrad h b) (fun k ↦ D k ω) l m y ≤
                2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
                  ((m - l + 1 : ℕ) : ℝ))} =
              alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l (m + 1) := by
            rw [hact, alg2ActiveSet_succ_of_ge hlm]
          dsimp only [alg2RepRestartAt]; change _ ∨ _ ∨ _; rw [hX']
          rcases hbody with (h0 | hks) | hgrad
          · left; by_contra hne
            obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
            exact h0 (alg2ActiveSet_downward hhb hz le_rfl
              (alg2ActiveSet_subset_Icc _ _ _ _ _ _ _ _ hz).1)
          · right; left; rw [alg2RepDecision] at hks; exact hks
          · right; right; exact hgrad
      rw [hdecomp]
      refine MeasurableSet.biUnion (Finset.Icc 0 m).countable_toSet fun l hl ↦ ?_
      have hlm : l ≤ m := (Finset.mem_Icc.mp (Finset.mem_coe.mp hl)).2
      refine MeasurableSet.inter (hm_start (measurableSet_singleton l))
        (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_)
      · have h0_eq : {ω | ¬ ((0 : ℝ) ∈ alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l (m + 1))} =
            (⋂ k ∈ Finset.Ico l (m + 1),
              {ω | empGradInterval (newsvendorSubgrad h b) (fun j ↦ D j ω) l k 0 ≤
                2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
                  ((k - l + 1 : ℕ) : ℝ))})ᶜ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter,
            mem_alg2ActiveSet_iff, Set.mem_Icc, le_rfl, hxBar, and_self, true_and]
        rw [h0_eq]; refine (MeasurableSet.biInter (Finset.Ico l (m + 1)).countable_toSet
          fun k hk ↦ ?_).compl
        have hk' := Finset.mem_Ico.mp (Finset.mem_def.mpr hk)
        exact measurableSet_le (measurable_empGradInterval_comp hk'.1
          (fun j hj ↦ hD j (hj.trans_lt (hk'.2.trans ht))) measurable_const) measurable_const
      · rw [show {ω | l < m ∧ ∃ s ∈ Finset.Icc l m,
            detectThreshold T δ (m - l) (m - s + 1) <
              empKsDiffOn (fun k ↦ D k ω) (alg2RepDecision T xBar h b δ (fun k ↦ D k ω) m)
                l (m - 1) s m} =
            {ω | l < m} ∩ ⋃ s ∈ Finset.Icc l m,
              {ω | detectThreshold T δ (m - l) (m - s + 1) <
                empKsDiffOn (fun k ↦ D k ω) (alg2RepDecision T xBar h b δ (fun k ↦ D k ω) m)
                  l (m - 1) s m} by ext ω; simp]
        refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.biUnion
          (Finset.Icc l m).countable_toSet fun s hs ↦ ?_)
        have hs' := Finset.mem_Icc.mp (Finset.mem_coe.mp hs)
        have hm_ks := measurable_empKsDiffOn_comp (s₁ := l) (t₁ := m - 1) (s₂ := s) (t₂ := m)
          (fun k hk ↦ hD k (hk.trans_lt (by omega))) hm_dec
          (fun ω ↦ (alg2RepDecision_mem_Icc hxBar (fun k ↦ D k ω) m).1)
        exact measurableSet_lt measurable_const hm_ks
      · rw [show {ω | l ≤ m ∧
            empGradInterval (newsvendorSubgrad h b) (fun k ↦ D k ω) l m
                (sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l (m + 1))) <
              -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
                ((m - l + 1 : ℕ) : ℝ))} =
            {ω | l ≤ m} ∩ {ω | empGradInterval (newsvendorSubgrad h b) (fun k ↦ D k ω) l m
                (sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l (m + 1))) <
              -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
                ((m - l + 1 : ℕ) : ℝ))} by ext ω; simp]
        refine MeasurableSet.inter (MeasurableSet.const _) ?_
        have hm_sup := measurable_sSup_alg2ActiveSet (T := T) (l := l) (m := m + 1)
          (h := h) (b := b) (δ := δ) hxBar hhb fun k hk ↦ hD k (hk.trans ht)
        exact measurableSet_lt
          (measurable_empGradInterval_comp hlm (fun k hk ↦ hD k (by omega)) hm_sup)
          measurable_const
    refine ⟨?_, ?_⟩
    · simp_rw [alg2RepEpochStart_succ]
      exact Measurable.ite hres_meas measurable_const hm_start
    · have hdec_eq : (fun ω ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) (m + 1)) =
          fun ω ↦ sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω)
            (alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) (m + 1)) (m + 1)) :=
        funext fun ω ↦ by rw [alg2RepDecision, alg2RepActiveSet_eq]
      rw [hdec_eq]
      have hdecomp_d : (fun ω ↦ sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω)
          (alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) (m + 1)) (m + 1))) =
          fun ω ↦ ∑ l ∈ Finset.Icc 0 (m + 1),
            if alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) (m + 1) = l then
              sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l (m + 1)) else 0 := by
        ext ω
        have hl_mem : alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) (m + 1) ∈
            Finset.Icc 0 (m + 1) :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, alg2RepEpochStart_le _ _ _ _ _ _ (m + 1)⟩
        rw [Finset.sum_eq_single (alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) (m + 1))]
        · simp
        · intro l _ hne; simp [hne.symm]
        · intro hnot; exact False.elim (hnot hl_mem)
      rw [hdecomp_d]
      have hm_start1 : Measurable (fun ω ↦
          alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) (m + 1)) := by
        simp_rw [alg2RepEpochStart_succ]; exact Measurable.ite hres_meas measurable_const hm_start
      exact Finset.measurable_sum _ fun l _ ↦
        Measurable.ite (hm_start1 (measurableSet_singleton l))
          (measurable_sSup_alg2ActiveSet hxBar hhb fun k hk ↦ hD k (hk.trans ht))
          measurable_const

/-- Measurability of the epoch start index `alg2RepEpochStart` for `t < T`. -/
theorem measurable_alg2RepEpochStart {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k)) {t : ℕ} (ht : t < T) :
    Measurable (fun ω ↦ alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) t) :=
  (measurable_alg2RepEpochStart_and_decision hxBar hhb hD t ht).1

/-- Measurability of the order decision `alg2RepDecision` for `t < T`. -/
theorem measurable_alg2RepDecision {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k)) {t : ℕ} (ht : t < T) :
    Measurable (fun ω ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) :=
  (measurable_alg2RepEpochStart_and_decision hxBar hhb hD t ht).2

end RepairedAlg2

/-! ### 5. Epoch Counting Bounds for Repaired Algorithm 2 (`\label{le:censoredlemmaS}`) -/

section EpochCount

lemma cdf_eq_zero_and_xBar_of_continuous {xBar : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc 0 xBar)ᶜ = 0) (hcont : Continuous (cdf ν)) :
    cdf ν 0 = 0 ∧ cdf ν xBar = 1 := by
  refine ⟨?_, ?_⟩
  · have hneg : ∀ y < (0 : ℝ), cdf ν y = 0 := fun y hy ↦ by
      rw [cdf_eq_real, measureReal_eq_zero_iff]
      refine measure_mono_null (fun d hd ↦ ?_) hsupp
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
      exact Or.inl (lt_of_le_of_lt hd hy)
    obtain ⟨u, _, hu_lt, hu_lim⟩ := exists_seq_strictMono_tendsto (0 : ℝ)
    have hlim : Tendsto (fun n ↦ cdf ν (u n)) atTop (𝓝 (cdf ν 0)) :=
      (hcont.tendsto 0).comp hu_lim
    rw [show (fun n ↦ cdf ν (u n)) = fun _ ↦ (0 : ℝ) from funext fun n ↦ hneg (u n) (hu_lt n)]
      at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rw [cdf_eq_real]
    have hcompl : ν (Set.Iic xBar)ᶜ = 0 := by
      refine measure_mono_null (fun d hd ↦ ?_) hsupp
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hd
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]; exact Or.inr hd
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).mp hcompl, ENNReal.toReal_one]

/-- Every probability distribution supported on `[0, xBar]` with continuous CDF admits a critical
point `xStar ∈ [0, xBar]` where `newsvendorGrad h b ν xStar = 0`. -/
theorem exists_newsvendorGrad_eq_zero {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ν (Set.Icc 0 xBar)ᶜ = 0)
    (hcont : Continuous (cdf ν)) :
    ∃ xStar ∈ Set.Icc 0 xBar, newsvendorGrad h b ν xStar = 0 := by
  obtain ⟨h0, h1⟩ := cdf_eq_zero_and_xBar_of_continuous hsupp hcont
  have hg0 : newsvendorGrad h b ν 0 = -b := by rw [newsvendorGrad_def, h0]; ring
  have hg1 : newsvendorGrad h b ν xBar = h := by rw [newsvendorGrad_def, h1]; ring
  have hgc : ContinuousOn (newsvendorGrad h b ν) (Set.Icc 0 xBar) :=
    ((continuous_const.mul hcont).sub continuous_const).continuousOn
  exact intermediate_value_Icc hxBar hgc
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)

private lemma log_two_sq_div_nonneg {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ Real.log (2 * (T : ℝ) ^ 2 / δ) := by
  refine Real.log_nonneg ?_
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hnum : 1 ≤ 2 * (T : ℝ) ^ 2 := by nlinarith
  rw [one_le_div hδ0]; linarith

private lemma one_le_sqrt_log_two_sq_div {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) := by
  rw [Real.le_sqrt (by norm_num) (log_two_sq_div_nonneg (by omega) hδ0 hδ1),
    Real.le_log_iff_exp_le (by positivity)]
  have hexp := Real.exp_one_lt_d9
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hnum : 8 ≤ 2 * (T : ℝ) ^ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  linarith

private lemma not_alg2RepRestartAt_of_tvVariation_le {T : ℕ} (hT : 1 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ k < T, IsProbabilityMeasure (G k))
    (hsupp : ∀ k < T, G k (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ k < T, Continuous (cdf (G k)))
    {d : ℕ → ℝ} (hgood : ∀ s t, s ≤ t → t < T →
      ksSupInterval d G s t ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)))
    {t : ℕ} (ht : t < T)
    (htv : tvVariation G (alg2RepEpochStart T xBar h b δ d t) t ≤
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
        ((t - alg2RepEpochStart T xBar h b δ d t + 1 : ℕ) : ℝ))) :
    ¬ alg2RepRestartAt T xBar h b δ d t := by
  set l := alg2RepEpochStart T xBar h b δ d t
  have hlt : l ≤ t := alg2RepEpochStart_le T xBar h b δ d t
  have hlT : l < T := hlt.trans_lt ht
  have _ : IsProbabilityMeasure (G l) := hG l hlT
  obtain ⟨xStar, hxStar, hgStar⟩ :=
    exists_newsvendorGrad_eq_zero hh hb hxBar (hsupp l hlT) (hcont l hlT)
  have hhb : 0 ≤ h + b := add_nonneg hh hb
  have hL_nn := log_two_sq_div_nonneg hT hδ0 hδ1
  have hab_grad : ∀ k ∈ Finset.Ico l (t + 1),
      |empGradInterval (newsvendorSubgrad h b) d l k xStar| ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((k - l + 1 : ℕ) : ℝ)) := by
    intro k hk
    obtain ⟨hlk, hkt1⟩ := Finset.mem_Ico.mp hk
    have hkt : k ≤ t := Nat.lt_succ_iff.mp hkt1
    have hks := (abs_empCdf_sub_avgCdf_le_ksSupInterval d G l k xStar).trans
      (hgood l k hlk (hkt.trans_lt ht))
    have havg := abs_avgCdfInterval_sub_le_tvVariation
      (fun j hj ↦ hG j ((Finset.mem_Icc.mp hj).2.trans_lt ht)) le_rfl hlk hkt le_rfl le_rfl hlt
      xStar
    rw [avgCdfInterval_self] at havg
    have htv_k : tvVariation G l t ≤
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((k - l + 1 : ℕ) : ℝ)) :=
      htv.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hL_nn (by positivity)
        (by exact_mod_cast (by omega : k - l + 1 ≤ t - l + 1))))
    have hcdf_diff : |empCdfInterval d l k xStar - cdf (G l) xStar| ≤
        2 * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((k - l + 1 : ℕ) : ℝ)) := by
      have htri := abs_sub_le (empCdfInterval d l k xStar) (avgCdfInterval G l k xStar)
        (cdf (G l) xStar)
      linarith
    rw [empGradInterval_newsvendorSubgrad h b d hlk xStar]
    have hrew : (h + b) * empCdfInterval d l k xStar - b =
        (h + b) * (empCdfInterval d l k xStar - cdf (G l) xStar) +
          newsvendorGrad h b (G l) xStar := by rw [newsvendorGrad_def]; ring
    rw [hrew, hgStar, add_zero, abs_mul, abs_of_nonneg hhb]
    nlinarith
  let X' := alg2ActiveSet T xBar h b δ d l (t + 1)
  have hxStar_mem : xStar ∈ X' :=
    mem_alg2ActiveSet_iff.mpr ⟨hxStar, fun k hk ↦ (le_abs_self _).trans (hab_grad k hk)⟩
  have hX'_eq : {y ∈ alg2RepActiveSet T xBar h b δ d t |
      empGradInterval (newsvendorSubgrad h b) d l t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))} = X' := by
    rw [alg2RepActiveSet_eq]
    change {y ∈ alg2ActiveSet T xBar h b δ d l t |
      empGradInterval (newsvendorSubgrad h b) d l t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))} = X'
    exact (alg2ActiveSet_succ_of_ge hlt).symm
  dsimp only [alg2RepRestartAt]; rw [hX'_eq]
  rintro (hem | ⟨hlt_strict, s, hs, hks_gt⟩ | ⟨_, hgrad_lt⟩)
  · rw [hem] at hxStar_mem; exact hxStar_mem
  · obtain ⟨hls, hst⟩ := Finset.mem_Icc.mp hs
    have htri := empKsDiff_le_ksSup_add_ksSup_add_tvVariation (D := d) (G := G) (a := l) (b := t)
      (s₁ := l) (t₁ := t - 1) (s₂ := s) (t₂ := t)
      (fun j hj ↦ hG j ((Finset.mem_Icc.mp hj).2.trans_lt ht)) le_rfl (by omega) (by omega)
      hls hst le_rfl
    have hg1 := hgood l (t - 1) (by omega) (by omega)
    rw [show t - 1 - l + 1 = t - l by omega] at hg1
    have htv_lt : tvVariation G l t ≤
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l : ℕ) : ℝ)) :=
      htv.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hL_nn
        (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : t - l ≤ t - l + 1))))
    have hks_le := (empKsDiffOn_le_empKsDiff d (sSup (alg2RepActiveSet T xBar h b δ d t))
      l (t - 1) s t).trans htri
    rw [detectThreshold_def] at hks_gt
    linarith [hgood s t hst ht,
      Real.sqrt_nonneg (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ))]
  · have hxStar_le : xStar ≤ sSup X' :=
      le_csSup ⟨xBar, fun _ hy ↦ (alg2ActiveSet_subset_Icc T xBar h b δ d l (t + 1) hy).2⟩
        hxStar_mem
    have hcdf_mono : empCdfInterval d l t xStar ≤ empCdfInterval d l t (sSup X') := by
      rw [empCdfInterval_def, empCdfInterval_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      by_cases h1 : d j ≤ xStar
      · simp [h1, h1.trans hxStar_le]
      · by_cases h2 : d j ≤ sSup X' <;> simp [h1, h2]
    have hgrad_mono : empGradInterval (newsvendorSubgrad h b) d l t xStar ≤
        empGradInterval (newsvendorSubgrad h b) d l t (sSup X') := by
      rw [empGradInterval_newsvendorSubgrad h b d hlt, empGradInterval_newsvendorSubgrad h b d hlt]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hcdf_mono hhb) b
    have hgrad_t := (abs_le.mp (hab_grad t (Finset.mem_Ico.mpr ⟨hlt, Nat.lt_succ_self t⟩))).1
    linarith

lemma switchCount_ge_sum_ite_rep {T : ℕ} (G : ℕ → Measure ℝ) [DecidableEq (Measure ℝ)] :
    (∑ t ∈ Finset.Ioc 0 (T - 1), if G t = G (t - 1) then 0 else 1) ≤ switchCount G 0 (T - 1) := by
  rw [switchCount_def]
  exact le_of_eq (Finset.sum_congr rfl fun t _ ↦ by by_cases h : G t = G (t - 1) <;> simp [h])

/-- Switch-count epoch bound for `alg2Rep` (`\label{le:censoredlemmaS}` (1)). -/
theorem alg2Rep_numParts_le_switch {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} {ω : Ω} (hgood : ω ∈ goodEvent T δ G D) :
    (alg2RepEpochPartition T xBar h b δ (fun k ↦ D k ω)).numParts ≤
      switchCount G 0 (T - 1) + 1 := by
  classical
  let d : ℕ → ℝ := fun k ↦ D k ω
  let P := alg2RepEpochPartition T xBar h b δ d
  obtain ⟨Q, hQ_num, hQ_const⟩ := exists_switch_partition hT G (switchCount_ge_sum_ite_rep G)
  refine (numParts_le_of_no_contained_epoch P Q fun τ hτ k ⟨hk1, hk2⟩ ↦ ?_).trans hQ_num
  have hst_lt := P.partStart_lt_partEnd τ
  have ht_T : P.partEnd τ - 1 < T := lt_of_lt_of_le (by omega) (P.partEnd_le τ)
  have hres := alg2RepRestartAt_pred_partEnd (T := T) (xBar := xBar) (h := h) (b := b) (δ := δ)
    (D := d) τ hτ
  have hstart : alg2RepEpochStart T xBar h b δ d (P.partEnd τ - 1) = P.partStart τ :=
    alg2RepEpochStart_eq_partStart τ (by change P.partStart τ ≤ P.partEnd τ - 1; omega)
      (by change P.partEnd τ - 1 < P.partEnd τ; omega)
  refine not_alg2RepRestartAt_of_tvVariation_le hT hδ0 hδ1 hh hb hxBar hG hsupp hcont
    (mem_goodEvent_iff.mp hgood) ht_T ?_ hres
  rw [hstart, tvVariation_def, Finset.sum_eq_zero fun u hu ↦ by
    have hu' := Finset.mem_Ioc.mp hu
    rw [hQ_const k u (u - 1) (by omega) (by omega) (by omega) (by omega), probTvDist_self]]
  exact Real.sqrt_nonneg _

/-- Total-variation epoch bound for `alg2Rep` (`\label{le:censoredlemmaS}` (2)). -/
theorem alg2Rep_numParts_le_tv {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} {ω : Ω} (hgood : ω ∈ goodEvent T δ G D) :
    ((alg2RepEpochPartition T xBar h b δ (fun k ↦ D k ω)).numParts : ℝ) ≤
      2 * (tvVariation G 0 (T - 1)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  let d : ℕ → ℝ := fun k ↦ D k ω
  let P := alg2RepEpochPartition T xBar h b δ d
  rcases eq_or_lt_of_le hT with rfl | hT2
  · exact ((Nat.cast_le.mpr P.numParts_le).trans_eq Nat.cast_one).trans
      (le_add_of_nonneg_left (by have := tvVariation_nonneg G 0 0; positivity))
  · obtain ⟨Q, hQ_var, hQ_num⟩ := exists_variation_partition hT (v := fun t ↦
      probTvDist (G t) (G (t - 1))) (fun _ ↦ probTvDist_nonneg _ _) (tvVariation_nonneg G 0 (T - 1))
      (by simp [tvVariation_def])
    refine (Nat.cast_le.mpr
      (numParts_le_of_no_contained_epoch P Q fun τ hτ k ⟨hk1, hk2⟩ ↦ ?_)).trans hQ_num
    have hst_lt := P.partStart_lt_partEnd τ
    have ht_T : P.partEnd τ - 1 < T := lt_of_lt_of_le (by omega) (P.partEnd_le τ)
    have hres := alg2RepRestartAt_pred_partEnd (T := T) (xBar := xBar) (h := h) (b := b) (δ := δ)
      (D := d) τ hτ
    have hstart : alg2RepEpochStart T xBar h b δ d (P.partEnd τ - 1) = P.partStart τ :=
      alg2RepEpochStart_eq_partStart τ (by change P.partStart τ ≤ P.partEnd τ - 1; omega)
        (by change P.partEnd τ - 1 < P.partEnd τ; omega)
    refine not_alg2RepRestartAt_of_tvVariation_le hT hδ0 hδ1 hh hb hxBar hG hsupp hcont
      (mem_goodEvent_iff.mp hgood) ht_T ?_ hres
    rw [hstart]
    have h1 : 1 / Real.sqrt ((P.partEnd τ - 1 - P.partStart τ + 1 : ℕ) : ℝ) ≤
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
          ((P.partEnd τ - 1 - P.partStart τ + 1 : ℕ) : ℝ)) := by
      rw [Real.sqrt_div (log_two_sq_div_nonneg hT hδ0 hδ1), one_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (one_le_sqrt_log_two_sq_div hT2 hδ0 hδ1)
        (Real.sqrt_nonneg _)
    exact ((tvVariation_mono hk1 (by omega : P.partEnd τ - 1 ≤ Q.partEnd k - 1)).trans (by
      simpa [tvVariation_def] using hQ_var k)).trans ((one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by
          rw [Q.partLen_def]; omega : P.partEnd τ - 1 - P.partStart τ + 1 ≤ Q.partLen k)))).trans
      h1)

end EpochCount

/-! ### 6. Sequential Censored & Lost-Sale Realizations, Equivalences, and Counterexample -/

section SequentialAndEquiv

private lemma alg2RepEpochStart_eq_of_between {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    {t k : ℕ} (hk1 : alg2RepEpochStart T xBar h b δ D t ≤ k) (hk2 : k ≤ t) :
    alg2RepEpochStart T xBar h b δ D k = alg2RepEpochStart T xBar h b δ D t :=
  le_antisymm (alg2RepEpochStart_mono T xBar h b δ D hk2)
    ((alg2RepEpochStart_idemp T xBar h b δ D t).symm.trans_le
      (alg2RepEpochStart_mono T xBar h b δ D hk1))

private lemma alg2RepActiveSet_subset_of_between {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    {t k : ℕ} (hk1 : alg2RepEpochStart T xBar h b δ D t ≤ k) (hk2 : k ≤ t) :
    alg2RepActiveSet T xBar h b δ D t ⊆ alg2RepActiveSet T xBar h b δ D k := by
  rw [alg2RepActiveSet_eq, alg2RepActiveSet_eq, alg2RepEpochStart_eq_of_between hk1 hk2]
  exact alg2ActiveSet_antitone hk2

/-- Any candidate remaining in `alg2RepActiveSet` at step `t` is at most every earlier
decision `alg2RepDecision ... k` within the same epoch (`l_t ≤ k ≤ t`). -/
theorem le_alg2RepDecision_of_mem_epoch {T : ℕ} {xBar h b δ : ℝ}
    {D : ℕ → ℝ} {t k : ℕ} (hk1 : alg2RepEpochStart T xBar h b δ D t ≤ k) (hk2 : k ≤ t)
    {y : ℝ} (hy : y ∈ alg2RepActiveSet T xBar h b δ D t) :
    y ≤ alg2RepDecision T xBar h b δ D k := by
  rw [alg2RepDecision_def]
  refine le_csSup ⟨xBar, fun z hz ↦ ?_⟩ (alg2RepActiveSet_subset_of_between hk1 hk2 hy)
  rw [alg2RepActiveSet_eq] at hz; exact (alg2ActiveSet_subset_Icc T xBar h b δ D _ k hz).2

/-- Within any epoch `[l_t, t]`, `alg2RepDecision` is antitone (`x_t ≤ x_k` for `l_t ≤ k ≤ t`). -/
theorem alg2RepDecision_antitone_on_epoch {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar)
    {D : ℕ → ℝ} {t k : ℕ} (hk1 : alg2RepEpochStart T xBar h b δ D t ≤ k) (hk2 : k ≤ t) :
    alg2RepDecision T xBar h b δ D t ≤ alg2RepDecision T xBar h b δ D k :=
  alg2RepDecision_def T xBar h b δ D t ▸ csSup_le (alg2RepActiveSet_nonempty hxBar D t)
    fun _ hy ↦ le_alg2RepDecision_of_mem_epoch hk1 hk2 hy

/-- Causality of `alg2RepState`: the state at step `t` depends only on `D k` for `k < t`. -/
theorem alg2RepState_congr_lt {T : ℕ} {xBar h b δ : ℝ} {D₁ D₂ : ℕ → ℝ} {t : ℕ}
    (hD : ∀ k < t, D₁ k = D₂ k) :
    alg2RepState T xBar h b δ D₁ t = alg2RepState T xBar h b δ D₂ t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    have hD_le : ∀ {a b}, b ≤ m → ∀ k ∈ Finset.Icc a b, D₁ k = D₂ k := fun hb k hk ↦
      hD k (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hk).2.trans hb))
    have hm := ih fun k hk ↦ hD k (Nat.lt_succ_of_lt hk)
    have hgrad : ∀ l y, empGradInterval (newsvendorSubgrad h b) D₁ l m y =
        empGradInterval (newsvendorSubgrad h b) D₂ l m y := fun l y ↦ by
      rw [empGradInterval_def, empGradInterval_def]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hD_le le_rfl k hk]
    have hcdf : ∀ a b, b ≤ m → ∀ y, empCdfInterval D₁ a b y = empCdfInterval D₂ a b y :=
      fun a b hb y ↦ by
        rw [empCdfInterval_def, empCdfInterval_def]; congr 1
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hD_le hb k hk]
    have hks : ∀ u l s, empKsDiffOn D₁ u l (m - 1) s m = empKsDiffOn D₂ u l (m - 1) s m :=
      fun u l s ↦ by simp_rw [empKsDiffOn_def, hcdf _ _ (Nat.sub_le m 1), hcdf _ _ le_rfl]
    dsimp only [alg2RepState]; rw [← hm]; simp_rw [hgrad, hks]

/-- Causality of `alg2RepDecision`: `alg2RepDecision ... t` depends only on `D k` for `k < t`. -/
theorem alg2RepDecision_congr_lt {T : ℕ} {xBar h b δ : ℝ} {D₁ D₂ : ℕ → ℝ} {t : ℕ}
    (hD : ∀ k < t, D₁ k = D₂ k) :
    alg2RepDecision T xBar h b δ D₁ t = alg2RepDecision T xBar h b δ D₂ t := by
  rw [alg2RepDecision_def, alg2RepActiveSet, alg2RepDecision_def, alg2RepActiveSet,
    alg2RepState_congr_lt hD]

/-- Censored-feedback recursive state `(epochStart, activeSet, xHist, dHatHist)` of repaired
Algorithm 2, querying demand strictly via `obs t (sSup X)`. -/
def alg2RepCensoredState (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) :
    ℕ → ℕ × Set ℝ × (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (0, Set.Icc 0 xBar, fun _ ↦ 0, fun _ ↦ 0)
  | t + 1 =>
      let (l, X, xHist, dHatHist) := alg2RepCensoredState T xBar h b δ obs t
      let x := sSup X
      let xHist' := fun k ↦ if k = t then x else xHist k
      let dHatHist' := fun k ↦ if k = t then obs t x else dHatHist k
      let X' := {y ∈ X | simGradInterval h b xHist' dHatHist' l t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}
      if X' = ∅ ∨
          (l < t ∧ ∃ s ∈ Finset.Icc l t,
            detectThreshold T δ (t - l) (t - s + 1) <
              simKsDiffOn xHist' dHatHist' x l (t - 1) s t) ∨
          (l ≤ t ∧ simGradInterval h b xHist' dHatHist' l t (sSup X') <
            -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ)))
      then (t + 1, Set.Icc 0 xBar, xHist', dHatHist') else (l, X', xHist', dHatHist')

/-- Current epoch start index `l_t` of censored-feedback repaired Algorithm 2. -/
def alg2RepCensoredEpochStart (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) : ℕ :=
  (alg2RepCensoredState T xBar h b δ obs t).1

/-- Current active set `X_t` of censored-feedback repaired Algorithm 2. -/
def alg2RepCensoredActiveSet (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) : Set ℝ :=
  (alg2RepCensoredState T xBar h b δ obs t).2.1

/-- Order quantity `x_t = sSup X_t` produced by censored-feedback repaired Algorithm 2. -/
def alg2RepCensoredDecision (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) : ℝ :=
  sSup (alg2RepCensoredActiveSet T xBar h b δ obs t)

lemma alg2RepCensoredDecision_def (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) :
    alg2RepCensoredDecision T xBar h b δ obs t =
      sSup (alg2RepCensoredActiveSet T xBar h b δ obs t) := rfl

lemma alg2RepCensoredEpochStart_le (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) :
    alg2RepCensoredEpochStart T xBar h b δ obs t ≤ t := by
  classical
  induction t with
  | zero => simp [alg2RepCensoredEpochStart, alg2RepCensoredState]
  | succ m ih =>
    dsimp only [alg2RepCensoredEpochStart, alg2RepCensoredState] at ih ⊢; split_ifs <;> omega

/-- Contiguous epoch partition of `[0, T)` induced by censored-feedback repaired Algorithm 2. -/
noncomputable def alg2RepCensoredEpochPartition (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) :
    IntervalPartition T :=
  mkEpochPartition T (alg2RepCensoredEpochStart T xBar h b δ obs)
    (alg2RepCensoredEpochStart_le T xBar h b δ obs)

/-- Observation causality for `alg2RepCensoredState`: the state at step `t` depends on `obs`
only through `obs k (alg2RepCensoredDecision ... k)` for `k < t`. -/
theorem alg2RepCensoredState_congr_obs {T : ℕ} {xBar h b δ : ℝ} {obs₁ obs₂ : ℕ → ℝ → ℝ}
    {t : ℕ} (hobs : ∀ k < t,
      obs₁ k (alg2RepCensoredDecision T xBar h b δ obs₁ k) =
        obs₂ k (alg2RepCensoredDecision T xBar h b δ obs₁ k)) :
    alg2RepCensoredState T xBar h b δ obs₁ t = alg2RepCensoredState T xBar h b δ obs₂ t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    have hcur := hobs m (Nat.lt_succ_self m)
    dsimp only [alg2RepCensoredDecision, alg2RepCensoredActiveSet] at hcur
    dsimp only [alg2RepCensoredState]
    rw [← ih fun k hk ↦ hobs k (Nat.lt_succ_of_lt hk), ← hcur]

/-- Observation causality for `alg2RepCensoredDecision`: the decision at step `t` depends on
`obs` only through `obs k (alg2RepCensoredDecision ... k)` for `k < t`. -/
theorem alg2RepCensoredDecision_congr_obs {T : ℕ} {xBar h b δ : ℝ} {obs₁ obs₂ : ℕ → ℝ → ℝ}
    {t : ℕ} (hobs : ∀ k < t,
      obs₁ k (alg2RepCensoredDecision T xBar h b δ obs₁ k) =
        obs₂ k (alg2RepCensoredDecision T xBar h b δ obs₁ k)) :
    alg2RepCensoredDecision T xBar h b δ obs₁ t = alg2RepCensoredDecision T xBar h b δ obs₂ t := by
  rw [alg2RepCensoredDecision_def, alg2RepCensoredActiveSet, alg2RepCensoredDecision_def,
    alg2RepCensoredActiveSet, alg2RepCensoredState_congr_obs hobs]

/-- Lost-sale censored-feedback recursive state `(epochStart, activeSet, xHist, obsHist)` of
repaired Algorithm 2, querying `(dHat, ls) := obs t (sSup X)`. -/
def alg2RepLostSaleState (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ × Bool) :
    ℕ → ℕ × Set ℝ × (ℕ → ℝ) × (ℕ → ℝ × Bool)
  | 0 => (0, Set.Icc 0 xBar, fun _ ↦ 0, fun _ ↦ (0, false))
  | t + 1 =>
      let (l, X, xHist, obsHist) := alg2RepLostSaleState T xBar h b δ obs t
      let x := sSup X
      let xHist' := fun k ↦ if k = t then x else xHist k
      let obsHist' := fun k ↦ if k = t then obs t x else obsHist k
      let dHatHist' := fun k ↦ (obsHist' k).1
      let lsHist' := fun k ↦ (obsHist' k).2
      let X' := {y ∈ X | lostSaleGradInterval h b xHist' dHatHist' lsHist' l t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}
      if X' = ∅ ∨
          (l < t ∧ ∃ s ∈ Finset.Icc l t,
            detectThreshold T δ (t - l) (t - s + 1) <
              lostSaleKsDiffOn xHist' dHatHist' lsHist' x l (t - 1) s t) ∨
          (l ≤ t ∧ lostSaleGradInterval h b xHist' dHatHist' lsHist' l t (sSup X') <
            -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ)))
      then (t + 1, Set.Icc 0 xBar, xHist', obsHist') else (l, X', xHist', obsHist')

/-- Current epoch start index `l_t` of lost-sale repaired Algorithm 2. -/
def alg2RepLostSaleEpochStart (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ × Bool) (t : ℕ) : ℕ :=
  (alg2RepLostSaleState T xBar h b δ obs t).1

/-- Current active set `X_t` of lost-sale repaired Algorithm 2. -/
def alg2RepLostSaleActiveSet (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ × Bool)
    (t : ℕ) : Set ℝ :=
  (alg2RepLostSaleState T xBar h b δ obs t).2.1

/-- Order quantity `x_t = sSup X_t` produced by lost-sale repaired Algorithm 2. -/
def alg2RepLostSaleDecision (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ × Bool) (t : ℕ) : ℝ :=
  sSup (alg2RepLostSaleActiveSet T xBar h b δ obs t)

lemma alg2RepLostSaleDecision_def (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ × Bool) (t : ℕ) :
    alg2RepLostSaleDecision T xBar h b δ obs t =
      sSup (alg2RepLostSaleActiveSet T xBar h b δ obs t) := rfl

lemma alg2RepLostSaleEpochStart_le (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ × Bool) (t : ℕ) :
    alg2RepLostSaleEpochStart T xBar h b δ obs t ≤ t := by
  classical
  induction t with
  | zero => simp [alg2RepLostSaleEpochStart, alg2RepLostSaleState]
  | succ m ih =>
    dsimp only [alg2RepLostSaleEpochStart, alg2RepLostSaleState] at ih ⊢; split_ifs <;> omega

/-- Contiguous epoch partition of `[0, T)` induced by lost-sale repaired Algorithm 2. -/
noncomputable def alg2RepLostSaleEpochPartition (T : ℕ) (xBar h b δ : ℝ)
    (obs : ℕ → ℝ → ℝ × Bool) : IntervalPartition T :=
  mkEpochPartition T (alg2RepLostSaleEpochStart T xBar h b δ obs)
    (alg2RepLostSaleEpochStart_le T xBar h b δ obs)

private lemma alg2Rep_step_equiv {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {m l_s : ℕ}
    {X_s : Set ℝ} (hl : l_s = alg2RepEpochStart T xBar h b δ D m)
    (hX : X_s = alg2RepActiveSet T xBar h b δ D m)
    (gradSim : ℕ → ℕ → ℝ → ℝ) (ksSim : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (hgrad_mem : ∀ y ∈ X_s,
      gradSim l_s m y = empGradInterval (newsvendorSubgrad h b) D l_s m y)
    (hgrad_sup : ∀ X' : Set ℝ, X'.Nonempty → X' ⊆ X_s →
      gradSim l_s m (sSup X') = empGradInterval (newsvendorSubgrad h b) D l_s m (sSup X'))
    (hks_mem : 0 ≤ xBar → ∀ s ∈ Finset.Icc l_s m,
      ksSim (sSup X_s) l_s (m - 1) s m = empKsDiffOn D (sSup X_s) l_s (m - 1) s m) :
    let X'_s := {y ∈ X_s | gradSim l_s m y ≤
      2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l_s + 1 : ℕ) : ℝ))}
    let l := alg2RepEpochStart T xBar h b δ D m
    let X'_r := {y ∈ alg2RepActiveSet T xBar h b δ D m |
      empGradInterval (newsvendorSubgrad h b) D l m y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l + 1 : ℕ) : ℝ))}
    X'_s = X'_r ∧
      ((X'_s = ∅ ∨
        (l_s < m ∧ ∃ s ∈ Finset.Icc l_s m,
          detectThreshold T δ (m - l_s) (m - s + 1) <
            ksSim (sSup X_s) l_s (m - 1) s m) ∨
        (l_s ≤ m ∧ gradSim l_s m (sSup X'_s) <
          -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
            ((m - l_s + 1 : ℕ) : ℝ)))) ↔
       alg2RepRestartAt T xBar h b δ D m) := by
  subst hl; subst hX; dsimp only
  set l := alg2RepEpochStart T xBar h b δ D m
  set X := alg2RepActiveSet T xBar h b δ D m
  let X'_s := {y ∈ X | gradSim l m y ≤
    2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l + 1 : ℕ) : ℝ))}
  let X'_r := {y ∈ X | empGradInterval (newsvendorSubgrad h b) D l m y ≤
    2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l + 1 : ℕ) : ℝ))}
  have hX'_eq : X'_s = X'_r := by
    ext y; simp only [X'_s, X'_r, Set.mem_ofPred_eq]
    exact and_congr_right fun hy ↦ by rw [hgrad_mem y hy]
  refine ⟨hX'_eq, ?_⟩
  rw [alg2RepRestartAt_iff]
  change (X'_s = ∅ ∨ (l < m ∧ ∃ s ∈ Finset.Icc l m,
      detectThreshold T δ (m - l) (m - s + 1) < ksSim (sSup X) l (m - 1) s m) ∨
    (l ≤ m ∧ gradSim l m (sSup X'_s) <
      -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l + 1 : ℕ) : ℝ)))) ↔
    (X'_r = ∅ ∨ (l < m ∧ ∃ s ∈ Finset.Icc l m,
      detectThreshold T δ (m - l) (m - s + 1) < empKsDiffOn D (sSup X) l (m - 1) s m) ∨
    (l ≤ m ∧ empGradInterval (newsvendorSubgrad h b) D l m (sSup X'_r) <
      -2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l + 1 : ℕ) : ℝ))))
  rcases eq_or_ne X'_r ∅ with hXr_emp | hXr_ne
  · exact ⟨fun _ ↦ Or.inl hXr_emp, fun _ ↦ Or.inl (hX'_eq.trans hXr_emp)⟩
  · have hX'_ne : X'_r.Nonempty := Set.nonempty_iff_ne_empty.mpr hXr_ne
    have hxBar : 0 ≤ xBar := by
      obtain ⟨y₀, hy₀⟩ := hX'_ne
      have h0 := alg2ActiveSet_subset_Icc T xBar h b δ D l m
        (by rw [← alg2RepActiveSet_eq]; exact hy₀.1)
      exact h0.1.trans h0.2
    rw [hX'_eq, hgrad_sup X'_r hX'_ne fun _ hy ↦ hy.1]
    exact or_congr Iff.rfl (or_congr (and_congr Iff.rfl (exists_congr fun s ↦
      and_congr_right fun hs ↦ by rw [hks_mem hxBar s hs])) Iff.rfl)

attribute [local instance] Classical.propDecidable in
private lemma alg2RepActiveSet_succ {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} (m : ℕ) :
    let l := alg2RepEpochStart T xBar h b δ D m
    let X := alg2RepActiveSet T xBar h b δ D m
    let X' := {y ∈ X | empGradInterval (newsvendorSubgrad h b) D l m y ≤
      2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l + 1 : ℕ) : ℝ))}
    alg2RepActiveSet T xBar h b δ D (m + 1) =
      if alg2RepRestartAt T xBar h b δ D m then Set.Icc 0 xBar else X' := by
  dsimp only [alg2RepActiveSet, alg2RepRestartAt, alg2RepEpochStart, alg2RepState]
  split_ifs with h1 <;> simp_all

private lemma mem_Icc_union_bounds {l s m k : ℕ} (hs : s ∈ Finset.Icc l m)
    (hk : k ∈ Finset.Icc l (m - 1) ∪ Finset.Icc s m) : l ≤ k ∧ k ≤ m := by
  simp only [Finset.mem_union, Finset.mem_Icc] at hs hk; omega

section

attribute [local instance] Classical.propDecidable

private lemma alg2RepLostSaleState_inv {T : ℕ} {xBar h b δ : ℝ} (D : ℕ → ℝ) (t : ℕ) :
    let st := alg2RepLostSaleState T xBar h b δ (fun k x ↦ (min x (D k), decide (x < D k))) t
    st.1 = alg2RepEpochStart T xBar h b δ D t ∧ st.2.1 = alg2RepActiveSet T xBar h b δ D t ∧
    ∀ k < t, st.2.2.1 k = alg2RepDecision T xBar h b δ D k ∧
      (st.2.2.2 k).1 = min (alg2RepDecision T xBar h b δ D k) (D k) ∧
      (st.2.2.2 k).2 = decide (alg2RepDecision T xBar h b δ D k < D k) := by
  dsimp only; set obs : ℕ → ℝ → ℝ × Bool := fun k x ↦ (min x (D k), decide (x < D k))
  induction t with
  | zero => simp [alg2RepLostSaleState, alg2RepEpochStart, alg2RepActiveSet, alg2RepState]
  | succ m ih =>
    obtain ⟨hl_eq, hX_eq, hHist⟩ := ih
    let st := alg2RepLostSaleState T xBar h b δ obs m
    let x := sSup st.2.1
    let xHist' := fun k ↦ if k = m then x else st.2.2.1 k
    let obsHist' := fun k ↦ if k = m then obs m x else st.2.2.2 k
    have hx_rep : x = alg2RepDecision T xBar h b δ D m := congrArg sSup hX_eq
    have hxHist' : ∀ k ≤ m, xHist' k = alg2RepDecision T xBar h b δ D k := fun k hk ↦
      (eq_or_lt_of_le hk).elim (fun hkm ↦ by subst hkm; simp [xHist', hx_rep])
        fun hlt ↦ by simp [xHist', st, hlt.ne, (hHist k hlt).1]
    have hobsHist' : ∀ k ≤ m, (obsHist' k).1 = min (xHist' k) (D k) ∧
        (obsHist' k).2 = decide (xHist' k < D k) := fun k hk ↦
      (eq_or_lt_of_le hk).elim (fun hkm ↦ by subst hkm; simp [obsHist', xHist', obs])
        fun hlt ↦ by simp [obsHist', xHist', st, hlt.ne, hHist k hlt]
    have hHist_succ : ∀ k < m + 1, xHist' k = alg2RepDecision T xBar h b δ D k ∧
        (obsHist' k).1 = min (alg2RepDecision T xBar h b δ D k) (D k) ∧
        (obsHist' k).2 = decide (alg2RepDecision T xBar h b δ D k < D k) := fun k hk ↦ by
      have hk_le := Nat.lt_succ_iff.mp hk
      simpa [hxHist' k hk_le] using And.intro (hxHist' k hk_le) (hobsHist' k hk_le)
    have hgrad_all : ∀ y, (∀ k ∈ Finset.Icc st.1 m, y ≤ xHist' k) →
        lostSaleGradInterval h b xHist' (fun k ↦ (obsHist' k).1) (fun k ↦ (obsHist' k).2)
          st.1 m y = empGradInterval (newsvendorSubgrad h b) D st.1 m y := fun y hy ↦
      lostSaleGradInterval_eq_empGradInterval_of_le hy
        (fun k hk ↦ (hobsHist' k (Finset.mem_Icc.mp hk).2).1)
        (fun k hk ↦ (hobsHist' k (Finset.mem_Icc.mp hk).2).2)
    have hle_m : ∀ k ∈ Finset.Icc st.1 m, ∀ y ∈ st.2.1, y ≤ xHist' k := fun k hk y hy ↦ by
      rw [hxHist' k (Finset.mem_Icc.mp hk).2]
      exact le_alg2RepDecision_of_mem_epoch (hl_eq ▸ (Finset.mem_Icc.mp hk).1)
        (Finset.mem_Icc.mp hk).2 (hX_eq ▸ hy)
    obtain ⟨hX'_eq, hcond_iff⟩ := alg2Rep_step_equiv hl_eq hX_eq
      (lostSaleGradInterval h b xHist' (fun k ↦ (obsHist' k).1) (fun k ↦ (obsHist' k).2))
      (lostSaleKsDiffOn xHist' (fun k ↦ (obsHist' k).1) (fun k ↦ (obsHist' k).2))
      (fun y hy ↦ hgrad_all y fun k hk ↦ hle_m k hk y hy)
      (fun X' hX'_ne hX'_sub ↦ hgrad_all _ fun k hk ↦ csSup_le hX'_ne fun y hy ↦
        hle_m k hk y (hX'_sub hy))
      (fun hxBar s hs ↦ lostSaleKsDiffOn_eq_empKsDiffOn_of_le
        (fun k hk ↦ by
          have hk_le := mem_Icc_union_bounds hs hk
          rw [hxHist' k hk_le.2, ← show x = sSup st.2.1 from rfl, hx_rep]
          exact alg2RepDecision_antitone_on_epoch hxBar (hl_eq ▸ hk_le.1) hk_le.2)
        (fun k hk ↦ (hobsHist' k (mem_Icc_union_bounds hs hk).2).1)
        (fun k hk ↦ (hobsHist' k (mem_Icc_union_bounds hs hk).2).2))
    change (alg2RepLostSaleState T xBar h b δ obs (m + 1)).1 = _ ∧
      (alg2RepLostSaleState T xBar h b δ obs (m + 1)).2.1 = _ ∧ _
    rw [alg2RepEpochStart_succ, alg2RepActiveSet_succ]
    dsimp only [alg2RepLostSaleState]
    split_ifs with hl hr hr
    · exact ⟨rfl, rfl, hHist_succ⟩
    · exact absurd (hcond_iff.mp hl) hr
    · exact absurd (hcond_iff.mpr hr) hl
    · exact ⟨hl_eq, hX'_eq, hHist_succ⟩

/-- Deterministic pointwise equivalence between lost-sale repaired Algorithm 2
(`obs k x = (min x (D k), decide (x < D k))`) and `alg2Rep` for ALL demand paths `D`. -/
theorem alg2RepLostSale_eq_alg2Rep {T : ℕ} {xBar h b δ : ℝ} (D : ℕ → ℝ) (t : ℕ) :
    (alg2RepLostSaleState T xBar h b δ (fun k x ↦ (min x (D k), decide (x < D k))) t).1 =
      alg2RepEpochStart T xBar h b δ D t ∧
    (alg2RepLostSaleState T xBar h b δ (fun k x ↦ (min x (D k), decide (x < D k))) t).2.1 =
      alg2RepActiveSet T xBar h b δ D t :=
  ⟨(alg2RepLostSaleState_inv D t).1, (alg2RepLostSaleState_inv D t).2.1⟩

/-- Pointwise equality of `alg2RepLostSaleEpochStart` and `alg2RepEpochStart`. -/
theorem alg2RepLostSaleEpochStart_eq_alg2Rep {T : ℕ} {xBar h b δ : ℝ} (D : ℕ → ℝ) (t : ℕ) :
    alg2RepLostSaleEpochStart T xBar h b δ (fun k x ↦ (min x (D k), decide (x < D k))) t =
      alg2RepEpochStart T xBar h b δ D t :=
  (alg2RepLostSale_eq_alg2Rep D t).1

/-- Pointwise equality of `alg2RepLostSaleActiveSet` and `alg2RepActiveSet`. -/
theorem alg2RepLostSaleActiveSet_eq_alg2Rep {T : ℕ} {xBar h b δ : ℝ} (D : ℕ → ℝ) (t : ℕ) :
    alg2RepLostSaleActiveSet T xBar h b δ (fun k x ↦ (min x (D k), decide (x < D k))) t =
      alg2RepActiveSet T xBar h b δ D t :=
  (alg2RepLostSale_eq_alg2Rep D t).2

/-- Pointwise equality of `alg2RepLostSaleDecision` and `alg2RepDecision`. -/
theorem alg2RepLostSaleDecision_eq_alg2Rep {T : ℕ} {xBar h b δ : ℝ} (D : ℕ → ℝ) (t : ℕ) :
    alg2RepLostSaleDecision T xBar h b δ (fun k x ↦ (min x (D k), decide (x < D k))) t =
      alg2RepDecision T xBar h b δ D t := by
  rw [alg2RepLostSaleDecision_def, alg2RepDecision_def, alg2RepLostSaleActiveSet_eq_alg2Rep]

/-- Pointwise equality of epoch counts for `alg2RepLostSaleEpochPartition` and
`alg2RepEpochPartition`. -/
theorem alg2RepLostSaleEpochPartition_numParts_eq {T : ℕ} {xBar h b δ : ℝ} (D : ℕ → ℝ) :
    (alg2RepLostSaleEpochPartition T xBar h b δ (fun k x ↦ (min x (D k), decide (x < D k)))
      ).numParts = (alg2RepEpochPartition T xBar h b δ D).numParts :=
  mkEpochPartition_numParts_congr _ _ fun t _ ↦ alg2RepLostSaleEpochStart_eq_alg2Rep D t

/-- Switch-count epoch bound for `alg2RepLostSale`. -/
theorem alg2RepLostSale_numParts_le_switch {Ω : Type*} {T : ℕ} (hT : 1 ≤ T)
    {xBar h b δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} {ω : Ω} (hgood : ω ∈ goodEvent T δ G D) :
    (alg2RepLostSaleEpochPartition T xBar h b δ
        (fun k x ↦ (min x (D k ω), decide (x < D k ω)))).numParts ≤ switchCount G 0 (T - 1) + 1 :=
  (alg2RepLostSaleEpochPartition_numParts_eq _).trans_le
    (alg2Rep_numParts_le_switch hT hδ0 hδ1 hh hb hxBar hG hsupp hcont hgood)

/-- Total-variation epoch bound for `alg2RepLostSale`. -/
theorem alg2RepLostSale_numParts_le_tv {Ω : Type*} {T : ℕ} (hT : 1 ≤ T)
    {xBar h b δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} {ω : Ω} (hgood : ω ∈ goodEvent T δ G D) :
    ((alg2RepLostSaleEpochPartition T xBar h b δ
        (fun k x ↦ (min x (D k ω), decide (x < D k ω)))).numParts : ℝ) ≤
      2 * (tvVariation G 0 (T - 1)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  rw [alg2RepLostSaleEpochPartition_numParts_eq]
  exact alg2Rep_numParts_le_tv hT hδ0 hδ1 hh hb hxBar hG hsupp hcont hgood

end

private lemma alg2RepCensoredState_inv {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} (t : ℕ)
    (hne : ∀ k < t, D k ≠ alg2RepDecision T xBar h b δ D k) :
    let st := alg2RepCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t
    st.1 = alg2RepEpochStart T xBar h b δ D t ∧ st.2.1 = alg2RepActiveSet T xBar h b δ D t ∧
    ∀ k < t, st.2.2.1 k = alg2RepDecision T xBar h b δ D k ∧
      st.2.2.2 k = min (alg2RepDecision T xBar h b δ D k) (D k) := by
  classical
  dsimp only; induction t with
  | zero => simp [alg2RepCensoredState, alg2RepEpochStart, alg2RepActiveSet, alg2RepState]
  | succ m ih =>
    obtain ⟨hl_eq, hX_eq, hHist⟩ := ih fun k hk ↦ hne k (Nat.lt_succ_of_lt hk)
    let st := alg2RepCensoredState T xBar h b δ (fun k x ↦ min x (D k)) m
    let x := sSup st.2.1
    let xHist' := fun k ↦ if k = m then x else st.2.2.1 k
    let dHatHist' := fun k ↦ if k = m then min x (D m) else st.2.2.2 k
    have hx_rep : x = alg2RepDecision T xBar h b δ D m := congrArg sSup hX_eq
    have hxHist' : ∀ k ≤ m, xHist' k = alg2RepDecision T xBar h b δ D k := fun k hk ↦
      (eq_or_lt_of_le hk).elim (fun hkm ↦ by subst hkm; simp [xHist', hx_rep])
        fun hlt ↦ by simp [xHist', st, hlt.ne, (hHist k hlt).1]
    have hdHatHist' : ∀ k ≤ m, dHatHist' k = min (xHist' k) (D k) := fun k hk ↦
      (eq_or_lt_of_le hk).elim (fun hkm ↦ by subst hkm; simp [dHatHist', xHist'])
        fun hlt ↦ by simp [dHatHist', xHist', st, hlt.ne, (hHist k hlt).1, (hHist k hlt).2]
    have hHist_succ : ∀ k < m + 1, xHist' k = alg2RepDecision T xBar h b δ D k ∧
        dHatHist' k = min (alg2RepDecision T xBar h b δ D k) (D k) := fun k hk ↦ by
      have hk_le := Nat.lt_succ_iff.mp hk
      exact ⟨hxHist' k hk_le, (hdHatHist' k hk_le).trans (by rw [hxHist' k hk_le])⟩
    have hgrad_all : ∀ y, (∀ k ∈ Finset.Icc st.1 m, y ≤ xHist' k) →
        simGradInterval h b xHist' dHatHist' st.1 m y =
          empGradInterval (newsvendorSubgrad h b) D st.1 m y := fun y hy ↦
      simGradInterval_eq_empGradInterval_of_ne hy
        (fun k hk ↦ by
          rw [hxHist' k (Finset.mem_Icc.mp hk).2]
          exact hne k (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
        (fun k hk ↦ hdHatHist' k (Finset.mem_Icc.mp hk).2)
    have hle_m : ∀ k ∈ Finset.Icc st.1 m, ∀ y ∈ st.2.1, y ≤ xHist' k := fun k hk y hy ↦ by
      rw [hxHist' k (Finset.mem_Icc.mp hk).2]
      exact le_alg2RepDecision_of_mem_epoch (hl_eq ▸ (Finset.mem_Icc.mp hk).1)
        (Finset.mem_Icc.mp hk).2 (hX_eq ▸ hy)
    obtain ⟨hX'_eq, hcond_iff⟩ := alg2Rep_step_equiv hl_eq hX_eq
      (simGradInterval h b xHist' dHatHist') (simKsDiffOn xHist' dHatHist')
      (fun y hy ↦ hgrad_all y fun k hk ↦ hle_m k hk y hy)
      (fun X' hX'_ne hX'_sub ↦ hgrad_all _ fun k hk ↦ csSup_le hX'_ne fun y hy ↦
        hle_m k hk y (hX'_sub hy))
      (fun hxBar s hs ↦ simKsDiffOn_eq_empKsDiffOn_of_ne
        (by change 0 ≤ x; rw [hx_rep]; exact (alg2RepDecision_mem_Icc hxBar D m).1)
        fun k hk ↦ by
          have hk_le := mem_Icc_union_bounds hs hk
          refine ⟨?_, ?_, hdHatHist' k hk_le.2⟩
          · rw [← show x = sSup st.2.1 from rfl, hx_rep, hxHist' k hk_le.2]
            exact alg2RepDecision_antitone_on_epoch hxBar (hl_eq ▸ hk_le.1) hk_le.2
          · rw [hxHist' k hk_le.2]; exact hne k (Nat.lt_succ_of_le hk_le.2))
    rw [alg2RepEpochStart_succ, alg2RepActiveSet_succ]
    dsimp only [alg2RepCensoredState]
    split_ifs with hc hr hr
    · exact ⟨rfl, rfl, hHist_succ⟩
    · exact absurd (hcond_iff.mp hc) hr
    · exact absurd (hcond_iff.mpr hr) hc
    · exact ⟨hl_eq, hX'_eq, hHist_succ⟩

/-- Whenever `D k ≠ alg2RepDecision T xBar h b δ D k` for all `k < t`, censored-feedback repaired
Algorithm 2 (`obs k x = min x (D k)`) matches `alg2Rep`'s epoch start and active set at `t`. -/
theorem alg2RepCensored_eq_alg2Rep_of_ne {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (hne : ∀ k < t, D k ≠ alg2RepDecision T xBar h b δ D k) :
    (alg2RepCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t).1 =
      alg2RepEpochStart T xBar h b δ D t ∧
    (alg2RepCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t).2.1 =
      alg2RepActiveSet T xBar h b δ D t :=
  ⟨(alg2RepCensoredState_inv t hne).1, (alg2RepCensoredState_inv t hne).2.1⟩

/-- Equality of `alg2RepCensoredEpochStart` and `alg2RepEpochStart` when `D k ≠ x_k` for
`k < t`. -/
theorem alg2RepCensoredEpochStart_eq_alg2Rep_of_ne {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (hne : ∀ k < t, D k ≠ alg2RepDecision T xBar h b δ D k) :
    alg2RepCensoredEpochStart T xBar h b δ (fun k x ↦ min x (D k)) t =
      alg2RepEpochStart T xBar h b δ D t :=
  (alg2RepCensored_eq_alg2Rep_of_ne hne).1

/-- Equality of `alg2RepCensoredActiveSet` and `alg2RepActiveSet` when `D k ≠ x_k` for `k < t`. -/
theorem alg2RepCensoredActiveSet_eq_alg2Rep_of_ne {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (hne : ∀ k < t, D k ≠ alg2RepDecision T xBar h b δ D k) :
    alg2RepCensoredActiveSet T xBar h b δ (fun k x ↦ min x (D k)) t =
      alg2RepActiveSet T xBar h b δ D t :=
  (alg2RepCensored_eq_alg2Rep_of_ne hne).2

/-- Equality of `alg2RepCensoredDecision` and `alg2RepDecision` when `D k ≠ x_k` for `k < t`. -/
theorem alg2RepCensoredDecision_eq_alg2Rep_of_ne {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (hne : ∀ k < t, D k ≠ alg2RepDecision T xBar h b δ D k) :
    alg2RepCensoredDecision T xBar h b δ (fun k x ↦ min x (D k)) t =
      alg2RepDecision T xBar h b δ D t := by
  rw [alg2RepCensoredDecision_def, alg2RepDecision_def,
    alg2RepCensoredActiveSet_eq_alg2Rep_of_ne hne]

private lemma measure_eq_alg2RepDecision_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {G : ℕ → Measure ℝ} (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    (hmap : ∀ t < T, μ.map (D t) = G t) {k : ℕ} (hk : k < T) :
    μ {ω | D k ω = alg2RepDecision T xBar h b δ (fun j ↦ D j ω) k} = 0 := by
  have _ : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let A : Finset (Fin T) := {⟨k, hk⟩}
  let B : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ i.val < k
  have hind_AB := hindep.indepFun_finset A B
    (by rw [Finset.disjoint_singleton_left]; simp [B]) fun i ↦ hD i.val i.isLt
  let iA : A := ⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩
  let extend : (B → ℝ) → ℕ → ℝ := fun v j ↦
    if hj : j < k then v ⟨⟨j, hj.trans hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩ else 0
  let ψ : (B → ℝ) → ℝ := fun v ↦ alg2RepDecision T xBar h b δ (extend v) k
  have hψ_meas : Measurable ψ :=
    measurable_alg2RepDecision hxBar hhb (T := T) (D := fun j v ↦ extend v j) (fun j _ ↦ by
      by_cases hj : j < k
      · simp only [extend, hj, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [extend, hj, ↓reduceDIte]; exact measurable_const) hk
  let Y : Ω → ℝ := fun ω ↦ alg2RepDecision T xBar h b δ (fun j ↦ D j ω) k
  have hY_eq : ψ ∘ (fun ω (i : B) ↦ D i.val.val ω) = Y := by
    ext ω; exact alg2RepDecision_congr_lt fun j hj ↦ by simp [extend, hj]
  have hind : IndepFun (D k) Y μ := by
    rw [← show (fun f : A → ℝ ↦ f iA) ∘ (fun ω (i : A) ↦ D i.val.val ω) = D k from rfl,
      ← hY_eq]
    exact hind_AB.comp (measurable_pi_apply iA) hψ_meas
  have hY_meas : Measurable Y := measurable_alg2RepDecision hxBar hhb hD hk
  let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag := by
    rw [show diag = (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' {0} by ext p; simp [diag, sub_eq_zero]]
    exact (measurable_fst.sub measurable_snd) (measurableSet_singleton 0)
  have _ : IsProbabilityMeasure (μ.map (D k)) :=
    (Measure.isProbabilityMeasure_map_iff (hD k hk).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (G k) := by rw [← hmap k hk]; infer_instance
  have hsing : ∀ y : ℝ, (G k) {y} = 0 := fun y ↦
    (Measure.continuousAt_cdf_iff (G k) y).mp (hcont k hk).continuousAt
  calc μ {ω | D k ω = Y ω}
      = μ.map (fun ω ↦ (D k ω, Y ω)) diag :=
        (Measure.map_apply ((hD k hk).prodMk hY_meas) hdiag_meas).symm
    _ = ((μ.map (D k)).prod (μ.map Y)) diag := by
        rw [hind.map_prod_eq_prod_map_map (hD k hk).aemeasurable hY_meas.aemeasurable]
    _ = ∫⁻ y, (μ.map (D k)) ((fun x ↦ (x, y)) ⁻¹' diag) ∂(μ.map Y) :=
        Measure.prod_apply_symm hdiag_meas
    _ = ∫⁻ y, (G k) {y} ∂(μ.map Y) := lintegral_congr fun y ↦ by rw [hmap k hk]; rfl
    _ = 0 := by simp_rw [hsing]; simp

/-- Under independent demands with continuous marginal CDFs, the boundary-collision event
`∃ k < T, D k ω = alg2RepDecision ... k` has probability zero. -/
theorem measure_exists_eq_alg2RepDecision_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {G : ℕ → Measure ℝ} (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    (hmap : ∀ t < T, μ.map (D t) = G t) :
    μ {ω | ∃ k < T, D k ω = alg2RepDecision T xBar h b δ (fun j ↦ D j ω) k} = 0 := by
  rw [show {ω | ∃ k < T, D k ω = alg2RepDecision T xBar h b δ (fun j ↦ D j ω) k} =
      ⋃ k : Fin T, {ω | D k.val ω = alg2RepDecision T xBar h b δ (fun j ↦ D j ω) k.val} by
    ext ω; simp [Fin.exists_iff], measure_iUnion_null_iff]
  exact fun k ↦ measure_eq_alg2RepDecision_eq_zero hxBar hhb hcont hD hindep hmap k.isLt

private lemma alg2RepCensoredEpochPartition_numParts_eq_of_ne {T : ℕ} {xBar h b δ : ℝ}
    {D : ℕ → ℝ} (hne : ∀ k < T, D k ≠ alg2RepDecision T xBar h b δ D k) :
    (alg2RepCensoredEpochPartition T xBar h b δ (fun k x ↦ min x (D k))).numParts =
      (alg2RepEpochPartition T xBar h b δ D).numParts :=
  mkEpochPartition_numParts_congr _ _ fun _ ht ↦
    alg2RepCensoredEpochStart_eq_alg2Rep_of_ne fun k hk ↦ hne k (hk.trans ht)

/-- Almost-sure pathwise equivalence between `alg2RepCensored` and `alg2Rep` under independent
demands with continuous CDFs. -/
theorem alg2RepCensored_ae_eq_alg2Rep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {G : ℕ → Measure ℝ} (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    (hmap : ∀ t < T, μ.map (D t) = G t) :
    ∀ᵐ ω ∂μ,
      (∀ t < T, alg2RepCensoredDecision T xBar h b δ (fun k x ↦ min x (D k ω)) t =
        alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) ∧
      (alg2RepCensoredEpochPartition T xBar h b δ (fun k x ↦ min x (D k ω))).numParts =
        (alg2RepEpochPartition T xBar h b δ (fun k ↦ D k ω)).numParts := by
  have hae : ∀ᵐ ω ∂μ, ∀ k < T, D k ω ≠ alg2RepDecision T xBar h b δ (fun j ↦ D j ω) k := by
    rw [ae_iff]; simpa [not_forall, not_not] using measure_exists_eq_alg2RepDecision_eq_zero
      (T := T) (xBar := xBar) (h := h) (b := b) (δ := δ) hxBar hhb hcont hD hindep hmap
  exact hae.mono fun ω hω ↦
    ⟨fun t ht ↦ alg2RepCensoredDecision_eq_alg2Rep_of_ne fun k hk ↦ hω k (hk.trans ht),
     alg2RepCensoredEpochPartition_numParts_eq_of_ne hω⟩

/-- Switch-count epoch bound for `alg2RepCensored` on `goodEvent` intersected with the a.s.
non-collision event `∀ k < T, D k ω ≠ alg2RepDecision ... k`. -/
theorem alg2RepCensored_numParts_le_switch {Ω : Type*} {T : ℕ} (hT : 1 ≤ T)
    {xBar h b δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} {ω : Ω}
    (hω : ω ∈ goodEvent T δ G D ∩
      {ω | ∀ k < T, D k ω ≠ alg2RepDecision T xBar h b δ (fun j ↦ D j ω) k}) :
    (alg2RepCensoredEpochPartition T xBar h b δ (fun k x ↦ min x (D k ω))).numParts ≤
      switchCount G 0 (T - 1) + 1 :=
  (alg2RepCensoredEpochPartition_numParts_eq_of_ne hω.2).trans_le
    (alg2Rep_numParts_le_switch hT hδ0 hδ1 hh hb hxBar hG hsupp hcont hω.1)

/-- Total-variation epoch bound for `alg2RepCensored` on `goodEvent` intersected with the a.s.
non-collision event `∀ k < T, D k ω ≠ alg2RepDecision ... k`. -/
theorem alg2RepCensored_numParts_le_tv {Ω : Type*} {T : ℕ} (hT : 1 ≤ T)
    {xBar h b δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} {ω : Ω}
    (hω : ω ∈ goodEvent T δ G D ∩
      {ω | ∀ k < T, D k ω ≠ alg2RepDecision T xBar h b δ (fun j ↦ D j ω) k}) :
    ((alg2RepCensoredEpochPartition T xBar h b δ (fun k x ↦ min x (D k ω))).numParts : ℝ) ≤
      2 * (tvVariation G 0 (T - 1)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  rw [alg2RepCensoredEpochPartition_numParts_eq_of_ne hω.2]
  exact alg2Rep_numParts_le_tv hT hδ0 hδ1 hh hb hxBar hG hsupp hcont hω.1

private lemma empCdfInterval_zero (s₁ t₁ : ℕ) (hst : s₁ ≤ t₁) {y : ℝ} (hy : 0 ≤ y) :
    empCdfInterval (fun _ ↦ 0) s₁ t₁ y = 1 := by
  simp only [empCdfInterval_def, hy, ↓reduceIte, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    mul_one, show t₁ + 1 - s₁ = t₁ - s₁ + 1 by omega]
  exact inv_mul_cancel₀ (by positivity)

private lemma alg2Rep_zero_demand_activeSet {T : ℕ} {δ : ℝ} (t : ℕ) :
    alg2RepActiveSet T 1 1 1 δ (fun _ ↦ 0) t = Set.Icc 0 1 := by
  classical
  induction t with
  | zero => simp [alg2RepActiveSet, alg2RepState]
  | succ m ih =>
    have hm_le := alg2RepEpochStart_le T 1 1 1 δ (fun _ ↦ 0) m
    dsimp only [alg2RepActiveSet, alg2RepEpochStart, alg2RepState] at ih hm_le ⊢
    rw [ih]
    set l := (alg2RepState T 1 1 1 δ (fun _ ↦ 0) m).1
    set thr := 2 * ((1 : ℝ) + 1) *
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l + 1 : ℕ) : ℝ))
    have hg : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        empGradInterval (newsvendorSubgrad 1 1) (fun _ ↦ 0) l m y = 1 := fun y hy ↦ by
      rw [empGradInterval_newsvendorSubgrad 1 1 _ hm_le y, empCdfInterval_zero l m hm_le hy.1]
      ring
    by_cases hthr : 1 ≤ thr
    · rw [show {y ∈ Set.Icc (0 : ℝ) 1 |
          empGradInterval (newsvendorSubgrad 1 1) (fun _ ↦ 0) l m y ≤ thr} = Set.Icc 0 1 from
        Set.ext fun y ↦ ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, by linarith [hg y hy]⟩⟩]
      split_ifs <;> rfl
    · rw [show {y ∈ Set.Icc (0 : ℝ) 1 |
          empGradInterval (newsvendorSubgrad 1 1) (fun _ ↦ 0) l m y ≤ thr} = ∅ from
        Set.ext fun y ↦ ⟨fun hy ↦ by linarith [hg y hy.1, hy.2], False.elim⟩]
      simp

attribute [local instance] Classical.propDecidable in
/-- Discrete non-continuous counterexample (`T = 200`, `δ = 1/3`, `D ≡ 0`, `h = b = xBar = 1`)
showing why `Continuous (cdf (G t))` is required in the epoch-count bounds even for `alg2Rep` and
`alg2RepLostSale`: `switchCount = 0` (`switchCount + 1 = 1`), yet both partitions produce strictly
more than `1` epoch. -/
theorem not_alg2Rep_discrete_zero :
    let T := 200
    let δ : ℝ := 1 / 3
    let G : ℕ → Measure ℝ := fun _ ↦ Measure.dirac 0
    let d : ℕ → ℝ := fun _ ↦ 0
    (∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
      (∀ s t, s ≤ t → t < T → ksSupInterval d G s t ≤
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ))) ∧
      switchCount G 0 (T - 1) = 0 ∧ 1 = switchCount G 0 (T - 1) + 1 ∧
      switchCount G 0 (T - 1) + 1 < (alg2RepEpochPartition T 1 1 1 δ d).numParts ∧
      switchCount G 0 (T - 1) + 1 <
        (alg2RepLostSaleEpochPartition T 1 1 1 δ
          (fun k x ↦ (min x (d k), decide (x < d k)))).numParts := by
  dsimp only
  have hL_lt : Real.log (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) < 12.4 := by
    have hexp := Real.exp_one_gt_d9
    have hpow' : (2.7182818283 : ℝ) ^ (62 : ℕ) < (Real.exp 1) ^ (62 : ℕ) :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow'
    have hpow0 : (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) ^ (5 : ℕ) <
        (2.7182818283 : ℝ) ^ (62 : ℕ) := by norm_num
    have hlog := (Real.log_lt_log (by positivity) (lt_trans hpow0 hpow')).trans_eq
      (Real.log_exp 62)
    rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith
  have hS0 : switchCount (fun _ : ℕ ↦ Measure.dirac (0 : ℝ)) 0 (200 - 1) = 0 := by
    simp [switchCount_def]
  have hsupp : (Measure.dirac (0 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp
  have hnum : switchCount (fun _ : ℕ ↦ Measure.dirac (0 : ℝ)) 0 (200 - 1) + 1 <
      (alg2RepEpochPartition 200 1 1 1 (1 / 3) (fun _ ↦ 0)).numParts := by
    rw [hS0, zero_add]; by_contra hle; push Not at hle
    set P := alg2RepEpochPartition 200 1 1 1 (1 / 3) (fun _ ↦ 0)
    have hP_pos : 1 ≤ P.numParts := P.numParts_pos (by omega)
    have hP_eq : P.numParts = 1 := by omega
    have hstart : ∀ t < 200, alg2RepEpochStart 200 1 1 1 (1 / 3) (fun _ ↦ 0) t = 0 := by
      intro t ht
      have h0 : P.partStart ⟨0, hP_pos⟩ = 0 := by
        rw [IntervalPartition.partStart_def]; exact P.bounds_zero
      have h1 : P.partEnd ⟨0, hP_pos⟩ = 200 := by
        rw [IntervalPartition.partEnd_def, show (⟨0, hP_pos⟩ : Fin P.numParts).succ =
          Fin.last P.numParts from Fin.ext (by simp [hP_eq]), P.bounds_last]
      exact h0 ▸ alg2RepEpochStart_eq_partStart ⟨0, hP_pos⟩ (by rw [h0]; omega) (by rw [h1]; omega)
    have hsq : Real.sqrt (Real.log (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) /
        ((198 - 0 + 1 : ℕ) : ℝ)) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num), show ((198 - 0 + 1 : ℕ) : ℝ) = 199 by norm_num]
      linarith
    have hres198 : alg2RepRestartAt 200 1 1 1 (1 / 3) (fun _ ↦ 0) 198 := by
      rw [alg2RepRestartAt_iff]; dsimp only; left; ext y
      rw [alg2Rep_zero_demand_activeSet, hstart 198 (by omega)]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      rw [empGradInterval_newsvendorSubgrad 1 1 _ (Nat.zero_le 198) y,
        empCdfInterval_zero 0 198 (Nat.zero_le 198) hy.1]
      linarith [hsq]
    have hstep199 : alg2RepEpochStart 200 1 1 1 (1 / 3) (fun _ ↦ 0) 199 = 199 := by
      rw [alg2RepEpochStart_succ, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hres198)]
    have h199 := hstart 199 (by omega)
    omega
  refine ⟨fun _ _ ↦ ⟨inferInstance, hsupp⟩, fun s t _ _ ↦ ?_, hS0, by omega, hnum, ?_⟩
  · have hks : ksSupInterval (fun _ ↦ (0 : ℝ)) (fun _ ↦ Measure.dirac 0) s t = 0 := by
      refine le_antisymm (ksSupInterval_le_iff.mpr fun y ↦ ?_) (ksSupInterval_nonneg _ _ _ _)
      have hcdf0 : cdf (Measure.dirac (0 : ℝ)) y = if (0 : ℝ) ≤ y then 1 else 0 := by
        rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
        by_cases hy : (0 : ℝ) ≤ y <;> simp [hy]
      rw [empCdfInterval_def, avgCdfInterval_def]; simp_rw [hcdf0]; rw [sub_self, abs_zero]
    rw [hks]; positivity
  · rw [alg2RepLostSaleEpochPartition_numParts_eq]; exact hnum

end SequentialAndEquiv

end Papers.arxiv_2509_18709

end
