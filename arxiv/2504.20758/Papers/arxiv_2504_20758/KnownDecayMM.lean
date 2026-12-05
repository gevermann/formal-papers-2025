module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn, Martin Short,
   David J. B. Lloyd, "Influence network reconstruction from discrete time-series of count data
   modelled by multidimensional Hawkes processes", arXiv:2504.20758,
   https://arxiv.org/abs/2504.20758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2504_20758.HawkesModelAndSurrogate

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Known-Decay and Gamma-Prior MM Updates for Discrete-Time Hawkes Processes

This module formalizes the cumulative intensity sum identity, scalar convex `a * x - b * log x`
minimization, exact and second-order truncated known-decay MM updates, Gamma-prior MAP baseline
updates, and an explicit `m = 2, K = 3` non-vacuity witness for Section 3 of
Santitissadeekorn, Short, and Lloyd (arXiv:2504.20758) under standard Lean axioms.

## Main declarations

- **Intensity sum identity**: `sum_hawkesIntensity_eq`, `sum_hawkesIntensity_eq_geom`.
- **Scalar convex optimization**: `linear_sub_mul_log_min`, `linear_sub_mul_log_eq_iff`.
- **Exact known-decay MM updates**: `mmKnownDecayExactMu`, `mmKnownDecayExactAlpha`,
  `mmKnownDecayExactUpdate_isMinOn`, `mmKnownDecayExactUpdate_unique`,
  `mm_descent_knownDecay`, `mm_strict_descent_knownDecay`.
- **Second-order truncated known-decay MM updates (`eq:MMupdate1`)**:
  `truncExcitationWeight_eq_paper`, `mmKnownDecayTruncSurrogate`,
  `mmKnownDecayTruncUpdate_isMinOn`, `mmKnownDecayTruncUpdate_unique`.
- **Gamma-prior regularized MM updates (`eq:reg_knowndecay`)**:
  `mmGammaPriorSurrogate`, `mmGammaPriorUpdate_isMinOn`, `mmGammaPriorUpdate_unique`,
  `mmGammaPriorJointUpdate_isMinOn`, `mm_descent_gammaPrior`.
- **Non-vacuity witness**: `witness_intensity_eq`, `witness_jensen_le`,
  `witness_mm_strict_descent`, `witness_mm_descent`, `witness_trunc_and_gammaPrior_isMinOn`.
-/

namespace Papers.arxiv_2504_20758

@[expose] public section

/-! ### 1. Intensity sum identity -/

/-- Exact double-sum rearrangement for the cumulative conditional intensity over `1, ..., K`
with uniform decay rate `γ`. -/
theorem sum_hawkesIntensity_eq {m : ℕ} (K : ℕ) (μ : ℝ) (α : Fin m → ℝ) (γ : ℝ)
    (ΔN : ℕ → Fin m → ℕ) :
    ∑ k ∈ Finset.Icc 1 K, hawkesIntensityClosed μ α γ ΔN k =
      (K : ℝ) * μ + ∑ j : Fin m, α j *
        ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), γ ^ r := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [icc_one_succ, Finset.sum_insert (by simp), ih, hawkesIntensityClosed_def]
    have hsplit :
        ∑ ℓ ∈ Finset.Icc 1 (K + 1), hawkesExcitationInput α ΔN ℓ * γ ^ (K + 1 - ℓ) =
          ∑ l ∈ Finset.range (K + 1), hawkesExcitationInput α ΔN (l + 1) * γ ^ (K - l) := by
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
      · intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        simp only [Finset.mem_range]
        omega
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h
        simp only [Finset.mem_Icc] at hℓ₁ hℓ₂
        omega
      · intro l hl
        simp only [Finset.mem_range] at hl
        exact ⟨l + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        have h1 : ℓ - 1 + 1 = ℓ := by omega
        have h2 : K - (ℓ - 1) = K + 1 - ℓ := by omega
        rw [h1, h2]
    rw [hsplit]
    simp_rw [hawkesExcitationInput_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep :
        ∑ j : Fin m, α j *
            ∑ l ∈ Finset.range (K + 1), (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K + 1 - l), γ ^ r =
          (∑ j : Fin m, α j *
            ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), γ ^ r) +
          ∑ j : Fin m, ∑ l ∈ Finset.range (K + 1), α j * (ΔN l j : ℝ) * γ ^ (K - l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Finset.sum_range_one, pow_zero, mul_one]
      have hpre :
          ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K + 1 - l), γ ^ r =
            (∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), γ ^ r) +
              ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * γ ^ (K - l) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_lt : l < K := Finset.mem_range.1 hl
        have hexp : K + 1 - l = K - l + 1 := by omega
        rw [hexp, Finset.sum_range_succ, mul_add]
      rw [hpre, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add, mul_add,
        Finset.mul_sum]
      have htail :
          ∑ l ∈ Finset.range K, α j * (ΔN l j : ℝ) * γ ^ (K - l) =
            α j * ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * γ ^ (K - l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [htail]
      ring
    rw [hstep, Nat.cast_add, Nat.cast_one]
    ring

/-- Geometric-sum form of the cumulative conditional intensity when `ΔN 0 j = 0` and `γ ≠ 1`. -/
theorem sum_hawkesIntensity_eq_geom {m : ℕ} (K : ℕ) (μ : ℝ) (α : Fin m → ℝ) {γ : ℝ}
    (hγ : γ ≠ 1) {ΔN : ℕ → Fin m → ℕ} (h0 : ∀ j, ΔN 0 j = 0) :
    ∑ k ∈ Finset.Icc 1 K, hawkesIntensityClosed μ α γ ΔN k =
      (K : ℝ) * μ + ∑ j : Fin m, α j *
        ∑ l ∈ Finset.Icc 1 (K - 1), (ΔN l j : ℝ) * ((1 - γ ^ (K - l)) / (1 - γ)) := by
  rw [sum_hawkesIntensity_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hge1 :
      ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), γ ^ r =
        ∑ l ∈ Finset.Icc 1 (K - 1), (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), γ ^ r := by
    cases K with
    | zero => simp
    | succ K =>
      rw [Finset.sum_range_succ']
      simp only [h0 j, Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_range] at hl; simp only [Finset.mem_Icc]; omega
      · intro l₁ _ l₂ _ h; omega
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        exact ⟨l - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro l _; rfl
  rw [hge1]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [geom_sum_eq hγ]
  congr 1
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.2 hγ.symm
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  field_simp [h1γ, hγ1]
  ring

/-! ### 2. Scalar convex optimization and exact known-decay MM updates -/

private lemma linear_sub_mul_log_id {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    Real.log (a * x / b) = Real.log x - Real.log (b / a) ∧
      b * (a * x / b - 1) = a * x - a * (b / a) := by
  refine ⟨?_, by field_simp [ha.ne', hb.ne']⟩
  rw [Real.log_div (mul_pos ha hx).ne' hb.ne', Real.log_div hb.ne' ha.ne',
    Real.log_mul ha.ne' hx.ne']
  ring

/-- Scalar convex optimization inequality: for `a, b > 0`, `x ↦ a * x - b * Real.log x` attains
its global minimum on `(0, ∞)` at `x = b / a`. -/
theorem linear_sub_mul_log_min {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    a * (b / a) - b * Real.log (b / a) ≤ a * x - b * Real.log x := by
  obtain ⟨hlog, hid⟩ := linear_sub_mul_log_id ha hb hx
  have hmul := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hx) hb)) hb.le
  rw [hlog] at hmul
  linarith

/-- Uniqueness of the scalar global minimizer: for `a, b, x > 0`, equality holds in
`linear_sub_mul_log_min` if and only if `x = b / a`. -/
theorem linear_sub_mul_log_eq_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    a * x - b * Real.log x = a * (b / a) - b * Real.log (b / a) ↔ x = b / a := by
  constructor
  · intro heq
    by_contra hne
    have hu : 0 < a * x / b := by positivity
    have hune : a * x / b ≠ 1 := fun h1 ↦ hne (by field_simp [ha.ne', hb.ne'] at h1 ⊢; linarith)
    have hlogne : Real.log (a * x / b) ≠ 0 := fun h0 ↦ hune <| by
      have := congrArg Real.exp h0; rwa [Real.exp_log hu, Real.exp_zero] at this
    have hstrict := Real.add_one_lt_exp hlogne
    rw [Real.exp_log hu] at hstrict
    obtain ⟨hlog, hid⟩ := linear_sub_mul_log_id ha hb hx
    have hmul : b * (Real.log x - Real.log (b / a)) < b * (a * x / b - 1) := by
      rw [← hlog]; exact mul_lt_mul_of_pos_left (by linarith) hb
    linarith
  · rintro rfl; rfl

/-- Positive orthant parameter domain `{ (μ, α) | 0 < μ ∧ ∀ j, 0 < α j }`. -/
def posParams (m : ℕ) : Set (ℝ × (Fin m → ℝ)) :=
  {p | 0 < p.1 ∧ ∀ j, 0 < p.2 j}

/-- Defining equation for `posParams`. -/
theorem posParams_def (m : ℕ) :
    posParams m = {p : ℝ × (Fin m → ℝ) | 0 < p.1 ∧ ∀ j, 0 < p.2 j} :=
  rfl

/-- Membership characterization for `posParams`. -/
theorem mem_posParams_iff {m : ℕ} (p : ℝ × (Fin m → ℝ)) :
    p ∈ posParams m ↔ 0 < p.1 ∧ ∀ j, 0 < p.2 j :=
  Iff.rfl

/-- Numerator of the baseline MM update `μNext`. -/
noncomputable def mmKnownDecayMuNum {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (μCur / hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) * (ΔN_self k : ℝ)

/-- Defining equation for `mmKnownDecayMuNum`. -/
theorem mmKnownDecayMuNum_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) :
    mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ =
      ∑ k ∈ Finset.Icc 1 K,
        (μCur / hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) * (ΔN_self k : ℝ) :=
  rfl

/-- Closed-form rewrite of `mmKnownDecayMuNum` using `hawkesIntensityClosed`. -/
theorem mmKnownDecayMuNum_eq_closed {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) :
    mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ =
      ∑ k ∈ Finset.Icc 1 K,
        (μCur / hawkesIntensityClosed μCur αCur γ ΔN k) * (ΔN_self k : ℝ) :=
  Finset.sum_congr rfl fun k _ ↦ by
    rw [hawkesIntensityClosed_eq_pairwise μCur αCur (fun _ ↦ rfl) ΔN k]

/-- Numerator of the excitation MM update `(α j)Next`. -/
noncomputable def mmKnownDecayAlphaNum {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) (j : Fin m) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.range k,
    (hawkesPhi αCur (fun _ ↦ γ) ΔN k l j /
      hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) * (ΔN_self k : ℝ)

/-- Defining equation for `mmKnownDecayAlphaNum`. -/
theorem mmKnownDecayAlphaNum_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) (j : Fin m) :
    mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j =
      ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.range k,
        (hawkesPhi αCur (fun _ ↦ γ) ΔN k l j /
          hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) * (ΔN_self k : ℝ) :=
  rfl

/-- Closed-form rewrite of `mmKnownDecayAlphaNum` using `hawkesIntensityClosed`. -/
theorem mmKnownDecayAlphaNum_eq_closed {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) (j : Fin m) :
    mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j =
      ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.range k,
        (hawkesPhi αCur (fun _ ↦ γ) ΔN k l j /
          hawkesIntensityClosed μCur αCur γ ΔN k) * (ΔN_self k : ℝ) :=
  Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [hawkesIntensityClosed_eq_pairwise μCur αCur (fun _ ↦ rfl) ΔN k]

/-- Positivity of `mmKnownDecayMuNum` when at least one observed self-count `ΔN_self k` in
`1 ≤ k ≤ K` is nonzero. -/
theorem mmKnownDecayMuNum_pos_of_exists {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 ≤ αCur j) (hγ : 0 ≤ γ)
    (hSelf : ∃ k ∈ Finset.Icc 1 K, 0 < ΔN_self k) :
    0 < mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ := by
  obtain ⟨k₀, hk₀, hpos⟩ := hSelf
  have hterm_nn : ∀ k ∈ Finset.Icc 1 K,
      0 ≤ (μCur / hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) * (ΔN_self k : ℝ) :=
    fun k _ ↦ mul_nonneg (div_nonneg hμCur.le
      (hawkesIntensityPairwise_pos hμCur hαCur (fun _ ↦ hγ) ΔN k).le) (Nat.cast_nonneg _)
  have hterm_pos :
      0 < (μCur / hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k₀) * (ΔN_self k₀ : ℝ) :=
    mul_pos (div_pos hμCur (hawkesIntensityPairwise_pos hμCur hαCur (fun _ ↦ hγ) ΔN k₀))
      (Nat.cast_pos.2 hpos)
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn hk₀)

/-- Positivity of `mmKnownDecayAlphaNum` for node `j` when some `k ∈ [1, K]` and `l < k` have
`0 < ΔN_self k` and `0 < ΔN l j`. -/
theorem mmKnownDecayAlphaNum_pos_of_exists {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ} {j : Fin m}
    (hμCur : 0 < μCur) (hαCur : ∀ i, 0 < αCur i) (hγ : 0 < γ)
    (hCross : ∃ k ∈ Finset.Icc 1 K, ∃ l ∈ Finset.range k, 0 < ΔN_self k ∧ 0 < ΔN l j) :
    0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j := by
  obtain ⟨k₀, hk₀, l₀, hl₀, hSk, hNl⟩ := hCross
  have hinner_nn : ∀ k ∈ Finset.Icc 1 K, ∀ l ∈ Finset.range k,
      0 ≤ (hawkesPhi αCur (fun _ ↦ γ) ΔN k l j /
        hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) * (ΔN_self k : ℝ) := fun k _ l _ ↦
    mul_nonneg (div_nonneg
      (hawkesPhi_nonneg (fun i ↦ (hαCur i).le) (fun _ ↦ hγ.le) ΔN k l j)
      (hawkesIntensityPairwise_pos hμCur (fun i ↦ (hαCur i).le) (fun _ ↦ hγ.le) ΔN k).le)
      (Nat.cast_nonneg _)
  have hterm_pos :
      0 < (hawkesPhi αCur (fun _ ↦ γ) ΔN k₀ l₀ j /
        hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k₀) * (ΔN_self k₀ : ℝ) :=
    mul_pos (div_pos (hawkesPhi_pos hαCur (fun _ ↦ hγ) hNl.ne' k₀)
      (hawkesIntensityPairwise_pos hμCur (fun i ↦ (hαCur i).le) (fun _ ↦ hγ.le) ΔN k₀))
      (Nat.cast_pos.2 hSk)
  exact lt_of_lt_of_le
    (lt_of_lt_of_le hterm_pos (Finset.single_le_sum (hinner_nn k₀ hk₀) hl₀))
    (Finset.single_le_sum (fun k hk ↦ Finset.sum_nonneg (hinner_nn k hk)) hk₀)

private lemma exists_pos_count_of_alphaNum_pos {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ} {j : Fin m}
    (hNum : 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    ∃ l ∈ Finset.range K, 0 < ΔN l j := by
  by_contra hnone; push Not at hnone
  have hzero : mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have hk_le : k ≤ K := (Finset.mem_Icc.1 hk).2
    have hl_lt : l < k := Finset.mem_range.1 hl
    have hNl0 : ΔN l j = 0 := Nat.eq_zero_of_le_zero (hnone l (Finset.mem_range.2 (by omega)))
    simp [hawkesPhi_def, hNl0]
  linarith

/-- Exact excitation weight denominator for node `j` under uniform decay `γ`. -/
def mmKnownDecayExactDenom {m : ℕ} (K : ℕ) (γ : ℝ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) : ℝ :=
  ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), γ ^ r

/-- Defining equation for `mmKnownDecayExactDenom`. -/
theorem mmKnownDecayExactDenom_def {m : ℕ} (K : ℕ) (γ : ℝ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) :
    mmKnownDecayExactDenom K γ ΔN j =
      ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), γ ^ r :=
  rfl

/-- Positivity of `mmKnownDecayExactDenom` whenever `0 < mmKnownDecayAlphaNum` and `0 ≤ γ`. -/
theorem mmKnownDecayExactDenom_pos_of_num_pos {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ} {j : Fin m}
    (hγ : 0 ≤ γ) (hNum : 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    0 < mmKnownDecayExactDenom K γ ΔN j := by
  obtain ⟨l₀, hl₀, hNl₀⟩ := exists_pos_count_of_alphaNum_pos hNum
  have hterm_nn : ∀ l ∈ Finset.range K,
      0 ≤ (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), γ ^ r := fun l _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun r _ ↦ pow_nonneg hγ r)
  have hl₀_lt : l₀ < K := Finset.mem_range.1 hl₀
  have hgeom_ge : 1 ≤ ∑ r ∈ Finset.range (K - l₀), γ ^ r := by
    rw [← pow_zero γ]
    exact Finset.single_le_sum (fun r _ ↦ pow_nonneg hγ r) (Finset.mem_range.2 (by omega))
  exact lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.2 hNl₀) (lt_of_lt_of_le zero_lt_one hgeom_ge))
    (Finset.single_le_sum hterm_nn hl₀)

/-- Exact known-decay MM baseline update `μNext`. -/
noncomputable def mmKnownDecayExactMu {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) : ℝ :=
  mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ / (dt * (K : ℝ))

/-- Defining equation for `mmKnownDecayExactMu`. -/
theorem mmKnownDecayExactMu_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) :
    mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ =
      mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ / (dt * (K : ℝ)) :=
  rfl

/-- Exact known-decay MM excitation weight update `αNext`. -/
noncomputable def mmKnownDecayExactAlpha {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) (j : Fin m) : ℝ :=
  mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j / (dt * mmKnownDecayExactDenom K γ ΔN j)

/-- Defining equation for `mmKnownDecayExactAlpha`. -/
theorem mmKnownDecayExactAlpha_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) (j : Fin m) :
    mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ j =
      mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j / (dt * mmKnownDecayExactDenom K γ ΔN j) :=
  rfl

/-- Constant (in `(μ, α)`) part of `mmExactSurrogate`. -/
noncomputable def mmExactSurrogateConst {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (ΔN_self k : ℝ) * jensenStepConst ΔN k μCur (fun _ ↦ γ) αCur (fun _ ↦ γ)

/-- Defining equation for `mmExactSurrogateConst`. -/
theorem mmExactSurrogateConst_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) :
    mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ =
      ∑ k ∈ Finset.Icc 1 K,
        (ΔN_self k : ℝ) * jensenStepConst ΔN k μCur (fun _ ↦ γ) αCur (fun _ ↦ γ) :=
  rfl

private lemma sum_self_mul_jensenStepSurrogate_eq {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) {μ μCur : ℝ} {α αCur : Fin m → ℝ} {γ : ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ) :
    ∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) *
        jensenStepSurrogate ΔN k μ μCur α (fun _ ↦ γ) αCur (fun _ ↦ γ) =
      mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ -
        mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ * Real.log μ -
        ∑ j : Fin m, mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j * Real.log (α j) := by
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      (ΔN_self k : ℝ) *
        jensenStepSurrogate ΔN k μ μCur α (fun _ ↦ γ) αCur (fun _ ↦ γ) =
      (ΔN_self k : ℝ) * jensenStepConst ΔN k μCur (fun _ ↦ γ) αCur (fun _ ↦ γ) -
        (μCur / hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) *
          (ΔN_self k : ℝ) * Real.log μ -
        ∑ j : Fin m, (∑ l ∈ Finset.range k,
          (hawkesPhi αCur (fun _ ↦ γ) ΔN k l j /
            hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) *
          (ΔN_self k : ℝ)) * Real.log (α j) := by
    intro k _
    rw [jensenStepSurrogate_decomp hμ hμCur hα (fun _ ↦ hγ) hαCur (fun _ ↦ hγ) ΔN k,
      mul_sub, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Finset.sum_congr rfl hstep]
  simp_rw [Finset.sum_sub_distrib]
  rw [mmExactSurrogateConst_def, mmKnownDecayMuNum_def, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mmKnownDecayAlphaNum_def, Finset.sum_mul]

private lemma decoupled_linear_sub_mul_log_isMin {m : ℕ} (C a₀ b₀ : ℝ) (a b : Fin m → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    {x : ℝ} {y : Fin m → ℝ} (hx : 0 < x) (hy : ∀ j, 0 < y j) :
    C + (a₀ * (b₀ / a₀) - b₀ * Real.log (b₀ / a₀)) +
        ∑ j : Fin m, (a j * (b j / a j) - b j * Real.log (b j / a j)) ≤
      C + (a₀ * x - b₀ * Real.log x) +
        ∑ j : Fin m, (a j * y j - b j * Real.log (y j)) :=
  add_le_add (add_le_add le_rfl (linear_sub_mul_log_min ha₀ hb₀ hx))
    (Finset.sum_le_sum fun j _ ↦ linear_sub_mul_log_min (ha j) (hb j) (hy j))

private lemma decoupled_linear_sub_mul_log_unique {m : ℕ} (C a₀ b₀ : ℝ) (a b : Fin m → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    {x : ℝ} {y : Fin m → ℝ} (hx : 0 < x) (hy : ∀ j, 0 < y j)
    (hle :
      C + (a₀ * x - b₀ * Real.log x) +
          ∑ j : Fin m, (a j * y j - b j * Real.log (y j)) ≤
        C + (a₀ * (b₀ / a₀) - b₀ * Real.log (b₀ / a₀)) +
          ∑ j : Fin m, (a j * (b j / a j) - b j * Real.log (b j / a j))) :
    (x, y) = (b₀ / a₀, fun j ↦ b j / a j) := by
  have hx_ge := linear_sub_mul_log_min ha₀ hb₀ hx
  have hy_ge : ∀ j : Fin m,
      a j * (b j / a j) - b j * Real.log (b j / a j) ≤ a j * y j - b j * Real.log (y j) :=
    fun j ↦ linear_sub_mul_log_min (ha j) (hb j) (hy j)
  have hsum_ge :
      ∑ j : Fin m, (a j * (b j / a j) - b j * Real.log (b j / a j)) ≤
        ∑ j : Fin m, (a j * y j - b j * Real.log (y j)) :=
    Finset.sum_le_sum fun j _ ↦ hy_ge j
  have hx_eq :
      a₀ * x - b₀ * Real.log x = a₀ * (b₀ / a₀) - b₀ * Real.log (b₀ / a₀) := by linarith
  have hsum_eq :
      ∑ j : Fin m, (a j * y j - b j * Real.log (y j)) =
        ∑ j : Fin m, (a j * (b j / a j) - b j * Real.log (b j / a j)) := by linarith
  have hx_val : x = b₀ / a₀ := (linear_sub_mul_log_eq_iff ha₀ hb₀ hx).1 hx_eq
  have hj_eq : ∀ j ∈ Finset.univ,
      a j * y j - b j * Real.log (y j) =
        a j * (b j / a j) - b j * Real.log (b j / a j) := by
    have hdiff0 :
        ∑ j : Fin m, ((a j * y j - b j * Real.log (y j)) -
          (a j * (b j / a j) - b j * Real.log (b j / a j))) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hnn : ∀ j ∈ Finset.univ,
        0 ≤ (a j * y j - b j * Real.log (y j)) -
          (a j * (b j / a j) - b j * Real.log (b j / a j)) :=
      fun j _ ↦ sub_nonneg.2 (hy_ge j)
    intro j hj
    exact sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdiff0 j hj)
  have hy_val : y = fun j ↦ b j / a j := by
    ext j; exact (linear_sub_mul_log_eq_iff (ha j) (hb j) (hy j)).1 (hj_eq j (Finset.mem_univ j))
  exact Prod.ext hx_val hy_val

/-- Exact separation of `mmExactSurrogate` (for uniform decay `γ`) into a `(μ, α)`-independent
constant plus decoupled scalar terms `a * x - b * Real.log x`. -/
theorem mmExactSurrogate_decomp {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (dt : ℝ) {μ μCur : ℝ} {α αCur : Fin m → ℝ} {γ : ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ) :
    mmExactSurrogate K ΔN_self ΔN dt μ μCur α (fun _ ↦ γ) αCur (fun _ ↦ γ) =
      mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ +
        (dt * (K : ℝ) * μ - mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ * Real.log μ) +
        ∑ j : Fin m, (dt * mmKnownDecayExactDenom K γ ΔN j * α j -
          mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j * Real.log (α j)) := by
  rw [mmExactSurrogate_def, sum_self_mul_jensenStepSurrogate_eq K ΔN_self ΔN hμ hμCur hα hαCur hγ]
  have hsum2 :
      dt * ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α (fun _ ↦ γ) ΔN k =
        dt * (K : ℝ) * μ + ∑ j : Fin m, dt * mmKnownDecayExactDenom K γ ΔN j * α j := by
    have hrew :
        ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α (fun _ ↦ γ) ΔN k =
          ∑ k ∈ Finset.Icc 1 K, hawkesIntensityClosed μ α γ ΔN k :=
      Finset.sum_congr rfl fun k _ ↦ (hawkesIntensityClosed_eq_pairwise μ α (fun _ ↦ rfl) ΔN k).symm
    rw [hrew, sum_hawkesIntensity_eq, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mmKnownDecayExactDenom_def]; ring
  rw [hsum2, Finset.sum_sub_distrib]
  ring

/-- Global optimality of the exact known-decay MM update over the positive parameter orthant. -/
theorem mmKnownDecayExactUpdate_isMinOn {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {dt μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ}
    (hK : 0 < K) (hdt : 0 < dt) (hμCur : 0 < μCur)
    (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hMuNum : 0 < mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (hAlphaNum : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    IsMinOn
      (fun p : ℝ × (Fin m → ℝ) ↦
        mmExactSurrogate K ΔN_self ΔN dt p.1 μCur p.2 (fun _ ↦ γ) αCur (fun _ ↦ γ))
      (posParams m)
      (mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ,
        mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ) := by
  rw [isMinOn_iff]
  intro p hp
  rcases hp with ⟨hμ, hα⟩
  have haμ : 0 < dt * (K : ℝ) := mul_pos hdt (Nat.cast_pos.2 hK)
  have hDenomPos : ∀ j, 0 < mmKnownDecayExactDenom K γ ΔN j :=
    fun j ↦ mmKnownDecayExactDenom_pos_of_num_pos hγ.le (hAlphaNum j)
  have hμNext : 0 < mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ := div_pos hMuNum haμ
  have hαNext : ∀ j, 0 < mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ j :=
    fun j ↦ div_pos (hAlphaNum j) (mul_pos hdt (hDenomPos j))
  change mmExactSurrogate K ΔN_self ΔN dt
      (mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ) μCur
      (mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ) (fun _ ↦ γ) αCur (fun _ ↦ γ) ≤
    mmExactSurrogate K ΔN_self ΔN dt p.1 μCur p.2 (fun _ ↦ γ) αCur (fun _ ↦ γ)
  rw [mmExactSurrogate_decomp K ΔN_self ΔN dt hμNext hμCur hαNext hαCur hγ,
    mmExactSurrogate_decomp K ΔN_self ΔN dt hμ hμCur hα hαCur hγ]
  exact decoupled_linear_sub_mul_log_isMin (mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ)
    (dt * (K : ℝ)) (mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (fun j ↦ dt * mmKnownDecayExactDenom K γ ΔN j)
    (mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ)
    haμ hMuNum (fun j ↦ mul_pos hdt (hDenomPos j)) hAlphaNum hμ hα

/-- Uniqueness of the global minimizer of `mmExactSurrogate` over `posParams m`. -/
theorem mmKnownDecayExactUpdate_unique {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {dt μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ}
    (hK : 0 < K) (hdt : 0 < dt) (hμCur : 0 < μCur)
    (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hMuNum : 0 < mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (hAlphaNum : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j)
    {p : ℝ × (Fin m → ℝ)} (hp : p ∈ posParams m)
    (hle :
      mmExactSurrogate K ΔN_self ΔN dt p.1 μCur p.2 (fun _ ↦ γ) αCur (fun _ ↦ γ) ≤
      mmExactSurrogate K ΔN_self ΔN dt
        (mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ) μCur
        (mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ) (fun _ ↦ γ) αCur (fun _ ↦ γ)) :
    p = (mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ,
      mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ) := by
  rcases hp with ⟨hμ, hα⟩
  have haμ : 0 < dt * (K : ℝ) := mul_pos hdt (Nat.cast_pos.2 hK)
  have hDenomPos : ∀ j, 0 < mmKnownDecayExactDenom K γ ΔN j :=
    fun j ↦ mmKnownDecayExactDenom_pos_of_num_pos hγ.le (hAlphaNum j)
  have hμNext : 0 < mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ := div_pos hMuNum haμ
  have hαNext : ∀ j, 0 < mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ j :=
    fun j ↦ div_pos (hAlphaNum j) (mul_pos hdt (hDenomPos j))
  rw [mmExactSurrogate_decomp K ΔN_self ΔN dt hμ hμCur hα hαCur hγ,
    mmExactSurrogate_decomp K ΔN_self ΔN dt hμNext hμCur hαNext hαCur hγ] at hle
  exact decoupled_linear_sub_mul_log_unique (mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ)
    (dt * (K : ℝ)) (mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (fun j ↦ dt * mmKnownDecayExactDenom K γ ΔN j)
    (mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ)
    haμ hMuNum (fun j ↦ mul_pos hdt (hDenomPos j)) hAlphaNum hμ hα hle

private lemma mmKnownDecay_surrogate_chain {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {dt μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ}
    (hK : 0 < K) (hdt : 0 < dt) (hμCur : 0 < μCur)
    (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hMuNum : 0 < mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (hAlphaNum : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    let μNext := mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ
    let αNext := mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ
    nodeNegLogLik K ΔN_self ΔN dt μNext αNext (fun _ ↦ γ) ≤
      mmExactSurrogate K ΔN_self ΔN dt μNext μCur αNext (fun _ ↦ γ) αCur (fun _ ↦ γ) ∧
    mmExactSurrogate K ΔN_self ΔN dt μNext μCur αNext (fun _ ↦ γ) αCur (fun _ ↦ γ) ≤
      mmExactSurrogate K ΔN_self ΔN dt μCur μCur αCur (fun _ ↦ γ) αCur (fun _ ↦ γ) ∧
    mmExactSurrogate K ΔN_self ΔN dt μCur μCur αCur (fun _ ↦ γ) αCur (fun _ ↦ γ) =
      nodeNegLogLik K ΔN_self ΔN dt μCur αCur (fun _ ↦ γ) := by
  have hμNext : 0 < mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ :=
    div_pos hMuNum (mul_pos hdt (Nat.cast_pos.2 hK))
  have hDenomPos : ∀ j, 0 < mmKnownDecayExactDenom K γ ΔN j :=
    fun j ↦ mmKnownDecayExactDenom_pos_of_num_pos hγ.le (hAlphaNum j)
  have hαNext : ∀ j, 0 < mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ j :=
    fun j ↦ div_pos (hAlphaNum j) (mul_pos hdt (hDenomPos j))
  exact ⟨mmExactSurrogate_majorizes K ΔN_self ΔN dt hμNext hμCur hαNext
      (fun _ ↦ hγ) hαCur (fun _ ↦ hγ),
    mmKnownDecayExactUpdate_isMinOn hK hdt hμCur hαCur hγ hMuNum hAlphaNum
      (show (μCur, αCur) ∈ posParams m from ⟨hμCur, hαCur⟩),
    mmExactSurrogate_self K ΔN_self ΔN dt hμCur (fun j ↦ (hαCur j).le) (fun _ ↦ hγ.le)⟩

/-- Monotone MM descent theorem for the exact known-decay update: the node negative
log-likelihood never increases after one MM step. -/
theorem mm_descent_knownDecay {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {dt μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ}
    (hK : 0 < K) (hdt : 0 < dt) (hμCur : 0 < μCur)
    (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hMuNum : 0 < mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (hAlphaNum : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    nodeNegLogLik K ΔN_self ΔN dt
        (mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ)
        (mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ) (fun _ ↦ γ) ≤
      nodeNegLogLik K ΔN_self ΔN dt μCur αCur (fun _ ↦ γ) := by
  obtain ⟨h1, h2, h3⟩ := mmKnownDecay_surrogate_chain hK hdt hμCur hαCur hγ hMuNum hAlphaNum
  exact le_trans h1 (le_trans h2 h3.le)

/-- Strict MM descent whenever the exact known-decay update changes `(μCur, αCur)`. -/
theorem mm_strict_descent_knownDecay {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {dt μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ}
    (hK : 0 < K) (hdt : 0 < dt) (hμCur : 0 < μCur)
    (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hMuNum : 0 < mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (hAlphaNum : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j)
    (hne : (μCur, αCur) ≠
      (mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ,
        mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ)) :
    nodeNegLogLik K ΔN_self ΔN dt
        (mmKnownDecayExactMu K ΔN_self ΔN dt μCur αCur γ)
        (mmKnownDecayExactAlpha K ΔN_self ΔN dt μCur αCur γ) (fun _ ↦ γ) <
      nodeNegLogLik K ΔN_self ΔN dt μCur αCur (fun _ ↦ γ) := by
  obtain ⟨h1, h2, h3⟩ := mmKnownDecay_surrogate_chain hK hdt hμCur hαCur hγ hMuNum hAlphaNum
  have h2lt := lt_of_le_of_ne h2 fun heq ↦
    hne (mmKnownDecayExactUpdate_unique hK hdt hμCur hαCur hγ hMuNum hAlphaNum
      ⟨hμCur, hαCur⟩ heq.symm.le)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_eq h2lt h3)

/-! ### 3. Second-order truncated surrogate (`eq:MMupdate1`) -/

/-- Second-order truncated excitation weight (truncating `γ ^ r` to `r < 2`). -/
def truncExcitationWeight {m : ℕ} (K : ℕ) (γ : ℝ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) : ℝ :=
  ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (min (K - l) 2), γ ^ r

/-- Defining equation for `truncExcitationWeight`. -/
theorem truncExcitationWeight_def {m : ℕ} (K : ℕ) (γ : ℝ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) :
    truncExcitationWeight K γ ΔN j =
      ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (min (K - l) 2), γ ^ r :=
  rfl

/-- Paper's closed-form denominator `(1 + γ) * ∑ l ∈ Icc 1 (K - 2), ΔN l j + ΔN (K - 1) j`. -/
def mmKnownDecayTruncDenom {m : ℕ} (K : ℕ) (γ : ℝ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) : ℝ :=
  (1 + γ) * (∑ l ∈ Finset.Icc 1 (K - 2), (ΔN l j : ℝ)) + (ΔN (K - 1) j : ℝ)

/-- Defining equation for `mmKnownDecayTruncDenom`. -/
theorem mmKnownDecayTruncDenom_def {m : ℕ} (K : ℕ) (γ : ℝ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) :
    mmKnownDecayTruncDenom K γ ΔN j =
      (1 + γ) * (∑ l ∈ Finset.Icc 1 (K - 2), (ΔN l j : ℝ)) + (ΔN (K - 1) j : ℝ) :=
  rfl

/-- Equality between `truncExcitationWeight` and `mmKnownDecayTruncDenom` whenever `2 ≤ K` and
`ΔN 0 j = 0`. -/
theorem truncExcitationWeight_eq_paper {m : ℕ} {K : ℕ} (hK : 2 ≤ K) (γ : ℝ)
    {ΔN : ℕ → Fin m → ℕ} (h0 : ∀ j, ΔN 0 j = 0) (j : Fin m) :
    truncExcitationWeight K γ ΔN j = mmKnownDecayTruncDenom K γ ΔN j := by
  rw [truncExcitationWeight_def, mmKnownDecayTruncDenom_def]
  have hsplit : Finset.range K = insert 0 (insert (K - 1) (Finset.Icc 1 (K - 2))) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not_mem : 0 ∉ insert (K - 1) (Finset.Icc 1 (K - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hK1_not_mem : K - 1 ∉ Finset.Icc 1 (K - 2) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert h0_not_mem, Finset.sum_insert hK1_not_mem]
  have h0term : (ΔN 0 j : ℝ) * ∑ r ∈ Finset.range (min (K - 0) 2), γ ^ r = 0 := by simp [h0 j]
  have hK1_min : min (K - (K - 1)) 2 = 1 := by omega
  have hK1term : (ΔN (K - 1) j : ℝ) * ∑ r ∈ Finset.range (min (K - (K - 1)) 2), γ ^ r =
      (ΔN (K - 1) j : ℝ) := by
    rw [hK1_min, Finset.sum_range_one, pow_zero, mul_one]
  have hmid :
      ∑ l ∈ Finset.Icc 1 (K - 2), (ΔN l j : ℝ) * ∑ r ∈ Finset.range (min (K - l) 2), γ ^ r =
        (1 + γ) * ∑ l ∈ Finset.Icc 1 (K - 2), (ΔN l j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ K - 2 := (Finset.mem_Icc.1 hl).2
    have hmin2 : min (K - l) 2 = 2 := by omega
    rw [hmin2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]; ring
  rw [h0term, zero_add, hK1term, hmid]
  ring

/-- Positivity of `mmKnownDecayTruncDenom` whenever `2 ≤ K`, `ΔN 0 j = 0`, `0 ≤ γ`, and
`0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j`. -/
theorem mmKnownDecayTruncDenom_pos_of_num_pos {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ} {j : Fin m}
    (hK : 2 ≤ K) (h0 : ∀ i, ΔN 0 i = 0) (hγ : 0 ≤ γ)
    (hNum : 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    0 < mmKnownDecayTruncDenom K γ ΔN j := by
  rw [← truncExcitationWeight_eq_paper hK γ h0 j, truncExcitationWeight_def]
  obtain ⟨l₀, hl₀, hNl₀⟩ := exists_pos_count_of_alphaNum_pos hNum
  have hterm_nn : ∀ l ∈ Finset.range K,
      0 ≤ (ΔN l j : ℝ) * ∑ r ∈ Finset.range (min (K - l) 2), γ ^ r := fun l _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun r _ ↦ pow_nonneg hγ r)
  have hl₀_lt : l₀ < K := Finset.mem_range.1 hl₀
  have hgeom_ge : 1 ≤ ∑ r ∈ Finset.range (min (K - l₀) 2), γ ^ r := by
    rw [← pow_zero γ]
    exact Finset.single_le_sum (fun r _ ↦ pow_nonneg hγ r) (Finset.mem_range.2 (by omega))
  exact lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.2 hNl₀) (lt_of_lt_of_le zero_lt_one hgeom_ge))
    (Finset.single_le_sum hterm_nn hl₀)

/-- Second-order truncated cumulative intensity sum (`γ ^ r` truncated to `r < 2`). -/
def mmKnownDecayTruncIntensitySum {m : ℕ} (K : ℕ) (μ : ℝ) (α : Fin m → ℝ)
    (γ : ℝ) (ΔN : ℕ → Fin m → ℕ) : ℝ :=
  (K : ℝ) * μ + ∑ j : Fin m, α j * truncExcitationWeight K γ ΔN j

/-- Defining equation for `mmKnownDecayTruncIntensitySum`. -/
theorem mmKnownDecayTruncIntensitySum_def {m : ℕ} (K : ℕ) (μ : ℝ) (α : Fin m → ℝ)
    (γ : ℝ) (ΔN : ℕ → Fin m → ℕ) :
    mmKnownDecayTruncIntensitySum K μ α γ ΔN =
      (K : ℝ) * μ + ∑ j : Fin m, α j * truncExcitationWeight K γ ΔN j :=
  rfl

/-- Second-order truncated MM surrogate (for `dt = 1` and uniform decay `γ`). -/
noncomputable def mmKnownDecayTruncSurrogate {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μ μCur : ℝ) (α : Fin m → ℝ) (γ : ℝ) (αCur : Fin m → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α (fun _ ↦ γ) αCur (fun _ ↦ γ) +
    mmKnownDecayTruncIntensitySum K μ α γ ΔN

/-- Defining equation for `mmKnownDecayTruncSurrogate`. -/
theorem mmKnownDecayTruncSurrogate_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μ μCur : ℝ) (α : Fin m → ℝ) (γ : ℝ) (αCur : Fin m → ℝ) :
    mmKnownDecayTruncSurrogate K ΔN_self ΔN μ μCur α γ αCur =
      ∑ k ∈ Finset.Icc 1 K,
        (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α (fun _ ↦ γ) αCur (fun _ ↦ γ) +
        mmKnownDecayTruncIntensitySum K μ α γ ΔN :=
  rfl

/-- Closed-form baseline update `(1 / K) * ∑ k ∈ Icc 1 K, (μCur / λCur k) * ΔN_self k`. -/
noncomputable def mmKnownDecayTruncMu {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
    (μCur / hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) * (ΔN_self k : ℝ)

/-- Defining equation for `mmKnownDecayTruncMu`. -/
theorem mmKnownDecayTruncMu_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) :
    mmKnownDecayTruncMu K ΔN_self ΔN μCur αCur γ =
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        (μCur / hawkesIntensityPairwise μCur αCur (fun _ ↦ γ) ΔN k) * (ΔN_self k : ℝ) :=
  rfl

/-- Closed-form excitation update with truncated denominator `(1 + γ) * N^j + ΔN (K - 1) j`. -/
noncomputable def mmKnownDecayTruncAlpha {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) (j : Fin m) : ℝ :=
  mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j / mmKnownDecayTruncDenom K γ ΔN j

/-- Defining equation for `mmKnownDecayTruncAlpha`. -/
theorem mmKnownDecayTruncAlpha_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) (j : Fin m) :
    mmKnownDecayTruncAlpha K ΔN_self ΔN μCur αCur γ j =
      mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j / mmKnownDecayTruncDenom K γ ΔN j :=
  rfl

private lemma mmKnownDecayTruncMu_eq_exact_one {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur : Fin m → ℝ) (γ : ℝ) :
    mmKnownDecayTruncMu K ΔN_self ΔN μCur αCur γ =
      mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ / (K : ℝ) := by
  rw [mmKnownDecayTruncMu_def, mmKnownDecayMuNum_def]; ring

/-- Separation of `mmKnownDecayTruncSurrogate` into a constant plus scalar `a * x - b * log x`
terms matching the exact `eq:MMupdate1` update formulas. -/
theorem mmKnownDecayTruncSurrogate_decomp {m : ℕ} {K : ℕ} (hK : 2 ≤ K)
    (ΔN_self : ℕ → ℕ) {ΔN : ℕ → Fin m → ℕ} (h0 : ∀ j, ΔN 0 j = 0)
    {μ μCur : ℝ} {α αCur : Fin m → ℝ} {γ : ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ) :
    mmKnownDecayTruncSurrogate K ΔN_self ΔN μ μCur α γ αCur =
      mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ +
        ((K : ℝ) * μ - mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ * Real.log μ) +
        ∑ j : Fin m, (mmKnownDecayTruncDenom K γ ΔN j * α j -
          mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j * Real.log (α j)) := by
  rw [mmKnownDecayTruncSurrogate_def, mmKnownDecayTruncIntensitySum_def,
    sum_self_mul_jensenStepSurrogate_eq K ΔN_self ΔN hμ hμCur hα hαCur hγ]
  have hsum2 :
      (K : ℝ) * μ + ∑ j : Fin m, α j * truncExcitationWeight K γ ΔN j =
        (K : ℝ) * μ + ∑ j : Fin m, mmKnownDecayTruncDenom K γ ΔN j * α j := by
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [truncExcitationWeight_eq_paper hK γ h0 j, mul_comm]
  rw [hsum2, Finset.sum_sub_distrib]
  ring

/-- Global optimality of the paper's second-order truncated MM update (`eq:MMupdate1`) on
`posParams m`. -/
theorem mmKnownDecayTruncUpdate_isMinOn {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ}
    (hK : 2 ≤ K) (h0 : ∀ j, ΔN 0 j = 0)
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hMuNum : 0 < mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (hAlphaNum : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    IsMinOn
      (fun p : ℝ × (Fin m → ℝ) ↦
        mmKnownDecayTruncSurrogate K ΔN_self ΔN p.1 μCur p.2 γ αCur)
      (posParams m)
      (mmKnownDecayTruncMu K ΔN_self ΔN μCur αCur γ,
        mmKnownDecayTruncAlpha K ΔN_self ΔN μCur αCur γ) := by
  rw [isMinOn_iff]
  intro p hp
  rcases hp with ⟨hμ, hα⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hμNext_eq := mmKnownDecayTruncMu_eq_exact_one K ΔN_self ΔN μCur αCur γ
  have hμNext : 0 < mmKnownDecayTruncMu K ΔN_self ΔN μCur αCur γ := by
    rw [hμNext_eq]; exact div_pos hMuNum hKpos
  have hDenomPos : ∀ j, 0 < mmKnownDecayTruncDenom K γ ΔN j :=
    fun j ↦ mmKnownDecayTruncDenom_pos_of_num_pos hK h0 hγ.le (hAlphaNum j)
  have hαNext : ∀ j, 0 < mmKnownDecayTruncAlpha K ΔN_self ΔN μCur αCur γ j :=
    fun j ↦ div_pos (hAlphaNum j) (hDenomPos j)
  change mmKnownDecayTruncSurrogate K ΔN_self ΔN
      (mmKnownDecayTruncMu K ΔN_self ΔN μCur αCur γ) μCur
      (mmKnownDecayTruncAlpha K ΔN_self ΔN μCur αCur γ) γ αCur ≤
    mmKnownDecayTruncSurrogate K ΔN_self ΔN p.1 μCur p.2 γ αCur
  rw [mmKnownDecayTruncSurrogate_decomp hK ΔN_self h0 hμNext hμCur hαNext hαCur hγ,
    mmKnownDecayTruncSurrogate_decomp hK ΔN_self h0 hμ hμCur hα hαCur hγ, hμNext_eq]
  exact decoupled_linear_sub_mul_log_isMin (mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ)
    (K : ℝ) (mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (mmKnownDecayTruncDenom K γ ΔN) (mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ)
    hKpos hMuNum hDenomPos hAlphaNum hμ hα

/-- Uniqueness of the global minimizer of `mmKnownDecayTruncSurrogate` over `posParams m`. -/
theorem mmKnownDecayTruncUpdate_unique {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ : ℝ}
    (hK : 2 ≤ K) (h0 : ∀ j, ΔN 0 j = 0)
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hMuNum : 0 < mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (hAlphaNum : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j)
    {p : ℝ × (Fin m → ℝ)} (hp : p ∈ posParams m)
    (hle :
      mmKnownDecayTruncSurrogate K ΔN_self ΔN p.1 μCur p.2 γ αCur ≤
      mmKnownDecayTruncSurrogate K ΔN_self ΔN
        (mmKnownDecayTruncMu K ΔN_self ΔN μCur αCur γ) μCur
        (mmKnownDecayTruncAlpha K ΔN_self ΔN μCur αCur γ) γ αCur) :
    p = (mmKnownDecayTruncMu K ΔN_self ΔN μCur αCur γ,
      mmKnownDecayTruncAlpha K ΔN_self ΔN μCur αCur γ) := by
  rcases hp with ⟨hμ, hα⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hμNext_eq := mmKnownDecayTruncMu_eq_exact_one K ΔN_self ΔN μCur αCur γ
  have hμNext : 0 < mmKnownDecayTruncMu K ΔN_self ΔN μCur αCur γ := by
    rw [hμNext_eq]; exact div_pos hMuNum hKpos
  have hDenomPos : ∀ j, 0 < mmKnownDecayTruncDenom K γ ΔN j :=
    fun j ↦ mmKnownDecayTruncDenom_pos_of_num_pos hK h0 hγ.le (hAlphaNum j)
  have hαNext : ∀ j, 0 < mmKnownDecayTruncAlpha K ΔN_self ΔN μCur αCur γ j :=
    fun j ↦ div_pos (hAlphaNum j) (hDenomPos j)
  rw [mmKnownDecayTruncSurrogate_decomp hK ΔN_self h0 hμ hμCur hα hαCur hγ,
    mmKnownDecayTruncSurrogate_decomp hK ΔN_self h0 hμNext hμCur hαNext hαCur hγ, hμNext_eq] at hle
  have huniq := decoupled_linear_sub_mul_log_unique
    (mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ)
    (K : ℝ) (mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ)
    (mmKnownDecayTruncDenom K γ ΔN) (mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ)
    hKpos hMuNum hDenomPos hAlphaNum hμ hα hle
  rwa [← hμNext_eq] at huniq

/-! ### 4. Gamma-prior regularized baseline MM update (`eq:reg_knowndecay`) -/

/-- Gamma-prior regularized exact MM surrogate (`dt = 1`), adding `-(a - 1) * log μ + b * μ`. -/
noncomputable def mmGammaPriorSurrogate {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μ μCur : ℝ) (α : Fin m → ℝ) (γ : ℝ) (αCur : Fin m → ℝ) (a b : ℝ) : ℝ :=
  mmExactSurrogate K ΔN_self ΔN 1 μ μCur α (fun _ ↦ γ) αCur (fun _ ↦ γ) -
    (a - 1) * Real.log μ + b * μ

/-- Defining equation for `mmGammaPriorSurrogate`. -/
theorem mmGammaPriorSurrogate_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μ μCur : ℝ) (α : Fin m → ℝ) (γ : ℝ) (αCur : Fin m → ℝ) (a b : ℝ) :
    mmGammaPriorSurrogate K ΔN_self ΔN μ μCur α γ αCur a b =
      mmExactSurrogate K ΔN_self ΔN 1 μ μCur α (fun _ ↦ γ) αCur (fun _ ↦ γ) -
        (a - 1) * Real.log μ + b * μ :=
  rfl

/-- Numerator `∑ k ∈ Icc 1 K, (μCur / lamCur k) * ΔN_self k + a - 1` of the Gamma-prior
baseline update. -/
noncomputable def mmGammaPriorMuNum {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ a : ℝ) : ℝ :=
  mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ + a - 1

/-- Defining equation for `mmGammaPriorMuNum`. -/
theorem mmGammaPriorMuNum_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ a : ℝ) :
    mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a =
      mmKnownDecayMuNum K ΔN_self ΔN μCur αCur γ + a - 1 :=
  rfl

/-- Gamma-prior regularized baseline update `(∑ (μCur / lamCur) * ΔN_self + a - 1) / (K + b)`. -/
noncomputable def mmGammaPriorMu {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ a b : ℝ) : ℝ :=
  mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a / ((K : ℝ) + b)

/-- Defining equation for `mmGammaPriorMu`. -/
theorem mmGammaPriorMu_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur : Fin m → ℝ) (γ a b : ℝ) :
    mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b =
      mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a / ((K : ℝ) + b) :=
  rfl

private lemma mmGammaPriorSurrogate_decomp {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) {x μCur : ℝ} {β αCur : Fin m → ℝ} {γ a b : ℝ}
    (hx : 0 < x) (hμCur : 0 < μCur) (hβ : ∀ j, 0 < β j) (hαCur : ∀ j, 0 < αCur j)
    (hγ : 0 < γ) :
    mmGammaPriorSurrogate K ΔN_self ΔN x μCur β γ αCur a b =
      mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ +
        (((K : ℝ) + b) * x - mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a * Real.log x) +
        ∑ j : Fin m, (1 * mmKnownDecayExactDenom K γ ΔN j * β j -
          mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j * Real.log (β j)) := by
  rw [mmGammaPriorSurrogate_def, mmExactSurrogate_decomp K ΔN_self ΔN 1 hx hμCur hβ hαCur hγ,
    mmGammaPriorMuNum_def]
  ring

/-- Global minimization of the Gamma-prior regularized MM surrogate over `μ ∈ Set.Ioi 0`
for any fixed positive excitation weights `α`. -/
theorem mmGammaPriorUpdate_isMinOn {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {α αCur : Fin m → ℝ} {γ a b : ℝ}
    (hμCur : 0 < μCur) (hα : ∀ j, 0 < α j) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hDenom : 0 < (K : ℝ) + b)
    (hNum : 0 < mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a) :
    IsMinOn
      (fun μ ↦ mmGammaPriorSurrogate K ΔN_self ΔN μ μCur α γ αCur a b)
      (Set.Ioi 0)
      (mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b) := by
  rw [isMinOn_iff]
  intro μ hμ
  rw [Set.mem_Ioi] at hμ
  have hμNext : 0 < mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b := div_pos hNum hDenom
  change mmGammaPriorSurrogate K ΔN_self ΔN
      (mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b) μCur α γ αCur a b ≤
    mmGammaPriorSurrogate K ΔN_self ΔN μ μCur α γ αCur a b
  rw [mmGammaPriorSurrogate_decomp K ΔN_self ΔN hμNext hμCur hα hαCur hγ,
    mmGammaPriorSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hαCur hγ, mmGammaPriorMu_def]
  have hle := linear_sub_mul_log_min hDenom hNum hμ
  linarith

/-- Uniqueness of the Gamma-prior regularized baseline update on `Set.Ioi 0`. -/
theorem mmGammaPriorUpdate_unique {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {α αCur : Fin m → ℝ} {γ a b : ℝ}
    (hμCur : 0 < μCur) (hα : ∀ j, 0 < α j) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hDenom : 0 < (K : ℝ) + b)
    (hNum : 0 < mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a)
    {μ : ℝ} (hμ : μ ∈ Set.Ioi 0)
    (hle :
      mmGammaPriorSurrogate K ΔN_self ΔN μ μCur α γ αCur a b ≤
      mmGammaPriorSurrogate K ΔN_self ΔN
        (mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b) μCur α γ αCur a b) :
    μ = mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b := by
  rw [Set.mem_Ioi] at hμ
  have hμNext : 0 < mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b := div_pos hNum hDenom
  rw [mmGammaPriorSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hαCur hγ,
    mmGammaPriorSurrogate_decomp K ΔN_self ΔN hμNext hμCur hα hαCur hγ,
    mmGammaPriorMu_def] at hle
  have hmin := linear_sub_mul_log_min hDenom hNum hμ
  have heq :
      ((K : ℝ) + b) * μ - mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a * Real.log μ =
      ((K : ℝ) + b) * (mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a / ((K : ℝ) + b)) -
        mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a *
          Real.log (mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a / ((K : ℝ) + b)) := by
    linarith
  exact (linear_sub_mul_log_eq_iff hDenom hNum hμ).1 heq

/-- Joint global minimization of the Gamma-prior regularized MM surrogate over `(μ, α)` in
`posParams m`. -/
theorem mmGammaPriorJointUpdate_isMinOn {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ a b : ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hDenom : 0 < (K : ℝ) + b)
    (hNumMu : 0 < mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a)
    (hNumAlpha : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    IsMinOn
      (fun p : ℝ × (Fin m → ℝ) ↦
        mmGammaPriorSurrogate K ΔN_self ΔN p.1 μCur p.2 γ αCur a b)
      (posParams m)
      (mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b,
        mmKnownDecayExactAlpha K ΔN_self ΔN 1 μCur αCur γ) := by
  rw [isMinOn_iff]
  intro p hp
  rcases hp with ⟨hμ, hα⟩
  have hμNext : 0 < mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b := div_pos hNumMu hDenom
  have hDenomPos : ∀ j, 0 < mmKnownDecayExactDenom K γ ΔN j :=
    fun j ↦ mmKnownDecayExactDenom_pos_of_num_pos hγ.le (hNumAlpha j)
  have hαNext : ∀ j, 0 < mmKnownDecayExactAlpha K ΔN_self ΔN 1 μCur αCur γ j :=
    fun j ↦ div_pos (hNumAlpha j) (mul_pos one_pos (hDenomPos j))
  have hαNext_eq :
      mmKnownDecayExactAlpha K ΔN_self ΔN 1 μCur αCur γ =
        fun j ↦ mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j /
          (1 * mmKnownDecayExactDenom K γ ΔN j) := by
    ext j; rw [mmKnownDecayExactAlpha_def]
  change mmGammaPriorSurrogate K ΔN_self ΔN
      (mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b) μCur
      (mmKnownDecayExactAlpha K ΔN_self ΔN 1 μCur αCur γ) γ αCur a b ≤
    mmGammaPriorSurrogate K ΔN_self ΔN p.1 μCur p.2 γ αCur a b
  rw [mmGammaPriorSurrogate_decomp K ΔN_self ΔN hμNext hμCur hαNext hαCur hγ,
    mmGammaPriorSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hαCur hγ,
    mmGammaPriorMu_def, hαNext_eq]
  exact decoupled_linear_sub_mul_log_isMin (mmExactSurrogateConst K ΔN_self ΔN μCur αCur γ)
    ((K : ℝ) + b) (mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a)
    (fun j ↦ 1 * mmKnownDecayExactDenom K γ ΔN j)
    (mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ)
    hDenom hNumMu (fun j ↦ mul_pos one_pos (hDenomPos j)) hNumAlpha hμ hα

/-- MAP negative log-posterior objective with Gamma prior on `μ`. -/
noncomputable def nodeMapNegLogPost {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μ : ℝ) (α : Fin m → ℝ) (γ a b : ℝ) : ℝ :=
  nodeNegLogLik K ΔN_self ΔN 1 μ α (fun _ ↦ γ) - (a - 1) * Real.log μ + b * μ

/-- Defining equation for `nodeMapNegLogPost`. -/
theorem nodeMapNegLogPost_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μ : ℝ) (α : Fin m → ℝ) (γ a b : ℝ) :
    nodeMapNegLogPost K ΔN_self ΔN μ α γ a b =
      nodeNegLogLik K ΔN_self ΔN 1 μ α (fun _ ↦ γ) - (a - 1) * Real.log μ + b * μ :=
  rfl

/-- Monotone descent of the Gamma-prior MAP objective under `(mmGammaPriorMu, αNext)`. -/
theorem mm_descent_gammaPrior {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur : Fin m → ℝ} {γ a b : ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγ : 0 < γ)
    (hDenom : 0 < (K : ℝ) + b)
    (hNumMu : 0 < mmGammaPriorMuNum K ΔN_self ΔN μCur αCur γ a)
    (hNumAlpha : ∀ j, 0 < mmKnownDecayAlphaNum K ΔN_self ΔN μCur αCur γ j) :
    nodeMapNegLogPost K ΔN_self ΔN
        (mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b)
        (mmKnownDecayExactAlpha K ΔN_self ΔN 1 μCur αCur γ) γ a b ≤
      nodeMapNegLogPost K ΔN_self ΔN μCur αCur γ a b := by
  set μNext := mmGammaPriorMu K ΔN_self ΔN μCur αCur γ a b
  set αNext := mmKnownDecayExactAlpha K ΔN_self ΔN 1 μCur αCur γ
  have hμNext : 0 < μNext := div_pos hNumMu hDenom
  have hDenomPos : ∀ j, 0 < mmKnownDecayExactDenom K γ ΔN j :=
    fun j ↦ mmKnownDecayExactDenom_pos_of_num_pos hγ.le (hNumAlpha j)
  have hαNext : ∀ j, 0 < αNext j :=
    fun j ↦ div_pos (hNumAlpha j) (mul_pos one_pos (hDenomPos j))
  have h1 :
      nodeMapNegLogPost K ΔN_self ΔN μNext αNext γ a b ≤
        mmGammaPriorSurrogate K ΔN_self ΔN μNext μCur αNext γ αCur a b := by
    have hmaj := mmExactSurrogate_majorizes K ΔN_self ΔN 1 hμNext hμCur hαNext
      (fun _ ↦ hγ) hαCur (fun _ ↦ hγ)
    rw [nodeMapNegLogPost_def, mmGammaPriorSurrogate_def]
    linarith
  have h2 := mmGammaPriorJointUpdate_isMinOn hμCur hαCur hγ hDenom hNumMu hNumAlpha
    (show (μCur, αCur) ∈ posParams m from ⟨hμCur, hαCur⟩)
  have h3 :
      mmGammaPriorSurrogate K ΔN_self ΔN μCur μCur αCur γ αCur a b =
        nodeMapNegLogPost K ΔN_self ΔN μCur αCur γ a b := by
    have hself := mmExactSurrogate_self K ΔN_self ΔN 1 hμCur (fun j ↦ (hαCur j).le) (fun _ ↦ hγ.le)
    rw [mmGammaPriorSurrogate_def, nodeMapNegLogPost_def, hself]
  exact le_trans h1 (le_trans h2 h3.le)

/-! ### 5. Concrete `m = 2, K = 3` non-vacuity witness -/

/-- Concrete `m = 2` count trajectory over `k = 0, 1, 2, 3` with `ΔN 0 = 0`. -/
def witnessCounts : ℕ → Fin 2 → ℕ
  | 1, 0 => 1
  | 1, 1 => 2
  | 2, 0 => 1
  | 2, 1 => 0
  | 3, 0 => 2
  | 3, 1 => 1
  | _, _ => 0

/-- At time step `0`, `witnessCounts` vanishes for every node. -/
theorem witnessCounts_zero (j : Fin 2) : witnessCounts 0 j = 0 := by
  fin_cases j <;> rfl

/-- Evaluation of `witnessCounts` at `(1, 0)`. -/
theorem witnessCounts_one_zero : witnessCounts 1 0 = 1 := rfl

/-- Evaluation of `witnessCounts` at `(1, 1)`. -/
theorem witnessCounts_one_one : witnessCounts 1 1 = 2 := rfl

/-- Evaluation of `witnessCounts` at `(2, 0)`. -/
theorem witnessCounts_two_zero : witnessCounts 2 0 = 1 := rfl

/-- Evaluation of `witnessCounts` at `(2, 1)`. -/
theorem witnessCounts_two_one : witnessCounts 2 1 = 0 := rfl

/-- Evaluation of `witnessCounts` at `(3, 0)`. -/
theorem witnessCounts_three_zero : witnessCounts 3 0 = 2 := rfl

/-- Evaluation of `witnessCounts` at `(3, 1)`. -/
theorem witnessCounts_three_one : witnessCounts 3 1 = 1 := rfl

/-- `witnessCounts` vanishes for all steps `k ≥ 4`. -/
theorem witnessCounts_of_four_le {k : ℕ} (hk : 4 ≤ k) (j : Fin 2) : witnessCounts k j = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  fin_cases j <;> rfl

/-- Observed self-counts at node `0` in the `m = 2, K = 3` witness. -/
def witnessSelf (k : ℕ) : ℕ := witnessCounts k 0

/-- Defining equation for `witnessSelf`. -/
theorem witnessSelf_def (k : ℕ) : witnessSelf k = witnessCounts k 0 := rfl

/-- Evaluation of `witnessSelf` at `0`. -/
theorem witnessSelf_zero : witnessSelf 0 = 0 := by rw [witnessSelf_def, witnessCounts_zero]

/-- Evaluation of `witnessSelf` at `1`. -/
theorem witnessSelf_one : witnessSelf 1 = 1 := by rw [witnessSelf_def, witnessCounts_one_zero]

/-- Evaluation of `witnessSelf` at `2`. -/
theorem witnessSelf_two : witnessSelf 2 = 1 := by rw [witnessSelf_def, witnessCounts_two_zero]

/-- Evaluation of `witnessSelf` at `3`. -/
theorem witnessSelf_three : witnessSelf 3 = 2 := by rw [witnessSelf_def, witnessCounts_three_zero]

/-- Anchor excitation weights `(1/2, 1/4)` in the `m = 2, K = 3` witness. -/
noncomputable def witnessAlphaCur : Fin 2 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 4

/-- Evaluation of `witnessAlphaCur` at `0`. -/
theorem witnessAlphaCur_zero : witnessAlphaCur 0 = 1 / 2 := rfl

/-- Evaluation of `witnessAlphaCur` at `1`. -/
theorem witnessAlphaCur_one : witnessAlphaCur 1 = 1 / 4 := rfl

/-- Vector form of `witnessAlphaCur`. -/
theorem witnessAlphaCur_def : witnessAlphaCur = ![1 / 2, 1 / 4] := by
  ext j; fin_cases j <;> rfl

/-- Exact updated excitation weights `(2/5, 1/6)` in the `m = 2, K = 3` witness. -/
noncomputable def witnessAlphaNext : Fin 2 → ℝ
  | 0 => 2 / 5
  | 1 => 1 / 6

/-- Evaluation of `witnessAlphaNext` at `0`. -/
theorem witnessAlphaNext_zero : witnessAlphaNext 0 = 2 / 5 := rfl

/-- Evaluation of `witnessAlphaNext` at `1`. -/
theorem witnessAlphaNext_one : witnessAlphaNext 1 = 1 / 6 := rfl

/-- Vector form of `witnessAlphaNext`. -/
theorem witnessAlphaNext_def : witnessAlphaNext = ![2 / 5, 1 / 6] := by
  ext j; fin_cases j <;> rfl

private lemma witness_alphaCur_pos : ∀ j : Fin 2, 0 < witnessAlphaCur j := by
  intro j; fin_cases j <;> norm_num [witnessAlphaCur_zero, witnessAlphaCur_one]

private lemma witness_alphaNext_pos : ∀ j : Fin 2, 0 < witnessAlphaNext j := by
  intro j; fin_cases j <;> norm_num [witnessAlphaNext_zero, witnessAlphaNext_one]

private lemma witness_lamCur_vals :
    hawkesIntensityPairwise 1 witnessAlphaCur (fun _ ↦ (1 / 2 : ℝ)) witnessCounts 1 = 1 ∧
    hawkesIntensityPairwise 1 witnessAlphaCur (fun _ ↦ (1 / 2 : ℝ)) witnessCounts 2 = 2 ∧
    hawkesIntensityPairwise 1 witnessAlphaCur (fun _ ↦ (1 / 2 : ℝ)) witnessCounts 3 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [hawkesIntensityPairwise_def, Finset.sum_range_succ, Fin.sum_univ_two,
      hawkesPhi_def, witnessCounts_zero, witnessCounts_one_zero, witnessCounts_one_one,
      witnessCounts_two_zero, witnessCounts_two_one, witnessAlphaCur_zero, witnessAlphaCur_one] <;>
    norm_num

private lemma witness_mu_num_pos :
    0 < mmKnownDecayMuNum 3 witnessSelf witnessCounts 1 witnessAlphaCur (1 / 2) :=
  mmKnownDecayMuNum_pos_of_exists one_pos (fun j ↦ (witness_alphaCur_pos j).le) (by norm_num)
    ⟨1, by simp, by simp [witnessSelf_one]⟩

private lemma witness_alpha_num_pos :
    ∀ j : Fin 2,
      0 < mmKnownDecayAlphaNum 3 witnessSelf witnessCounts 1 witnessAlphaCur (1 / 2) j := by
  intro j
  fin_cases j <;>
    exact mmKnownDecayAlphaNum_pos_of_exists one_pos witness_alphaCur_pos (by norm_num)
      ⟨2, by simp, 1, by simp, by simp [witnessSelf_two],
        by simp [witnessCounts_one_zero, witnessCounts_one_one]⟩

/-- Non-vacuity witness for `hawkesIntensityRec_eq_closed` and explicit values at `k = 0..3`. -/
theorem witness_intensity_eq :
    (∀ k, hawkesIntensityRec 1 witnessAlphaCur (1 / 2) witnessCounts k =
      hawkesIntensityClosed 1 witnessAlphaCur (1 / 2) witnessCounts k) ∧
    hawkesIntensityRec 1 witnessAlphaCur (1 / 2) witnessCounts 0 = 1 ∧
    hawkesIntensityRec 1 witnessAlphaCur (1 / 2) witnessCounts 1 = 1 ∧
    hawkesIntensityRec 1 witnessAlphaCur (1 / 2) witnessCounts 2 = 2 ∧
    hawkesIntensityRec 1 witnessAlphaCur (1 / 2) witnessCounts 3 = 2 := by
  refine ⟨fun k ↦ hawkesIntensityRec_eq_closed 1 witnessAlphaCur (1 / 2) witnessCounts k, ?_⟩
  simp [Fin.sum_univ_two, witnessCounts_zero, witnessCounts_one_zero, witnessCounts_one_one,
    witnessCounts_two_zero, witnessCounts_two_one, witnessAlphaCur_zero, witnessAlphaCur_one]
  norm_num

/-- Non-vacuity witness for `neg_log_le_jensenStepSurrogate` at `k = 3`. -/
theorem witness_jensen_le :
    -Real.log (hawkesIntensityPairwise (5 / 6) witnessAlphaNext (fun _ ↦ (1 / 2 : ℝ))
        witnessCounts 3) ≤
      jensenStepSurrogate witnessCounts 3 (5 / 6) 1 witnessAlphaNext (fun _ ↦ (1 / 2 : ℝ))
        witnessAlphaCur (fun _ ↦ (1 / 2 : ℝ)) :=
  neg_log_le_jensenStepSurrogate (by norm_num) (by norm_num) witness_alphaNext_pos
    (fun _ ↦ by norm_num) witness_alphaCur_pos (fun _ ↦ by norm_num) witnessCounts 3

private lemma witness_mu_num_val :
    mmKnownDecayMuNum 3 witnessSelf witnessCounts 1 witnessAlphaCur (1 / 2) = 5 / 2 := by
  obtain ⟨hl1, hl2, hl3⟩ := witness_lamCur_vals
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [mmKnownDecayMuNum_def, hIcc3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  rw [hl1, hl2, hl3]
  simp [witnessSelf_one, witnessSelf_two, witnessSelf_three]
  norm_num

private lemma witness_exact_update_eval :
    mmKnownDecayExactMu 3 witnessSelf witnessCounts 1 1 witnessAlphaCur (1 / 2) = 5 / 6 ∧
    mmKnownDecayExactAlpha 3 witnessSelf witnessCounts 1 1 witnessAlphaCur (1 / 2) =
      witnessAlphaNext := by
  obtain ⟨hl1, hl2, hl3⟩ := witness_lamCur_vals
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hmu :
      mmKnownDecayExactMu 3 witnessSelf witnessCounts 1 1 witnessAlphaCur (1 / 2) = 5 / 6 := by
    rw [mmKnownDecayExactMu_def, witness_mu_num_val]; norm_num
  have halpha :
      mmKnownDecayExactAlpha 3 witnessSelf witnessCounts 1 1 witnessAlphaCur (1 / 2) =
        witnessAlphaNext := by
    ext j
    rw [mmKnownDecayExactAlpha_def, mmKnownDecayAlphaNum_def, mmKnownDecayExactDenom_def, hIcc3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [hl1, hl2, hl3]
    fin_cases j <;>
      simp [Finset.sum_range_succ, hawkesPhi_def, witnessSelf_one, witnessSelf_two,
        witnessSelf_three, witnessCounts_zero, witnessCounts_one_zero, witnessCounts_one_one,
        witnessCounts_two_zero, witnessCounts_two_one, witnessAlphaCur_zero, witnessAlphaCur_one,
        witnessAlphaNext_zero, witnessAlphaNext_one] <;>
      norm_num
  exact ⟨hmu, halpha⟩

/-- Concrete `m = 2, K = 3` witness establishing strict and monotone MM descent
`nodeNegLogLik θNext < nodeNegLogLik θCur` (`≤`). -/
theorem witness_mm_strict_descent :
    nodeNegLogLik 3 witnessSelf witnessCounts 1 (5 / 6) witnessAlphaNext (fun _ ↦ (1 / 2 : ℝ)) <
      nodeNegLogLik 3 witnessSelf witnessCounts 1 1 witnessAlphaCur (fun _ ↦ (1 / 2 : ℝ)) := by
  obtain ⟨hmu_eq, halpha_eq⟩ := witness_exact_update_eval
  have hne : ((1 : ℝ), witnessAlphaCur) ≠
      (mmKnownDecayExactMu 3 witnessSelf witnessCounts 1 1 witnessAlphaCur (1 / 2),
        mmKnownDecayExactAlpha 3 witnessSelf witnessCounts 1 1 witnessAlphaCur (1 / 2)) := by
    rw [hmu_eq]; intro h; have h1 : (1 : ℝ) = 5 / 6 := congrArg Prod.fst h; norm_num at h1
  have hlt := mm_strict_descent_knownDecay (by omega) one_pos one_pos
    witness_alphaCur_pos (by norm_num) witness_mu_num_pos witness_alpha_num_pos hne
  rwa [hmu_eq, halpha_eq] at hlt

/-- Monotone MM descent witness for `m = 2, K = 3`. -/
theorem witness_mm_descent :
    nodeNegLogLik 3 witnessSelf witnessCounts 1 (5 / 6) witnessAlphaNext (fun _ ↦ (1 / 2 : ℝ)) ≤
      nodeNegLogLik 3 witnessSelf witnessCounts 1 1 witnessAlphaCur (fun _ ↦ (1 / 2 : ℝ)) :=
  witness_mm_strict_descent.le

/-- Non-vacuity witness for `mmKnownDecayTruncUpdate_isMinOn` and `mmGammaPriorUpdate_isMinOn` on
the `m = 2, K = 3` trajectory (with `a = 5 / 2, b = 3`). -/
theorem witness_trunc_and_gammaPrior_isMinOn :
    IsMinOn
      (fun p : ℝ × (Fin 2 → ℝ) ↦
        mmKnownDecayTruncSurrogate 3 witnessSelf witnessCounts p.1 1 p.2 (1 / 2) witnessAlphaCur)
      (posParams 2)
      (mmKnownDecayTruncMu 3 witnessSelf witnessCounts 1 witnessAlphaCur (1 / 2),
        mmKnownDecayTruncAlpha 3 witnessSelf witnessCounts 1 witnessAlphaCur (1 / 2)) ∧
    IsMinOn
      (fun μ ↦ mmGammaPriorSurrogate 3 witnessSelf witnessCounts μ 1 witnessAlphaNext (1 / 2)
        witnessAlphaCur (5 / 2) 3)
      (Set.Ioi 0)
      (2 / 3) := by
  refine ⟨mmKnownDecayTruncUpdate_isMinOn (by omega) witnessCounts_zero one_pos
      witness_alphaCur_pos (by norm_num) witness_mu_num_pos witness_alpha_num_pos, ?_⟩
  have hgamma_mu :
      mmGammaPriorMu 3 witnessSelf witnessCounts 1 witnessAlphaCur (1 / 2) (5 / 2) 3 = 2 / 3 := by
    rw [mmGammaPriorMu_def, mmGammaPriorMuNum_def, witness_mu_num_val]; norm_num
  have hgamma_num_pos :
      0 < mmGammaPriorMuNum 3 witnessSelf witnessCounts 1 witnessAlphaCur (1 / 2) (5 / 2) := by
    rw [mmGammaPriorMuNum_def, witness_mu_num_val]; norm_num
  rw [← hgamma_mu]
  exact mmGammaPriorUpdate_isMinOn one_pos witness_alphaNext_pos witness_alphaCur_pos
    (by norm_num) (by norm_num) hgamma_num_pos

end

end Papers.arxiv_2504_20758
