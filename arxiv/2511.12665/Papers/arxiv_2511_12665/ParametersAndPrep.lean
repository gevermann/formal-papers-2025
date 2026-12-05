/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2511_12665.BasicFacts
public import Papers.arxiv_2511_12665.Defs

import PaperLib.Analysis.Convex.BrondstedRockafellar
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Acceleration Parameters and Deterministic Preparatory Lemmas

This module formalizes Section 3.1 (the FISTA acceleration parameters `varphi`, Proposition 3.1,
and Remark 3.2) and the first two preparatory lemmas of Section 3.2 (Lemmas 3.3 and 3.4) of
`arXiv:2511.12665v4`:

* `varphi`: the Nesterov upper-envelope function `t ↦ (1 + √(1 + 4 t^2)) / 2`, its properties
  `1/2 < φ(t) - t` and `φ(t) - t ↓ 1/2`, and equivalence `\eqref{eq:20251113a}`.
* Proposition 3.1 (`\label{prop:20251112a}`, items (i)–(iv)): linear upper bound `t_k ≤ 1 + k`,
  characterization of increasing admissible weights and `1 - β_k ≍ 1 / t_k`, linear lower/upper
  sandwich for `t_k - t_{k-1} ≥ 1/a` (`a ≥ 2`), and power closure `(s_k ^ α)` for `α ∈ [0, 1]`.
* Remark 3.2 (`\label{rmk:FISTAparam_i}`, items (i)–(iii)): canonical Chambolle–Dossal and
  Nesterov parameter sequences, `O(k^α)` constructions, and trichotomy for increasing weights.
* Lemma 3.3: perturbed proximal-gradient descent inequality
  (`inexactProxGrad_descent_ineq` and `inexactProxGrad_ereal_descent_ineq`).
* Lemma 3.4: finite-horizon bound and convergence for sequences
  satisfying `α_{k+1} ≤ α_k + λ_k √(α_{k+1}) + ξ_k`.

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* `\label{eq:20251107a}`, `\label{eq:20251113a}` (lines 674–693): `varphi`, `half_lt_varphi_sub`,
  `varphi_sub_strictAntiOn`, `tendsto_varphi_sub_atTop`, `isNesterovWeightSeq_iff_varphi`.
* Proposition 3.1 (`\label{prop:20251112a}`, lines 698–745): `isNesterovWeightSeq_succ_le_add_one`,
  `isNesterovWeightSeq_le_add_one`, `isNesterovWeightSeq_and_monotone_iff`,
  `beta_momentum_bounds`, `nesterovWeight_sandwich_of_step`, `isNesterovWeightSeq_rpow`.
* Remark 3.2 (`\label{rmk:FISTAparam_i}`, lines 747–765): `nesterovWeight_bounds`,
  `rpow_param_bounds`, `monotone_isNesterovWeightSeq_trichotomy`.
* Lemma 3.3 (`\label{lem:20190313d}`, lines 772–811): `inexactProxGrad_descent_ineq`,
  `inexactProxGrad_ereal_descent_ineq`.
* Lemma 3.4 (`\label{lm:recurrences}`, lines 815–848): `recurrence_sqrt_bound`,
  `recurrence_sqrt_tendsto`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_12665

/-! ### Section 3.1: Acceleration parameters -/

section AccelerationParameters

/-- Upper envelope `φ(t) = (1 + √(1 + 4 t^2)) / 2` governing admissible FISTA momentum weights. -/
def varphi (t : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2

/-- Defining formula for `varphi`. -/
theorem varphi_def (t : ℝ) : varphi t = (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2 := by rfl

/-- For every `t : ℝ`, `1 ≤ varphi t`. -/
theorem one_le_varphi (t : ℝ) : 1 ≤ varphi t := by
  rw [varphi_def]
  have h1 : 1 ≤ Real.sqrt (1 + 4 * t ^ 2) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
  linarith

/-- For every `t : ℝ`, `(varphi t)^2 - varphi t = t^2`. -/
theorem varphi_sq_sub (t : ℝ) : varphi t ^ 2 - varphi t = t ^ 2 := by
  rw [varphi_def]
  set s := Real.sqrt (1 + 4 * t ^ 2)
  have hs : s ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  linarith [show ((1 + s) / 2) ^ 2 - (1 + s) / 2 = (s ^ 2 - 1) / 4 by ring]

/-- Equivalence `1 ≤ u ∧ u^2 - u ≤ t^2 ↔ 1 ≤ u ∧ u ≤ varphi t`. -/
theorem one_le_and_sq_sub_le_iff {t u : ℝ} :
    (1 ≤ u ∧ u ^ 2 - u ≤ t ^ 2) ↔ (1 ≤ u ∧ u ≤ varphi t) := by
  have hsq_eq := varphi_sq_sub t
  constructor
  · rintro ⟨hu, hle⟩
    refine ⟨hu, ?_⟩
    have hquad : (u - 1 / 2) ^ 2 ≤ (varphi t - 1 / 2) ^ 2 := by
      linarith [show (u - 1 / 2) ^ 2 = u ^ 2 - u + 1 / 4 by ring,
        show (varphi t - 1 / 2) ^ 2 = varphi t ^ 2 - varphi t + 1 / 4 by ring]
    have hpos_rhs : 0 ≤ varphi t - 1 / 2 := by
      have : 1 ≤ varphi t := one_le_varphi t
      linarith
    linarith [(abs_le_of_sq_le_sq' hquad hpos_rhs).2]
  · rintro ⟨hu, hle⟩
    refine ⟨hu, ?_⟩
    have hu_half : 0 ≤ u - 1 / 2 := by linarith
    have hquad : (u - 1 / 2) ^ 2 ≤ (varphi t - 1 / 2) ^ 2 :=
      pow_le_pow_left₀ hu_half (by linarith) 2
    linarith [show (u - 1 / 2) ^ 2 = u ^ 2 - u + 1 / 4 by ring,
      show (varphi t - 1 / 2) ^ 2 = varphi t ^ 2 - varphi t + 1 / 4 by ring]

/-- For every `t : ℝ`, `1 / 2 < varphi t - t`. -/
theorem half_lt_varphi_sub (t : ℝ) : 1 / 2 < varphi t - t := by
  rw [varphi_def]
  have hlt : 2 * t < Real.sqrt (1 + 4 * t ^ 2) := by
    by_cases ht : 0 ≤ t
    · refine Real.lt_sqrt_of_sq_lt ?_
      linarith
    · have h1 : 0 < Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
  linarith

/-- Explicit positive rational representation
`varphi t - t - 1 / 2 = (1 / 2) / (√(1 + 4 t^2) + 2 t)` for `0 ≤ t`. -/
theorem varphi_sub_sub_half_eq {t : ℝ} (ht : 0 ≤ t) :
    varphi t - t - 1 / 2 = (1 / 2) / (Real.sqrt (1 + 4 * t ^ 2) + 2 * t) := by
  rw [varphi_def]
  set s := Real.sqrt (1 + 4 * t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hden : s + 2 * t ≠ 0 := by positivity
  have hs_sq : s ^ 2 - (2 * t) ^ 2 = 1 := by
    have h1 : s ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
    linarith
  field_simp
  linarith

/-- The increment `t ↦ varphi t - t` is strictly decreasing on `[0, ∞)`. -/
theorem varphi_sub_strictAntiOn : StrictAntiOn (fun t ↦ varphi t - t) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hlt_sq : 1 + 4 * a ^ 2 < 1 + 4 * b ^ 2 := by nlinarith
  have hlt_sqrt : Real.sqrt (1 + 4 * a ^ 2) < Real.sqrt (1 + 4 * b ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hlt_sq
  have hden_a : 0 < Real.sqrt (1 + 4 * a ^ 2) + 2 * a := by positivity
  have hden_lt : Real.sqrt (1 + 4 * a ^ 2) + 2 * a < Real.sqrt (1 + 4 * b ^ 2) + 2 * b := by
    linarith
  have hdiv := div_lt_div_of_pos_left (by positivity : (0 : ℝ) < 1 / 2) hden_a hden_lt
  linarith [varphi_sub_sub_half_eq ha0, varphi_sub_sub_half_eq hb0]

/-- As `t → ∞`, `varphi t - t → 1 / 2`. -/
theorem tendsto_varphi_sub_atTop : Tendsto (fun t ↦ varphi t - t) atTop (𝓝 (1 / 2)) := by
  have hden : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + 4 * t ^ 2) + 2 * t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ by
      have : 0 ≤ Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_nonneg _
      change 2 * t ≤ Real.sqrt (1 + 4 * t ^ 2) + 2 * t
      linarith)
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2))
  have hrem : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) / (Real.sqrt (1 + 4 * t ^ 2) + 2 * t)) atTop
      (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hev : ∀ᶠ t in atTop, varphi t - t =
      1 / 2 + (1 / 2) / (Real.sqrt (1 + 4 * t ^ 2) + 2 * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [varphi_sub_sub_half_eq ht]
  simpa using (tendsto_const_nhds.add hrem).congr' (hev.mono fun _ h ↦ h.symm)

/-- A sequence `t : ℕ → ℝ` is an admissible Nesterov weight sequence iff `t 0 = 1` and
`1 ≤ t k ≤ varphi (t (k - 1))` for all `k ≥ 1`. -/
theorem isNesterovWeightSeq_iff_varphi {t : ℕ → ℝ} :
    TauCeti.IsNesterovWeightSeq t ↔
      t 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → 1 ≤ t k ∧ t k ≤ varphi (t (k - 1)) := by
  rw [TauCeti.isNesterovWeightSeq_iff]
  constructor
  · rintro ⟨ht0, h1, hsq⟩
    refine ⟨ht0, fun k hk ↦ ?_⟩
    cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      rw [Nat.succ_sub_one]
      exact one_le_and_sq_sub_le_iff.mp ⟨h1 (m + 1), hsq m⟩
  · rintro ⟨ht0, hstep⟩
    have h1 : ∀ k : ℕ, 1 ≤ t k := fun k ↦ by
      cases k with
      | zero => exact ht0.ge
      | succ m => exact (hstep (m + 1) (Nat.succ_pos m)).1
    refine ⟨ht0, h1, fun m ↦ ?_⟩
    have hs := hstep (m + 1) (Nat.succ_pos m)
    rw [Nat.succ_sub_one] at hs
    exact (one_le_and_sq_sub_le_iff.mpr hs).2

/-- Every admissible Nesterov weight sequence satisfies `t (k + 1) ≤ t k + 1` for all `k`. -/
theorem isNesterovWeightSeq_succ_le_add_one {t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t)
    (k : ℕ) : t (k + 1) ≤ t k + 1 := by
  have hle := ((isNesterovWeightSeq_iff_varphi.mp ht).2 (k + 1) (Nat.succ_pos k)).2
  rw [varphi_def, Nat.add_sub_cancel] at hle
  have hsqrt : Real.sqrt (1 + 4 * t k ^ 2) ≤ 1 + 2 * t k := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith [ht.nonneg k], ?_⟩
    linarith [ht.nonneg k]
  linarith

/-- Every admissible Nesterov weight sequence satisfies the linear upper bound
`t k ≤ 1 + (k : ℝ)`. -/
theorem isNesterovWeightSeq_le_add_one {t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t) (k : ℕ) :
    t k ≤ 1 + (k : ℝ) := by
  induction k with
  | zero => simp [ht.zero_eq]
  | succ k ih =>
    push_cast
    linarith [isNesterovWeightSeq_succ_le_add_one ht k]

/-- A sequence `t` is monotone and admissible iff `t 0 = 1` and
`t (k - 1) ≤ t k ≤ varphi (t (k - 1))` for all `k ≥ 1`. -/
theorem isNesterovWeightSeq_and_monotone_iff {t : ℕ → ℝ} :
    (TauCeti.IsNesterovWeightSeq t ∧ Monotone t) ↔
      t 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → t (k - 1) ≤ t k ∧ t k ≤ varphi (t (k - 1)) := by
  constructor
  · rintro ⟨ht, hmono⟩
    refine ⟨ht.zero_eq, fun k hk ↦ ?_⟩
    exact ⟨hmono (Nat.sub_le k 1), ((isNesterovWeightSeq_iff_varphi.mp ht).2 k hk).2⟩
  · rintro ⟨ht0, hstep⟩
    have hmono_step : ∀ k : ℕ, t k ≤ t (k + 1) := fun k ↦ by
      have hs := (hstep (k + 1) (Nat.succ_pos k)).1
      simpa [Nat.succ_sub_one] using hs
    have hmono : Monotone t := monotone_nat_of_le_succ hmono_step
    have h1 : ∀ k : ℕ, 1 ≤ t k := fun k ↦ ht0 ▸ hmono (Nat.zero_le k)
    refine ⟨isNesterovWeightSeq_iff_varphi.mpr ⟨ht0, fun k hk ↦ ?_⟩, hmono⟩
    exact ⟨h1 k, (hstep k hk).2⟩

/-- For a monotone admissible weight sequence with `1 < t 1`, the momentum ratio
`β_k = (t_{k-1} - 1) / t_k` satisfies `0 < β_k < 1` for `k ≥ 2`, and
`1 / t_k ≤ 1 - β_k ≤ 2 / t_k` for all `k ≥ 1`. -/
theorem beta_momentum_bounds {t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t) (hmono : Monotone t)
    (ht1 : 1 < t 1) :
    (∀ k : ℕ, 2 ≤ k → 0 < (t (k - 1) - 1) / t k ∧ (t (k - 1) - 1) / t k < 1) ∧
      (∀ k : ℕ, 1 ≤ k →
        (t k)⁻¹ ≤ 1 - (t (k - 1) - 1) / t k ∧ 1 - (t (k - 1) - 1) / t k ≤ 2 / t k) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hkm1 : 1 ≤ k - 1 := by omega
    have h1_lt : 1 < t (k - 1) := lt_of_lt_of_le ht1 (hmono hkm1)
    have htk_pos : 0 < t k := ht.pos k
    have hle_tk : t (k - 1) ≤ t k := hmono (Nat.sub_le k 1)
    refine ⟨div_pos (sub_pos.mpr h1_lt) htk_pos, ?_⟩
    rw [div_lt_one htk_pos]
    linarith
  · cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      rw [Nat.succ_sub_one]
      have hpos : 0 < t (m + 1) := ht.pos (m + 1)
      have hne : t (m + 1) ≠ 0 := hpos.ne'
      have hid : 1 - (t m - 1) / t (m + 1) = (t (m + 1) - t m + 1) / t (m + 1) := by
        field_simp; ring
      rw [hid, ← one_div]
      have hdiff_nonneg : 0 ≤ t (m + 1) - t m := sub_nonneg.mpr (hmono m.le_succ)
      have hdiff_le_one : t (m + 1) - t m ≤ 1 := by
        linarith [isNesterovWeightSeq_succ_le_add_one ht m]
      exact ⟨div_le_div_of_nonneg_right (by linarith) hpos.le,
        div_le_div_of_nonneg_right (by linarith) hpos.le⟩

/-- Given `a ≥ 2`, if `t 0 = 1` and `t (k - 1) + 1 / a ≤ t k ≤ varphi (t (k - 1))` for all
`k ≥ 1`, then `t` is monotone and admissible, `1 / a ≤ t k - t (k - 1)`, and
`((k : ℝ) + a) / a ≤ t k ≤ (k : ℝ) + 1` (hence `t k → +∞`). -/
theorem nesterovWeight_sandwich_of_step {a : ℝ} (ha : 2 ≤ a) {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (hstep : ∀ k : ℕ, 1 ≤ k → t (k - 1) + 1 / a ≤ t k ∧ t k ≤ varphi (t (k - 1))) :
    (TauCeti.IsNesterovWeightSeq t ∧ Monotone t) ∧
      (∀ k : ℕ, 1 ≤ k → 1 / a ≤ t k - t (k - 1)) ∧
      (∀ k : ℕ, ((k : ℝ) + a) / a ≤ t k ∧ t k ≤ (k : ℝ) + 1) ∧
      Tendsto t atTop atTop := by
  have ha_pos : 0 < a := by linarith
  have h1 : TauCeti.IsNesterovWeightSeq t ∧ Monotone t := by
    refine isNesterovWeightSeq_and_monotone_iff.mpr ⟨ht0, fun k hk ↦ ?_⟩
    have hs := hstep k hk
    have ha_inv : 0 ≤ 1 / a := by positivity
    exact ⟨by linarith, hs.2⟩
  have hdiff : ∀ k : ℕ, 1 ≤ k → 1 / a ≤ t k - t (k - 1) := fun k hk ↦ by
    linarith [(hstep k hk).1]
  have hsand : ∀ k : ℕ, ((k : ℝ) + a) / a ≤ t k ∧ t k ≤ (k : ℝ) + 1 := by
    intro k
    refine ⟨?_, by linarith [isNesterovWeightSeq_le_add_one h1.1 k]⟩
    induction k with
    | zero => simp [ht0, div_self ha_pos.ne']
    | succ k ih =>
      have hk : ((k : ℝ) + 1 + a) / a = ((k : ℝ) + a) / a + 1 / a := by
        field_simp; ring
      have hsucc := hdiff (k + 1) (Nat.succ_pos k)
      rw [Nat.add_sub_cancel] at hsucc
      push_cast
      linarith
  have ht_atTop : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ (hsand k).1) ?_
    have heq : (fun k : ℕ ↦ ((k : ℝ) + a) / a) = fun k : ℕ ↦ (1 / a) * (k : ℝ) + 1 := by
      ext k; field_simp
    rw [heq]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 1 / a)).atTop_add
      tendsto_const_nhds
  exact ⟨h1, hdiff, hsand, ht_atTop⟩

/-- If `α ∈ [0, 1]` and `s` is an admissible Nesterov weight sequence, then `k ↦ s k ^ α` is also
an admissible Nesterov weight sequence. -/
theorem isNesterovWeightSeq_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {s : ℕ → ℝ}
    (hs : TauCeti.IsNesterovWeightSeq s) :
    TauCeti.IsNesterovWeightSeq (fun k ↦ s k ^ α) := by
  rw [TauCeti.isNesterovWeightSeq_iff]
  refine ⟨by simp [hs.zero_eq], fun k ↦ ?_, fun k ↦ ?_⟩
  · exact Real.one_le_rpow (hs.one_le k) hα0
  · have hs_nonneg : 0 ≤ s (k + 1) - 1 := sub_nonneg.mpr (hs.one_le (k + 1))
    have hsubadd : s (k + 1) ^ α ≤ (s (k + 1) - 1) ^ α + 1 := by
      have h := Real.rpow_add_le_add_rpow hs_nonneg zero_le_one hα0 hα1
      simpa using h
    have hsq_pos : 0 ≤ s (k + 1) * (s (k + 1) - 1) :=
      mul_nonneg (hs.nonneg (k + 1)) hs_nonneg
    have hmul_le : s (k + 1) * (s (k + 1) - 1) ≤ s k ^ 2 := by
      linarith [hs.sq_sub_le k]
    calc (s (k + 1) ^ α) ^ 2 - s (k + 1) ^ α
        = s (k + 1) ^ α * (s (k + 1) ^ α - 1) := by ring
      _ ≤ s (k + 1) ^ α * (s (k + 1) - 1) ^ α := by
          refine mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (hs.nonneg (k + 1)) _)
      _ = (s (k + 1) * (s (k + 1) - 1)) ^ α :=
          (Real.mul_rpow (hs.nonneg (k + 1)) hs_nonneg).symm
      _ ≤ (s k ^ 2) ^ α := Real.rpow_le_rpow hsq_pos hmul_le hα0
      _ = (s k ^ α) ^ 2 := by
          rw [← Real.rpow_natCast (s k) 2, ← Real.rpow_mul (hs.nonneg k),
            ← Real.rpow_natCast (s k ^ α) 2, ← Real.rpow_mul (hs.nonneg k)]
          congr 1; ring

/-- The canonical Nesterov weight sequence `TauCeti.nesterovWeight` satisfies
`((k : ℝ) + 2) / 2 ≤ TauCeti.nesterovWeight k ≤ (k : ℝ) + 1`. -/
theorem nesterovWeight_bounds (k : ℕ) :
    ((k : ℝ) + 2) / 2 ≤ TauCeti.nesterovWeight k ∧
      TauCeti.nesterovWeight k ≤ (k : ℝ) + 1 :=
  ⟨TauCeti.half_add_two_le_nesterovWeight k, by
    linarith [isNesterovWeightSeq_le_add_one TauCeti.isNesterovWeightSeq_nesterovWeight k]⟩

/-- For `α ∈ [0, 1]`, both `((k + 2) / 2) ^ α` and `TauCeti.nesterovWeight k ^ α` are monotone
admissible Nesterov weight sequences, with `TauCeti.nesterovWeight k ^ α` bounded between
`((k + 2) / 2) ^ α` and `(k + 1) ^ α`. -/
theorem rpow_param_bounds {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (TauCeti.IsNesterovWeightSeq (fun k : ℕ ↦ (((k : ℝ) + 2) / 2) ^ α) ∧
      Monotone (fun k : ℕ ↦ (((k : ℝ) + 2) / 2) ^ α)) ∧
    (TauCeti.IsNesterovWeightSeq (fun k ↦ TauCeti.nesterovWeight k ^ α) ∧
      Monotone (fun k ↦ TauCeti.nesterovWeight k ^ α) ∧
      ∀ k : ℕ, (((k : ℝ) + 2) / 2) ^ α ≤ TauCeti.nesterovWeight k ^ α ∧
        TauCeti.nesterovWeight k ^ α ≤ ((k : ℝ) + 1) ^ α) := by
  have hcd_seq : (fun k : ℕ ↦ (((k : ℝ) + 2) / 2) ^ α) =
      fun k ↦ TauCeti.chambolleDossalWeight 2 k ^ α := by
    ext k; rw [TauCeti.chambolleDossalWeight_def]
  have hcd_adm := isNesterovWeightSeq_rpow hα0 hα1
    (TauCeti.isNesterovWeightSeq_chambolleDossalWeight (a := 2) le_rfl)
  have hcd_mono : Monotone (fun k : ℕ ↦ (((k : ℝ) + 2) / 2) ^ α) := by
    intro m n hmn
    refine Real.rpow_le_rpow (by positivity) ?_ hα0
    gcongr
  have hnes_adm := isNesterovWeightSeq_rpow hα0 hα1 TauCeti.isNesterovWeightSeq_nesterovWeight
  have hnes_mono : Monotone (fun k ↦ TauCeti.nesterovWeight k ^ α) := fun m n hmn ↦
    Real.rpow_le_rpow (TauCeti.nesterovWeight_pos m).le
      (TauCeti.nesterovWeight_strictMono.monotone hmn) hα0
  refine ⟨⟨hcd_seq ▸ hcd_adm, hcd_mono⟩, hnes_adm, hnes_mono, fun k ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := nesterovWeight_bounds k
  exact ⟨Real.rpow_le_rpow (by positivity) hlow hα0,
    Real.rpow_le_rpow (TauCeti.nesterovWeight_pos k).le hupp hα0⟩

/-- **Asymptotic trichotomy for monotone Nesterov weights:** for any monotone admissible weight
sequence `t`, either `t ≡ 1` (with momentum `(t k - 1) / t (k + 1) = 0`), or `t` converges to a
finite limit `tBar > 1` (with momentum converging to `(tBar - 1) / tBar < 1`), or `t k → +∞`
(with momentum converging to `1`). -/
theorem monotone_isNesterovWeightSeq_trichotomy {t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t)
    (hmono : Monotone t) :
    (∀ k, t k = 1 ∧ (t k - 1) / t (k + 1) = 0) ∨
      (∃ tBar : ℝ, 1 < tBar ∧ Tendsto t atTop (𝓝 tBar) ∧
        Tendsto (fun k ↦ (t k - 1) / t (k + 1)) atTop (𝓝 ((tBar - 1) / tBar)) ∧
        (tBar - 1) / tBar < 1) ∨
      (Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ (t k - 1) / t (k + 1)) atTop (𝓝 1)) := by
  by_cases hbdd : BddAbove (range t)
  · have hconv := tendsto_atTop_ciSup hmono hbdd
    set tBar : ℝ := ⨆ i, t i
    have hle_tBar : ∀ k, t k ≤ tBar := fun k ↦ le_ciSup hbdd k
    have h1_le : 1 ≤ tBar := ht.zero_eq ▸ hle_tBar 0
    rcases h1_le.eq_or_lt with h1 | h1
    · left
      intro k
      have htk1 : t k = 1 := le_antisymm (h1 ▸ hle_tBar k) (ht.one_le k)
      exact ⟨htk1, by simp [htk1]⟩
    · right; left
      refine ⟨tBar, h1, hconv, ?_, ?_⟩
      · have htBar_ne : tBar ≠ 0 := (by linarith : 0 < tBar).ne'
        have hlim_num : Tendsto (fun k ↦ t k - 1) atTop (𝓝 (tBar - 1)) :=
          hconv.sub tendsto_const_nhds
        have hlim_den : Tendsto (fun k ↦ t (k + 1)) atTop (𝓝 tBar) :=
          hconv.comp (tendsto_add_atTop_nat 1)
        exact hlim_num.div hlim_den htBar_ne
      · rw [div_lt_one (by linarith)]
        linarith
  · right; right
    have hunb : ∀ b : ℝ, ∃ k : ℕ, b ≤ t k := fun b ↦ by
      by_contra! hb
      exact hbdd ⟨b, fun _ ⟨k, hk⟩ ↦ hk ▸ (hb k).le⟩
    have ht_atTop : Tendsto t atTop atTop := tendsto_atTop_atTop_of_monotone hmono hunb
    refine ⟨ht_atTop, ?_⟩
    have hid : ∀ k, (t k - 1) / t (k + 1) = 1 - (t (k + 1) - t k + 1) / t (k + 1) := fun k ↦ by
      have hne := ht.ne_zero (k + 1)
      field_simp; ring
    simp_rw [hid]
    have hzero : Tendsto (fun k ↦ (t (k + 1) - t k + 1) / t (k + 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (ht_atTop.comp (tendsto_add_atTop_nat 1))) ?_ ?_
      · intro k
        have hdiff := sub_nonneg.mpr (hmono k.le_succ)
        exact div_nonneg (by linarith) (ht.nonneg (k + 1))
      · intro k
        have hdiff : t (k + 1) - t k ≤ 1 := by linarith [isNesterovWeightSeq_succ_le_add_one ht k]
        exact div_le_div_of_nonneg_right (by linarith) (ht.nonneg (k + 1))
    simpa using tendsto_const_nhds.sub hzero

end AccelerationParameters

/-! ### Section 3.2: Preparatory Lemmas 3.3 and 3.4 -/

section DeterministicPrepLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Perturbed proximal-gradient descent inequality (real-valued form on `dom(g)`):** if
`xPlus ≃_δ prox_{γ g}(x - γ (∇f(x) + b))` with `f` convex and `L`-smooth, `g` proper convex and
lower semicontinuous, and `γ > 0`, then `g xPlus ≠ ⊤` and there exist `δ₁, δ₂ ≥ 0` and `e : H`
with `‖e‖ ≤ δ₂` and `δ₁^2 + δ₂^2 ≤ δ^2` such that for every `z ∈ dom(g)`,
`2 γ (F(xPlus) - F(z)) ≤`
`‖x - z‖^2 - ‖xPlus - z‖^2 - (1 - γ L) ‖x - xPlus‖^2 + 2 ⟪xPlus - z, e - γ b⟫ + δ₁^2`. -/
theorem inexactProxGrad_descent_ineq {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_c : ConvexOn ℝ univ f) (hf_s : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg_p : TauCeti.IsProper g) (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_l : LowerSemicontinuous g) {γ δ : ℝ} (hγ : 0 < γ) {x xPlus b : H}
    (hprox : IsInexactProx (fun w ↦ (γ : EReal) * g w) (x - γ • (gradient f x + b)) xPlus δ) :
    g xPlus ≠ ⊤ ∧
      ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ ^ 2 + δ₂ ^ 2 ≤ δ ^ 2 ∧ ∃ e : H, ‖e‖ ≤ δ₂ ∧
        ∀ z : H, g z ≠ ⊤ →
          2 * γ * (TauCeti.compositeObj f g xPlus - TauCeti.compositeObj f g z) ≤
            ‖x - z‖ ^ 2 - ‖xPlus - z‖ ^ 2 - (1 - γ * L) * ‖x - xPlus‖ ^ 2 +
              2 * ⟪xPlus - z, e - γ • b⟫ + δ₁ ^ 2 := by
  have hxPlus_top : g xPlus ≠ ⊤ := ne_top_of_isInexactProx_scaled hg_p hγ hprox
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hsum, e, he, heps⟩ :=
    exists_inexactProx_scaled_epsSubdiff hg_p hg_c hg_l hγ hprox
  refine ⟨hxPlus_top, δ₁, δ₂, hδ₁, hδ₂, hsum, e, he, fun z hz ↦ ?_⟩
  have hg_diff : (g xPlus).toReal - (g z).toReal ≤
      ⟪xPlus - z, γ⁻¹ • (x - xPlus) - gradient f x + γ⁻¹ • e - b⟫ + δ₁ ^ 2 / (2 * γ) := by
    have hsub := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ H) heps hz
    rw [innerₗ_apply_apply] at hsub
    have hdir : γ⁻¹ • (x - γ • (gradient f x + b) + e - xPlus) =
        γ⁻¹ • (x - xPlus) - gradient f x + γ⁻¹ • e - b := by
      have hne : γ ≠ 0 := hγ.ne'
      simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
      abel
    have hneg : z - xPlus = -(xPlus - z) := by abel
    rw [hdir, hneg, inner_neg_left] at hsub
    linarith
  have hf_1 : f xPlus ≤ f x + ⟪gradient f x, xPlus - x⟫ + L / 2 * ‖xPlus - x‖ ^ 2 :=
    hf_s.apply_le_add_inner_add_div_norm_sq x xPlus
  have hf_2 : f x + ⟪gradient f x, z - x⟫ ≤ f z :=
    hf_c.add_inner_le_of_hasFDerivAt (hf_s.hasFDerivAt x) z
  have hf_diff : f xPlus - f z ≤ ⟪xPlus - z, gradient f x⟫ + L / 2 * ‖xPlus - x‖ ^ 2 := by
    have hinner : ⟪gradient f x, xPlus - x⟫ - ⟪gradient f x, z - x⟫ =
        ⟪xPlus - z, gradient f x⟫ := by
      rw [← inner_sub_right, real_inner_comm]
      congr 1
      abel
    linarith
  have hcomp_diff : TauCeti.compositeObj f g xPlus - TauCeti.compositeObj f g z ≤
      γ⁻¹ * ⟪xPlus - z, x - xPlus⟫ + L / 2 * ‖x - xPlus‖ ^ 2 +
        ⟪xPlus - z, γ⁻¹ • e - b⟫ + δ₁ ^ 2 / (2 * γ) := by
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def, norm_sub_rev x xPlus]
    have hsplit : ⟪xPlus - z, γ⁻¹ • (x - xPlus) - gradient f x + γ⁻¹ • e - b⟫ =
        γ⁻¹ * ⟪xPlus - z, x - xPlus⟫ - ⟪xPlus - z, gradient f x⟫ +
          ⟪xPlus - z, γ⁻¹ • e - b⟫ := by
      have hrearr : γ⁻¹ • (x - xPlus) - gradient f x + γ⁻¹ • e - b =
          γ⁻¹ • (x - xPlus) - gradient f x + (γ⁻¹ • e - b) := by abel
      rw [hrearr, inner_add_right, inner_sub_right, real_inner_smul_right]
    linarith
  have hmul : 2 * γ * (TauCeti.compositeObj f g xPlus - TauCeti.compositeObj f g z) ≤
      2 * ⟪xPlus - z, x - xPlus⟫ + γ * L * ‖x - xPlus‖ ^ 2 +
        2 * ⟪xPlus - z, e - γ • b⟫ + δ₁ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcomp_diff (by positivity : 0 ≤ 2 * γ)
    have h2 : 2 * γ * ⟪xPlus - z, γ⁻¹ • e - b⟫ = 2 * ⟪xPlus - z, e - γ • b⟫ := by
      have hid : γ • (γ⁻¹ • e - b) = e - γ • b := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
      rw [show 2 * γ * ⟪xPlus - z, γ⁻¹ • e - b⟫ = 2 * (γ * ⟪xPlus - z, γ⁻¹ • e - b⟫) by ring,
        ← real_inner_smul_right, hid]
    have h3 : 2 * γ * (γ⁻¹ * ⟪xPlus - z, x - xPlus⟫ + L / 2 * ‖x - xPlus‖ ^ 2 +
        ⟪xPlus - z, γ⁻¹ • e - b⟫ + δ₁ ^ 2 / (2 * γ)) =
        2 * ⟪xPlus - z, x - xPlus⟫ + γ * L * ‖x - xPlus‖ ^ 2 +
          2 * ⟪xPlus - z, e - γ • b⟫ + δ₁ ^ 2 := by
      rw [mul_add, mul_add, mul_add, h2]
      have ha : 2 * γ * (γ⁻¹ * ⟪xPlus - z, x - xPlus⟫) = 2 * ⟪xPlus - z, x - xPlus⟫ := by
        field_simp
      have hb : 2 * γ * (L / 2 * ‖x - xPlus‖ ^ 2) = γ * L * ‖x - xPlus‖ ^ 2 := by ring
      have hc : 2 * γ * (δ₁ ^ 2 / (2 * γ)) = δ₁ ^ 2 := by field_simp
      linarith
    linarith
  have hnorm : ‖x - z‖ ^ 2 = ‖x - xPlus‖ ^ 2 + ‖xPlus - z‖ ^ 2 + 2 * ⟪x - xPlus, xPlus - z⟫ := by
    have hid : x - z = (x - xPlus) + (xPlus - z) := by abel
    rw [hid, norm_add_sq_real]
    ring
  rw [real_inner_comm] at hnorm
  linarith

/-- **Perturbed proximal-gradient descent inequality (extended-real form for all `z : H`):**
under the hypotheses of `inexactProxGrad_descent_ineq`, `2 γ F_ext(xPlus) ≤ 2 γ F_ext(z) +`
`(‖x - z‖^2 - ‖xPlus - z‖^2 - (1 - γ L) ‖x - xPlus‖^2 + 2 ⟪xPlus - z, e - γ b⟫ + δ₁^2 : ℝ)`. -/
theorem inexactProxGrad_ereal_descent_ineq {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_c : ConvexOn ℝ univ f) (hf_s : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg_p : TauCeti.IsProper g) (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_l : LowerSemicontinuous g) {γ δ : ℝ} (hγ : 0 < γ) {x xPlus b : H}
    (hprox : IsInexactProx (fun w ↦ (γ : EReal) * g w) (x - γ • (gradient f x + b)) xPlus δ) :
    g xPlus ≠ ⊤ ∧
      ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ ^ 2 + δ₂ ^ 2 ≤ δ ^ 2 ∧ ∃ e : H, ‖e‖ ≤ δ₂ ∧
        ∀ z : H,
          ((2 * γ : ℝ) : EReal) * TauCeti.erealCompositeObj f g xPlus ≤
            ((2 * γ : ℝ) : EReal) * TauCeti.erealCompositeObj f g z +
              ((‖x - z‖ ^ 2 - ‖xPlus - z‖ ^ 2 - (1 - γ * L) * ‖x - xPlus‖ ^ 2 +
                2 * ⟪xPlus - z, e - γ • b⟫ + δ₁ ^ 2 : ℝ) : EReal) := by
  obtain ⟨hxPlus, δ₁, δ₂, hδ₁, hδ₂, hsum, e, he, hineq⟩ :=
    inexactProxGrad_descent_ineq hf_c hf_s hg_p hg_c hg_l hγ hprox
  refine ⟨hxPlus, δ₁, δ₂, hδ₁, hδ₂, hsum, e, he, fun z ↦ ?_⟩
  rcases eq_or_ne (g z) ⊤ with hz_top | hz_top
  · have hFz : TauCeti.erealCompositeObj f g z = ⊤ :=
      TauCeti.erealCompositeObj_eq_top_iff.mpr hz_top
    rw [hFz, EReal.coe_mul_top_of_pos (by positivity), EReal.top_add_coe]
    exact le_top
  · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_p.ne_bot xPlus) hxPlus,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_p.ne_bot z) hz_top,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hineq z hz_top]

/-- If `α, lam, ξ : ℕ → ℝ` are nonnegative and `α (k + 1) ≤ α k + lam k * √(α (k + 1)) + ξ k` for
all `k`, then for every `k` and `i ≤ k + 1`,
`α i ≤ (√(α 0) + ∑ j ∈ range (k + 1), lam j + √(∑ j ∈ range (k + 1), ξ j)) ^ 2`. -/
theorem recurrence_sqrt_bound {α lam ξ : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hlam : ∀ k, 0 ≤ lam k)
    (hξ : ∀ k, 0 ≤ ξ k)
    (hrec : ∀ k, α (k + 1) ≤ α k + lam k * Real.sqrt (α (k + 1)) + ξ k) (k : ℕ) :
    ∀ i ≤ k + 1,
      α i ≤ (Real.sqrt (α 0) + ∑ j ∈ range (k + 1), lam j +
        Real.sqrt (∑ j ∈ range (k + 1), ξ j)) ^ 2 := by
  let μ : ℕ → ℝ := fun m ↦ α (m + 1)
  let σs : ℕ → ℝ := fun m ↦ α 0 + ∑ j ∈ range (m + 1), ξ j
  have hμ : ∀ m, 0 ≤ μ m := fun m ↦ hα (m + 1)
  have hσ0 : ∀ m, 0 ≤ σs m := fun m ↦
    add_nonneg (hα 0) (sum_nonneg fun j _ ↦ hξ j)
  have hσ_mono : Monotone σs := fun m n hmn ↦ by
    dsimp [σs]
    refine add_le_add le_rfl ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hmn 1))
      fun j _ _ ↦ hξ j
  have hsum_rec : ∀ m, μ m ≤ σs m + ∑ j ∈ range (m + 1), lam j * Real.sqrt (μ j) := by
    intro m
    induction m with
    | zero =>
      dsimp [μ, σs]
      simp only [sum_singleton]
      linarith [hrec 0]
    | succ m ih =>
      dsimp [μ, σs] at ih ⊢
      rw [sum_range_succ _ (m + 1), sum_range_succ _ (m + 1)]
      have hrm := hrec (m + 1)
      linarith
  have hbihari := discrete_bihari_lasalle hμ hlam hσ0 hσ_mono hsum_rec k
  intro i hik
  have hS0 : 0 ≤ ∑ j ∈ range (k + 1), ξ j := sum_nonneg fun j _ ↦ hξ j
  have hsub : Real.sqrt (((∑ j ∈ range (k + 1), lam j) / 2) ^ 2 + σs k) ≤
      (∑ j ∈ range (k + 1), lam j) / 2 + Real.sqrt (α 0) +
        Real.sqrt (∑ j ∈ range (k + 1), ξ j) := by
    have hsq : (((∑ j ∈ range (k + 1), lam j) / 2) ^ 2 + σs k) ≤
        ((∑ j ∈ range (k + 1), lam j) / 2 + Real.sqrt (α 0) +
          Real.sqrt (∑ j ∈ range (k + 1), ξ j)) ^ 2 := by
      dsimp [σs]
      have h1 : Real.sqrt (α 0) ^ 2 = α 0 := Real.sq_sqrt (hα 0)
      have h2 : Real.sqrt (∑ j ∈ range (k + 1), ξ j) ^ 2 = ∑ j ∈ range (k + 1), ξ j :=
        Real.sq_sqrt hS0
      nlinarith [Real.sqrt_nonneg (α 0), Real.sqrt_nonneg (∑ j ∈ range (k + 1), ξ j),
        sum_nonneg fun j (_ : j ∈ range (k + 1)) ↦ hlam j]
    have hL0 : 0 ≤ ∑ j ∈ range (k + 1), lam j := sum_nonneg fun j _ ↦ hlam j
    have hrhs_nonneg : 0 ≤ (∑ j ∈ range (k + 1), lam j) / 2 + Real.sqrt (α 0) +
        Real.sqrt (∑ j ∈ range (k + 1), ξ j) := by positivity
    exact Real.sqrt_le_iff.mpr ⟨hrhs_nonneg, hsq⟩
  cases i with
  | zero =>
    have hle : Real.sqrt (α 0) ≤
        Real.sqrt (α 0) + ∑ j ∈ range (k + 1), lam j + Real.sqrt (∑ j ∈ range (k + 1), ξ j) := by
      linarith [Real.sqrt_nonneg (∑ j ∈ range (k + 1), ξ j),
        sum_nonneg fun j (_ : j ∈ range (k + 1)) ↦ hlam j]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    simpa [Real.sq_sqrt (hα 0)] using hsq
  | succ j =>
    have hjk : j ≤ k := Nat.succ_le_succ_iff.mp hik
    have hsqrt_j : Real.sqrt (α (j + 1)) ≤
        Real.sqrt (α 0) + ∑ r ∈ range (k + 1), lam r +
          Real.sqrt (∑ r ∈ range (k + 1), ξ r) := by
      linarith [hbihari j hjk, hsub]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_j 2
    simpa [Real.sq_sqrt (hα (j + 1))] using hsq

/-- If nonnegative sequences `α, lam, ξ : ℕ → ℝ` satisfy
`α (k + 1) ≤ α k + lam k * √(α (k + 1)) + ξ k` with summable `lam` and `ξ`, then `α` converges to
a finite nonnegative limit. -/
theorem recurrence_sqrt_tendsto {α lam ξ : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hlam : ∀ k, 0 ≤ lam k)
    (hξ : ∀ k, 0 ≤ ξ k) (hlam_sum : Summable lam) (hξ_sum : Summable ξ)
    (hrec : ∀ k, α (k + 1) ≤ α k + lam k * Real.sqrt (α (k + 1)) + ξ k) :
    ∃ l ≥ 0, Tendsto α atTop (𝓝 l) := by
  let M : ℝ := Real.sqrt (α 0) + (∑' j, lam j) + Real.sqrt (∑' j, ξ j)
  have hM : 0 ≤ M :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hlam)) (Real.sqrt_nonneg _)
  have hbound : ∀ k, Real.sqrt (α (k + 1)) ≤ M := by
    intro k
    have hbi := recurrence_sqrt_bound hα hlam hξ hrec k (k + 1) le_rfl
    have hL_le : ∑ j ∈ range (k + 1), lam j ≤ ∑' j, lam j :=
      hlam_sum.sum_le_tsum (range (k + 1)) fun j _ ↦ hlam j
    have hX_le : ∑ j ∈ range (k + 1), ξ j ≤ ∑' j, ξ j :=
      hξ_sum.sum_le_tsum (range (k + 1)) fun j _ ↦ hξ j
    have hle_M : Real.sqrt (α 0) + ∑ j ∈ range (k + 1), lam j +
        Real.sqrt (∑ j ∈ range (k + 1), ξ j) ≤ M := by
      dsimp [M]
      linarith [Real.sqrt_le_sqrt hX_le]
    have hR0 : 0 ≤ Real.sqrt (α 0) + ∑ j ∈ range (k + 1), lam j +
        Real.sqrt (∑ j ∈ range (k + 1), ξ j) :=
      add_nonneg (add_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun j _ ↦ hlam j))
        (Real.sqrt_nonneg _)
    have hsq : α (k + 1) ≤ M ^ 2 :=
      hbi.trans (pow_le_pow_left₀ hR0 hle_M 2)
    exact Real.sqrt_le_iff.mpr ⟨hM, hsq⟩
  let ε : ℕ → ℝ := fun k ↦ lam k * M + ξ k
  have hε : ∀ k, 0 ≤ ε k := fun k ↦ add_nonneg (mul_nonneg (hlam k) hM) (hξ k)
  have hε_sum : Summable ε := (hlam_sum.mul_right M).add hξ_sum
  refine tendsto_of_succ_sub_le hα hε hε_sum fun k ↦ ?_
  have hmul : lam k * Real.sqrt (α (k + 1)) ≤ lam k * M :=
    mul_le_mul_of_nonneg_left (hbound k) (hlam k)
  linarith [hrec k]

end DeterministicPrepLemmas

end Papers.arxiv_2511_12665

end
