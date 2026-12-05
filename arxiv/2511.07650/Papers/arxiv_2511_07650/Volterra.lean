module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.CountablyCompact
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.MeasureTheory.Function.L1Space.Dual

/-!
# Discontinuous Volterra Equations, Grid Bounds, and Analytical Tools

Develops the deterministic analytical infrastructure for `arXiv:2511.07650v2`:

- Essential lower and upper envelope limits (`essInfLim`, `essSupLim`) and discontinuous Volterra
  integral equation solutions (`IsDiscontinuousVolterraSol`, Definition 2.3).
- Uniform-to-grid oscillation bound for monotone functions (`sup_sub_le_grid_of_monotoneOn`,
  Lemma 2.5) and the uniform convergence upgrade criterion.
- Sequential weak-star compactness for `[0, 1]`-valued bounded functions on `[0, T]` via the
  metrizable unit ball of `StrongDual ℝ (Lp ℝ 1 (volume.restrict (Icc 0 T)))`.
- Fubini convolution identities, Lebesgue differentiation for Volterra convolutions, local
  extremum derivative vanishing, and the `sSup` exit-point comparison lemma used in uniqueness
  proofs.

## Main declarations

- `Papers.arxiv_2511_07650.essInfBall`, `Papers.arxiv_2511_07650.essSupBall`
- `Papers.arxiv_2511_07650.essInfLim`, `Papers.arxiv_2511_07650.essSupLim`
- `Papers.arxiv_2511_07650.IsDiscontinuousVolterraSol`
- `Papers.arxiv_2511_07650.sup_sub_le_grid_of_monotoneOn`,
  `Papers.arxiv_2511_07650.tendstoUniformlyOn_of_monotoneOn_grid`
- `Papers.arxiv_2511_07650.exists_subseq_weakStar_Icc`
- `Papers.arxiv_2511_07650.integral_Ioc_mul_kernelIntegral_eq`,
  `Papers.arxiv_2511_07650.integral_Ioc_mul_kernelIntegral_ibp`,
  `Papers.arxiv_2511_07650.integral_Ioc_le_const_of_ae_deriv_le_zero`

## Source correspondence

- `queue_loss_v2.tex` (`arXiv:2511.07650v2`):
  - `\label{eq:g-bar}`: `essInfLim`, `essSupLim`
  - `\label{def:sol_Vol}`: `IsDiscontinuousVolterraSol`
  - `\label{lem:to-be-written}`: `sup_sub_le_grid_of_monotoneOn`

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_07650

/-! ### Essential envelopes and discontinuous Volterra solutions -/

section DiscontinuousVolterra

/-- Essential infimum of `p : ℝ → ℝ` on the open ball `(t - ε, t + ε)` with respect to Lebesgue
measure. -/
def essInfBall (p : ℝ → ℝ) (t ε : ℝ) : ℝ :=
  sSup {c : ℝ | ∀ᵐ s ∂(volume.restrict (Ioo (t - ε) (t + ε))), c ≤ p s}

/-- Essential supremum of `p : ℝ → ℝ` on the open ball `(t - ε, t + ε)` with respect to Lebesgue
measure. -/
def essSupBall (p : ℝ → ℝ) (t ε : ℝ) : ℝ :=
  sInf {c : ℝ | ∀ᵐ s ∂(volume.restrict (Ioo (t - ε) (t + ε))), p s ≤ c}

/-- Definitional equation for `essInfBall`. -/
theorem essInfBall_def (p : ℝ → ℝ) (t ε : ℝ) :
    essInfBall p t ε =
      sSup {c : ℝ | ∀ᵐ s ∂(volume.restrict (Ioo (t - ε) (t + ε))), c ≤ p s} := rfl

/-- Definitional equation for `essSupBall`. -/
theorem essSupBall_def (p : ℝ → ℝ) (t ε : ℝ) :
    essSupBall p t ε =
      sInf {c : ℝ | ∀ᵐ s ∂(volume.restrict (Ioo (t - ε) (t + ε))), p s ≤ c} := rfl

/-- Essential lower envelope `lim_{ε ↓ 0} essInf_{|t-s|<ε} p(s)`. -/
def essInfLim (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (essInfBall p t '' Ioi 0)

/-- Essential upper envelope `lim_{ε ↓ 0} essSup_{|t-s|<ε} p(s)`. -/
def essSupLim (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf (essSupBall p t '' Ioi 0)

/-- Definitional equation for `essInfLim`. -/
theorem essInfLim_def (p : ℝ → ℝ) (t : ℝ) :
    essInfLim p t = sSup (essInfBall p t '' Ioi 0) := rfl

/-- Definitional equation for `essSupLim`. -/
theorem essSupLim_def (p : ℝ → ℝ) (t : ℝ) :
    essSupLim p t = sInf (essSupBall p t '' Ioi 0) := rfl

private lemma volume_Ioo_ne_zero {a b : ℝ} (hab : a < b) : volume (Ioo a b) ≠ 0 := by
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)

private lemma ae_Ioo_nonempty {a b : ℝ} (hab : a < b) :
    (ae (volume.restrict (Ioo a b))).NeBot := by
  rw [ae_neBot]
  intro h
  exact volume_Ioo_ne_zero hab (by simpa [Measure.restrict_apply] using h)

private lemma essInfBall_ge_of_forall_mem {p : ℝ → ℝ} {t ε c : ℝ} (hε : 0 < ε)
    (hbd : ∃ M, ∀ s ∈ Ioo (t - ε) (t + ε), p s ≤ M)
    (hc : ∀ s ∈ Ioo (t - ε) (t + ε), c ≤ p s) :
    c ≤ essInfBall p t ε := by
  obtain ⟨M, hM⟩ := hbd
  rw [essInfBall_def]
  refine le_csSup ⟨M, ?_⟩ ?_
  · rintro d hd
    have : (ae (volume.restrict (Ioo (t - ε) (t + ε)))).NeBot :=
      ae_Ioo_nonempty (by linarith)
    have hae : ∀ᵐ s ∂(volume.restrict (Ioo (t - ε) (t + ε))), d ≤ p s ∧ p s ≤ M :=
      hd.and (ae_restrict_of_forall_mem measurableSet_Ioo hM)
    obtain ⟨s, hs⟩ := hae.exists
    exact hs.1.trans hs.2
  · exact ae_restrict_of_forall_mem measurableSet_Ioo hc

private lemma essInfBall_le_of_exists_lt {p : ℝ → ℝ} {t ε c : ℝ}
    (hbd : ∃ m, ∀ s ∈ Ioo (t - ε) (t + ε), m ≤ p s)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo (t - ε) (t + ε))
    (hc : ∀ s ∈ Ioo a b, p s ≤ c) :
    essInfBall p t ε ≤ c := by
  obtain ⟨m, hm⟩ := hbd
  rw [essInfBall_def]
  refine csSup_le ⟨m, ae_restrict_of_forall_mem measurableSet_Ioo hm⟩ ?_
  rintro d hd
  have : (ae (volume.restrict (Ioo a b))).NeBot := ae_Ioo_nonempty hab
  have hd' : ∀ᵐ s ∂(volume.restrict (Ioo a b)), d ≤ p s :=
    ae_restrict_of_ae_restrict_of_subset hsub hd
  obtain ⟨s, hs⟩ := (hd'.and (ae_restrict_of_forall_mem measurableSet_Ioo hc)).exists
  exact hs.1.trans hs.2

private lemma essSupBall_le_of_forall_mem {p : ℝ → ℝ} {t ε c : ℝ} (hε : 0 < ε)
    (hbd : ∃ m, ∀ s ∈ Ioo (t - ε) (t + ε), m ≤ p s)
    (hc : ∀ s ∈ Ioo (t - ε) (t + ε), p s ≤ c) :
    essSupBall p t ε ≤ c := by
  obtain ⟨m, hm⟩ := hbd
  rw [essSupBall_def]
  refine csInf_le ⟨m, ?_⟩ ?_
  · rintro d hd
    have : (ae (volume.restrict (Ioo (t - ε) (t + ε)))).NeBot :=
      ae_Ioo_nonempty (by linarith)
    have hae : ∀ᵐ s ∂(volume.restrict (Ioo (t - ε) (t + ε))), m ≤ p s ∧ p s ≤ d :=
      (ae_restrict_of_forall_mem measurableSet_Ioo hm).and hd
    obtain ⟨s, hs⟩ := hae.exists
    exact hs.1.trans hs.2
  · exact ae_restrict_of_forall_mem measurableSet_Ioo hc

private lemma le_essSupBall_of_exists_gt {p : ℝ → ℝ} {t ε c : ℝ}
    (hbd : ∃ M, ∀ s ∈ Ioo (t - ε) (t + ε), p s ≤ M)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo (t - ε) (t + ε))
    (hc : ∀ s ∈ Ioo a b, c ≤ p s) :
    c ≤ essSupBall p t ε := by
  obtain ⟨M, hM⟩ := hbd
  rw [essSupBall_def]
  refine le_csInf ⟨M, ae_restrict_of_forall_mem measurableSet_Ioo hM⟩ ?_
  rintro d hd
  have : (ae (volume.restrict (Ioo a b))).NeBot := ae_Ioo_nonempty hab
  have hd' : ∀ᵐ s ∂(volume.restrict (Ioo a b)), p s ≤ d :=
    ae_restrict_of_ae_restrict_of_subset hsub hd
  obtain ⟨s, hs⟩ := ((ae_restrict_of_forall_mem measurableSet_Ioo hc).and hd').exists
  exact hs.1.trans hs.2

private lemma essInfBall_indicator_lt (c x ε : ℝ) (hε : 0 < ε) :
    essInfBall (fun s ↦ if s < c then (1 : ℝ) else 0) x ε =
      if x + ε ≤ c then 1 else 0 := by
  let p : ℝ → ℝ := fun s ↦ if s < c then 1 else 0
  have hp_lo : ∃ m, ∀ s ∈ Ioo (x - ε) (x + ε), m ≤ p s :=
    ⟨0, fun s _ ↦ by dsimp only [p]; split_ifs <;> norm_num⟩
  have hp_hi : ∃ M, ∀ s ∈ Ioo (x - ε) (x + ε), p s ≤ M :=
    ⟨1, fun s _ ↦ by dsimp only [p]; split_ifs <;> norm_num⟩
  split_ifs with hxc
  · refine le_antisymm ?_ ?_
    · exact essInfBall_le_of_exists_lt hp_lo (by linarith : x - ε < x + ε) Subset.rfl
        fun s _ ↦ by split_ifs <;> norm_num
    · exact essInfBall_ge_of_forall_mem hε hp_hi fun s hs ↦ by
        simp [hs.2.trans_le hxc]
  · push Not at hxc
    refine le_antisymm ?_ ?_
    · exact essInfBall_le_of_exists_lt hp_lo (max_lt (by linarith) hxc : max (x - ε) c < x + ε)
        (fun s hs ↦ ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩) fun s hs ↦ by
          have hnot : ¬ s < c := not_lt.mpr ((le_max_right _ _).trans hs.1.le)
          simp [hnot]
    · exact essInfBall_ge_of_forall_mem hε hp_hi fun s _ ↦ by
        split_ifs <;> norm_num

private lemma essSupBall_indicator_lt (c x ε : ℝ) (hε : 0 < ε) :
    essSupBall (fun s ↦ if s < c then (1 : ℝ) else 0) x ε =
      if c ≤ x - ε then 0 else 1 := by
  let p : ℝ → ℝ := fun s ↦ if s < c then 1 else 0
  have hp_lo : ∃ m, ∀ s ∈ Ioo (x - ε) (x + ε), m ≤ p s :=
    ⟨0, fun s _ ↦ by dsimp only [p]; split_ifs <;> norm_num⟩
  have hp_hi : ∃ M, ∀ s ∈ Ioo (x - ε) (x + ε), p s ≤ M :=
    ⟨1, fun s _ ↦ by dsimp only [p]; split_ifs <;> norm_num⟩
  split_ifs with hcx
  · refine le_antisymm ?_ ?_
    · exact essSupBall_le_of_forall_mem hε hp_lo fun s hs ↦ by
        have hnot : ¬ s < c := not_lt.mpr (hcx.trans hs.1.le)
        simp [hnot]
    · exact le_essSupBall_of_exists_gt hp_hi (by linarith : x - ε < x + ε) Subset.rfl
        fun s _ ↦ by split_ifs <;> norm_num
  · push Not at hcx
    refine le_antisymm ?_ ?_
    · exact essSupBall_le_of_forall_mem hε hp_lo fun s _ ↦ by
        split_ifs <;> norm_num
    · exact le_essSupBall_of_exists_gt hp_hi (lt_min hcx (by linarith) : x - ε < min c (x + ε))
        (fun s hs ↦ ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩) fun s hs ↦ by
          simp [hs.2.trans_le (min_le_left _ _)]

/-- Essential lower envelope of `1_{s < c}` is `1_{x < c}`. -/
@[simp]
theorem essInfLim_lt (c x : ℝ) :
    essInfLim (fun s ↦ if s < c then (1 : ℝ) else 0) x = if x < c then 1 else 0 := by
  rw [essInfLim_def]
  split_ifs with hxc
  · have hmem : (1 : ℝ) ∈ essInfBall (fun s ↦ if s < c then (1 : ℝ) else 0) x '' Ioi 0 := by
      refine ⟨(c - x) / 2, by simp only [mem_Ioi]; linarith, ?_⟩
      rw [essInfBall_indicator_lt c x _ (by linarith)]
      simp [show x + (c - x) / 2 ≤ c by linarith]
    refine le_antisymm (csSup_le ⟨1, hmem⟩ ?_) (le_csSup ⟨1, ?_⟩ hmem)
    · rintro _ ⟨ε, hε, rfl⟩
      rw [essInfBall_indicator_lt c x ε hε]
      split_ifs <;> norm_num
    · rintro _ ⟨ε, hε, rfl⟩
      rw [essInfBall_indicator_lt c x ε hε]
      split_ifs <;> norm_num
  · push Not at hxc
    have hconst : essInfBall (fun s ↦ if s < c then (1 : ℝ) else 0) x '' Ioi 0 = {0} := by
      ext y
      simp only [mem_image, mem_Ioi, mem_singleton_iff]
      constructor
      · rintro ⟨ε, hε, rfl⟩
        rw [essInfBall_indicator_lt c x ε hε]
        simp [show ¬ x + ε ≤ c by linarith]
      · rintro rfl
        refine ⟨1, zero_lt_one, ?_⟩
        rw [essInfBall_indicator_lt c x 1 zero_lt_one]
        simp [show ¬ x + 1 ≤ c by linarith]
    rw [hconst, csSup_singleton]

/-- Essential upper envelope of `1_{s < c}` is `1_{x ≤ c}`. -/
@[simp]
theorem essSupLim_lt (c x : ℝ) :
    essSupLim (fun s ↦ if s < c then (1 : ℝ) else 0) x = if x ≤ c then 1 else 0 := by
  rw [essSupLim_def]
  split_ifs with hxc
  · have hconst : essSupBall (fun s ↦ if s < c then (1 : ℝ) else 0) x '' Ioi 0 = {1} := by
      ext y
      simp only [mem_image, mem_Ioi, mem_singleton_iff]
      constructor
      · rintro ⟨ε, hε, rfl⟩
        rw [essSupBall_indicator_lt c x ε hε]
        simp [show ¬ c ≤ x - ε by linarith]
      · rintro rfl
        refine ⟨1, zero_lt_one, ?_⟩
        rw [essSupBall_indicator_lt c x 1 zero_lt_one]
        simp [show ¬ c ≤ x - 1 by linarith]
    rw [hconst, csInf_singleton]
  · push Not at hxc
    have hmem : (0 : ℝ) ∈ essSupBall (fun s ↦ if s < c then (1 : ℝ) else 0) x '' Ioi 0 := by
      refine ⟨(x - c) / 2, by simp only [mem_Ioi]; linarith, ?_⟩
      rw [essSupBall_indicator_lt c x _ (by linarith)]
      simp [show c ≤ x - (x - c) / 2 by linarith]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨0, hmem⟩ ?_)
    · rintro _ ⟨ε, hε, rfl⟩
      rw [essSupBall_indicator_lt c x ε hε]
      split_ifs <;> norm_num
    · rintro _ ⟨ε, hε, rfl⟩
      rw [essSupBall_indicator_lt c x ε hε]
      split_ifs <;> norm_num

private lemma essInfBall_indicator_gt (c x ε : ℝ) (hε : 0 < ε) :
    essInfBall (fun s ↦ if c < s then (1 : ℝ) else 0) x ε =
      if c ≤ x - ε then 1 else 0 := by
  let p : ℝ → ℝ := fun s ↦ if c < s then 1 else 0
  have hp_lo : ∃ m, ∀ s ∈ Ioo (x - ε) (x + ε), m ≤ p s :=
    ⟨0, fun s _ ↦ by dsimp only [p]; split_ifs <;> norm_num⟩
  have hp_hi : ∃ M, ∀ s ∈ Ioo (x - ε) (x + ε), p s ≤ M :=
    ⟨1, fun s _ ↦ by dsimp only [p]; split_ifs <;> norm_num⟩
  split_ifs with hcx
  · refine le_antisymm ?_ ?_
    · exact essInfBall_le_of_exists_lt hp_lo (by linarith : x - ε < x + ε) Subset.rfl
        fun s _ ↦ by split_ifs <;> norm_num
    · exact essInfBall_ge_of_forall_mem hε hp_hi fun s hs ↦ by
        simp [hcx.trans_lt hs.1]
  · push Not at hcx
    refine le_antisymm ?_ ?_
    · exact essInfBall_le_of_exists_lt hp_lo (lt_min hcx (by linarith) : x - ε < min c (x + ε))
        (fun s hs ↦ ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩) fun s hs ↦ by
          have hnot : ¬ c < s := not_lt.mpr (hs.2.le.trans (min_le_left _ _))
          simp [hnot]
    · exact essInfBall_ge_of_forall_mem hε hp_hi fun s _ ↦ by
        split_ifs <;> norm_num

private lemma essSupBall_indicator_gt (c x ε : ℝ) (hε : 0 < ε) :
    essSupBall (fun s ↦ if c < s then (1 : ℝ) else 0) x ε =
      if x + ε ≤ c then 0 else 1 := by
  let p : ℝ → ℝ := fun s ↦ if c < s then 1 else 0
  have hp_lo : ∃ m, ∀ s ∈ Ioo (x - ε) (x + ε), m ≤ p s :=
    ⟨0, fun s _ ↦ by dsimp only [p]; split_ifs <;> norm_num⟩
  have hp_hi : ∃ M, ∀ s ∈ Ioo (x - ε) (x + ε), p s ≤ M :=
    ⟨1, fun s _ ↦ by dsimp only [p]; split_ifs <;> norm_num⟩
  split_ifs with hxc
  · refine le_antisymm ?_ ?_
    · exact essSupBall_le_of_forall_mem hε hp_lo fun s hs ↦ by
        have hnot : ¬ c < s := not_lt.mpr (hs.2.le.trans hxc)
        simp [hnot]
    · exact le_essSupBall_of_exists_gt hp_hi (by linarith : x - ε < x + ε) Subset.rfl
        fun s _ ↦ by split_ifs <;> norm_num
  · push Not at hxc
    refine le_antisymm ?_ ?_
    · exact essSupBall_le_of_forall_mem hε hp_lo fun s _ ↦ by
        split_ifs <;> norm_num
    · exact le_essSupBall_of_exists_gt hp_hi (max_lt (by linarith) hxc : max (x - ε) c < x + ε)
        (fun s hs ↦ ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩) fun s hs ↦ by
          simp [(le_max_right _ _).trans_lt hs.1]

/-- Essential lower envelope of `1_{c < s}` is `1_{c < x}`. -/
@[simp]
theorem essInfLim_gt (c x : ℝ) :
    essInfLim (fun s ↦ if c < s then (1 : ℝ) else 0) x = if c < x then 1 else 0 := by
  rw [essInfLim_def]
  split_ifs with hcx
  · have hmem : (1 : ℝ) ∈ essInfBall (fun s ↦ if c < s then (1 : ℝ) else 0) x '' Ioi 0 := by
      refine ⟨(x - c) / 2, by simp only [mem_Ioi]; linarith, ?_⟩
      rw [essInfBall_indicator_gt c x _ (by linarith)]
      simp [show c ≤ x - (x - c) / 2 by linarith]
    refine le_antisymm (csSup_le ⟨1, hmem⟩ ?_) (le_csSup ⟨1, ?_⟩ hmem)
    · rintro _ ⟨ε, hε, rfl⟩
      rw [essInfBall_indicator_gt c x ε hε]
      split_ifs <;> norm_num
    · rintro _ ⟨ε, hε, rfl⟩
      rw [essInfBall_indicator_gt c x ε hε]
      split_ifs <;> norm_num
  · push Not at hcx
    have hconst : essInfBall (fun s ↦ if c < s then (1 : ℝ) else 0) x '' Ioi 0 = {0} := by
      ext y
      simp only [mem_image, mem_Ioi, mem_singleton_iff]
      constructor
      · rintro ⟨ε, hε, rfl⟩
        rw [essInfBall_indicator_gt c x ε hε]
        simp [show ¬ c ≤ x - ε by linarith]
      · rintro rfl
        refine ⟨1, zero_lt_one, ?_⟩
        rw [essInfBall_indicator_gt c x 1 zero_lt_one]
        simp [show ¬ c ≤ x - 1 by linarith]
    rw [hconst, csSup_singleton]

/-- Essential upper envelope of `1_{c < s}` is `1_{c ≤ x}`. -/
@[simp]
theorem essSupLim_gt (c x : ℝ) :
    essSupLim (fun s ↦ if c < s then (1 : ℝ) else 0) x = if c ≤ x then 1 else 0 := by
  rw [essSupLim_def]
  split_ifs with hcx
  · have hconst : essSupBall (fun s ↦ if c < s then (1 : ℝ) else 0) x '' Ioi 0 = {1} := by
      ext y
      simp only [mem_image, mem_Ioi, mem_singleton_iff]
      constructor
      · rintro ⟨ε, hε, rfl⟩
        rw [essSupBall_indicator_gt c x ε hε]
        simp [show ¬ x + ε ≤ c by linarith]
      · rintro rfl
        refine ⟨1, zero_lt_one, ?_⟩
        rw [essSupBall_indicator_gt c x 1 zero_lt_one]
        simp [show ¬ x + 1 ≤ c by linarith]
    rw [hconst, csInf_singleton]
  · push Not at hcx
    have hmem : (0 : ℝ) ∈ essSupBall (fun s ↦ if c < s then (1 : ℝ) else 0) x '' Ioi 0 := by
      refine ⟨(c - x) / 2, by simp only [mem_Ioi]; linarith, ?_⟩
      rw [essSupBall_indicator_gt c x _ (by linarith)]
      simp [show x + (c - x) / 2 ≤ c by linarith]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨0, hmem⟩ ?_)
    · rintro _ ⟨ε, hε, rfl⟩
      rw [essSupBall_indicator_gt c x ε hε]
      split_ifs <;> norm_num
    · rintro _ ⟨ε, hε, rfl⟩
      rw [essSupBall_indicator_gt c x ε hε]
      split_ifs <;> norm_num

/-- Solution concept for the discontinuous Volterra integral equation
`x(t) + ∫_0^t a(t - s) p(x(s)) ds = q(t)` on `[0, T]` (`\label{def:sol_Vol}`). -/
def IsDiscontinuousVolterraSol (p a q x z : ℝ → ℝ) (T : ℝ) : Prop :=
  (∃ M, ∀ t ∈ Icc 0 T, |x t| ≤ M ∧ |z t| ≤ M) ∧
    AEStronglyMeasurable z (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)), essInfLim p (x t) ≤ z t ∧ z t ≤ essSupLim p (x t)) ∧
    (∀ t ∈ Icc 0 T, x t + ∫ s in Ioc 0 t, a (t - s) * z s = q t)

/-- Characterization of `IsDiscontinuousVolterraSol`. -/
@[simp, grind =]
theorem isDiscontinuousVolterraSol_iff (p a q x z : ℝ → ℝ) (T : ℝ) :
    IsDiscontinuousVolterraSol p a q x z T ↔
      (∃ M, ∀ t ∈ Icc 0 T, |x t| ≤ M ∧ |z t| ≤ M) ∧
        AEStronglyMeasurable z (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          essInfLim p (x t) ≤ z t ∧ z t ≤ essSupLim p (x t)) ∧
        (∀ t ∈ Icc 0 T, x t + ∫ s in Ioc 0 t, a (t - s) * z s = q t) :=
  Iff.rfl

end DiscontinuousVolterra

/-! ### Uniform-to-grid oscillation bound (Lemma 2.5) -/

section GridBound

/-- Uniform-to-grid supremum bound for nondecreasing functions `F, H` on `[0, T]` with
`F 0 = H 0` (`\label{lem:to-be-written}`). -/
theorem sup_sub_le_grid_of_monotoneOn {T : ℝ} (hT : 0 ≤ T) {F H : ℝ → ℝ}
    (hF : MonotoneOn F (Icc 0 T)) (hH : MonotoneOn H (Icc 0 T)) (h0 : F 0 = H 0)
    {m : ℕ} (hm : 1 ≤ m) {s : ℕ → ℝ} (hs_mono : Monotone s)
    (hs0 : s 0 = 0) (hsm : s m = T) :
    ∀ t ∈ Icc 0 T,
      |F t - H t| ≤
        (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ (fun j ↦ |F (s j) - H (s j)|) +
          (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
            (fun j ↦ H (s j) - H (s (j - 1))) := by
  intro t ht
  set hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  set D := (Finset.Icc 1 m).sup' hne (fun j ↦ |F (s j) - H (s j)|)
  set O := (Finset.Icc 1 m).sup' hne (fun j ↦ H (s j) - H (s (j - 1)))
  have hD_nonneg : 0 ≤ D :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |F (s j) - H (s j)|)
      (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))
  have hs_mem (k : ℕ) (hk : k ≤ m) : s k ∈ Icc 0 T :=
    ⟨hs0 ▸ hs_mono (Nat.zero_le k), hsm ▸ hs_mono hk⟩
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · have hle : |F (s m) - H (s m)| ≤ D :=
      Finset.le_sup' (fun j ↦ |F (s j) - H (s j)|) (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
    have hO : 0 ≤ O := by
      have h1 := Finset.le_sup' (fun j ↦ H (s j) - H (s (j - 1)))
        (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
      have hH1 : 0 ≤ H (s 1) - H (s 0) :=
        sub_nonneg.mpr (hH (hs_mem 0 (Nat.zero_le m)) (hs_mem 1 hm) (hs_mono (Nat.zero_le 1)))
      exact hH1.trans h1
    rw [hsm] at hle
    linarith
  · have hex : ∃ j ∈ Finset.Icc 1 m, t ∈ Icc (s (j - 1)) (s j) := by
      let S := (Finset.range m).filter (fun k ↦ s k ≤ t)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hs0 ▸ ht.1⟩⟩
      let k := S.max' hS_ne
      have hk_mem := Finset.max'_mem S hS_ne
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk_mem
      have hsk1 : t < s (k + 1) := by
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk_mem.1) with hlt | heq
        · have hk1 : k + 1 ≤ k :=
            Finset.le_max' S (k + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩)
          omega
        · exact htT.not_ge ((hsm ▸ heq ▸ hle))
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, hk_mem.1⟩,
        ⟨hk_mem.2, hsk1.le⟩⟩
    obtain ⟨j, hj, htl, htr⟩ := hex
    have hj_mem := Finset.mem_Icc.mp hj
    have hj1 : j - 1 ≤ m := (Nat.sub_le j 1).trans hj_mem.2
    have hFj : F t ≤ F (s j) := hF ht (hs_mem j hj_mem.2) htr
    have hHj1 : H (s (j - 1)) ≤ H t := hH (hs_mem (j - 1) hj1) ht htl
    have hFj1 : F (s (j - 1)) ≤ F t := hF (hs_mem (j - 1) hj1) ht htl
    have hHj : H t ≤ H (s j) := hH ht (hs_mem j hj_mem.2) htr
    have hDj : |F (s j) - H (s j)| ≤ D :=
      Finset.le_sup' (fun k ↦ |F (s k) - H (s k)|) hj
    have hDj1 : |F (s (j - 1)) - H (s (j - 1))| ≤ D := by
      rcases eq_or_lt_of_le hj_mem.1 with hj_eq | hj_gt
      · have hj0 : j - 1 = 0 := by omega
        rw [hj0, hs0, h0, sub_self, abs_zero]
        exact hD_nonneg
      · refine Finset.le_sup' (fun k ↦ |F (s k) - H (s k)|) (Finset.mem_Icc.mpr ⟨?_, hj1⟩)
        omega
    have hOj : H (s j) - H (s (j - 1)) ≤ O :=
      Finset.le_sup' (fun k ↦ H (s k) - H (s (k - 1))) hj
    rw [abs_le] at hDj hDj1 ⊢
    constructor <;> linarith

/-- Uniform convergence upgrade on `[0, T]` from grid convergence and a uniform modulus of the
nondecreasing compensator `H n`. -/
theorem tendstoUniformlyOn_of_monotoneOn_grid {T : ℝ} (hT : 0 ≤ T) {F H : ℕ → ℝ → ℝ}
    (hF : ∀ n, MonotoneOn (F n) (Icc 0 T)) (hH : ∀ n, MonotoneOn (H n) (Icc 0 T))
    (h0 : ∀ n, F n 0 = H n 0)
    (hgrid : ∀ ε > 0, ∃ (m : ℕ) (s : ℕ → ℝ), 1 ≤ m ∧ Monotone s ∧ s 0 = 0 ∧ s m = T ∧
      (∀ j ∈ Finset.Icc 1 m, ∀ n, H n (s j) - H n (s (j - 1)) ≤ ε) ∧
      (∀ j ≤ m, Tendsto (fun n ↦ |F n (s j) - H n (s j)|) atTop (𝓝 0))) :
    TendstoUniformlyOn (fun n t ↦ F n t - H n t) (fun _ ↦ 0) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨m, s, hm, hs_mono, hs0, hsm, hH_step, h_pt⟩ := hgrid (ε / 2) (half_pos hε)
  have hfin : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc 1 m, |F n (s j) - H n (s j)| < ε / 2 := by
    rw [eventually_all_finset]
    intro j hj
    have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h_pt j hj_le)) (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    simpa only [Real.dist_eq, sub_zero, abs_abs] using hN n hn
  filter_upwards [hfin] with n hn t ht
  have hbd := sup_sub_le_grid_of_monotoneOn hT (hF n) (hH n) (h0 n) hm hs_mono hs0 hsm t ht
  have hD : (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
      (fun j ↦ |F n (s j) - H n (s j)|) < ε / 2 :=
    (Finset.sup'_lt_iff (H := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩)).mpr fun j hj ↦ hn j hj
  have hO : (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
      (fun j ↦ H n (s j) - H n (s (j - 1))) ≤ ε / 2 :=
    Finset.sup'_le _ _ fun j hj ↦ hH_step j hj n
  rw [Real.dist_eq, zero_sub, abs_neg]
  linarith

end GridBound

/-! ### Sequential weak-star compactness on `L^∞([0, T])` -/

section WeakStarCompact

/-- Sequential weak-star compactness for `[0, 1]`-valued functions on `[0, T]`: any sequence
`f n : ℝ → ℝ` taking values in `[0, 1]` on `[0, T]` admits a strictly increasing subsequence
`φ` and a measurable limit `w` taking values in `[0, 1]` such that `∫_[0,T] ψ * f (φ k) →
∫_[0,T] ψ * w` for every `ψ ∈ L¹([0, T])`. -/
theorem exists_subseq_weakStar_Icc {T : ℝ} {f : ℕ → ℝ → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Icc 0 T)))
    (hf_bd : ∀ n, ∀ t ∈ Icc 0 T, f n t ∈ Icc 0 1) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ), StrictMono φ ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
        Tendsto (fun k ↦ ∫ t in Icc 0 T, ψ t * f (φ k) t) atTop
          (𝓝 (∫ t in Icc 0 T, ψ t * w t)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Icc]
  let fMem : ∀ n, MemLp (f n) ∞ μ := fun n ↦
    MemLp.of_bound (hf_meas n) 1 (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      have h01 := hf_bd n t ht
      rw [Real.norm_eq_abs, abs_of_nonneg h01.1]
      exact h01.2)
  let fLp : ℕ → Lp ℝ ∞ μ := fun n ↦ (fMem n).toLp (f n)
  let Φ : Lp ℝ ∞ μ →L[ℝ] WeakDual ℝ (Lp ℝ 1 μ) :=
    (NormedSpace.Dual.continuousLinearMapToWeakDual (𝕜 := ℝ) (E := Lp ℝ 1 μ)).comp
      (Lp.dualOneEquiv ℝ μ).toLinearIsometry.toContinuousLinearMap
  let K : Set (WeakDual ℝ (Lp ℝ 1 μ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 μ)) 1
  have hmem (n : ℕ) : Φ (fLp n) ∈ K := by
    simp only [K, mem_preimage, Metric.mem_closedBall, dist_zero_right, Φ,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    change ‖WeakDual.toStrongDual (StrongDual.toWeakDual (Lp.dualOneEquiv ℝ μ (fLp n)))‖ ≤ 1
    rw [StrongDual.toStrongDual_toWeakDual, (Lp.dualOneEquiv ℝ μ).norm_map,
      Lp.norm_toLp (f n) (fMem n)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    have hbd := eLpNorm_le_of_ae_bound (p := ∞) (hf_meas n)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bd n t ht).1]; exact (hf_bd n t ht).2)
    simpa using hbd
  have hK_cpct : IsCompact K := WeakDual.isCompact_closedBall _ 1
  have hK_seq : IsSeqCompact K := by
    let : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    let : SecondCountableTopology (Lp ℝ 1 μ) := MeasureTheory.Lp.SecondCountableTopology
    let : Nonempty (Metric.closedBall (0 : Lp ℝ 1 μ) 1) := ⟨⟨0, by simp⟩⟩
    have h_emb := WeakDual.isEmbedding_eval_denseSeq hK_cpct
      (TopologicalSpace.denseRange_denseSeq (Metric.closedBall (0 : Lp ℝ 1 μ) 1))
    let : FirstCountableTopology K := h_emb.firstCountableTopology
    exact isSeqCompact_iff_isSeqCompact_univ.mpr
      (isCompact_iff_isCompact_univ.mp hK_cpct).isCountablyCompact.isSeqCompact
  obtain ⟨gK, -, φ, hφ_mono, hφ_lim⟩ := hK_seq (fun n ↦ hmem n)
  let gStrong : StrongDual ℝ (Lp ℝ 1 μ) := WeakDual.toStrongDual gK
  let wLp : Lp ℝ ∞ μ := (Lp.dualOneEquiv ℝ μ).symm gStrong
  have hlim_eval (u : Lp ℝ 1 μ) :
      Tendsto (fun k ↦ ∫ t, fLp (φ k) t * u t ∂μ) atTop (𝓝 (∫ t, wLp t * u t ∂μ)) := by
    have hev : Tendsto (fun k ↦ Φ (fLp (φ k)) u) atTop (𝓝 (gK u)) :=
      (WeakDual.eval_continuous u).continuousAt.tendsto.comp hφ_lim
    have hlhs (k : ℕ) : Φ (fLp (φ k)) u = ∫ t, fLp (φ k) t * u t ∂μ := by
      simp only [Φ, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, NormedSpace.Dual.continuousLinearMapToWeakDual]
      change StrongDual.toWeakDual (Lp.dualOneEquiv ℝ μ (fLp (φ k))) u = _
      rw [StrongDual.toWeakDual_apply, Lp.coe_dualOneEquiv, Lp.toDual_apply]
    have hrhs : gK u = ∫ t, wLp t * u t ∂μ := by
      have h1 : gK u = gStrong u := rfl
      rw [h1, ← Lp.integral_dualOneEquiv_symm_mul gStrong u]
    simpa only [hlhs, hrhs] using hev
  have hw_nonneg : 0 ≤ᵐ[μ] (wLp : ℝ → ℝ) := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (μ := μ)
      ((Lp.memLp wLp).integrable le_top) fun s hs _ ↦ ?_
    have hlim := hlim_eval (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))
    have heq_rhs : (∫ t, wLp t * indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) t ∂μ) =
        ∫ t in s, wLp t ∂μ := by
      dsimp only [wLp]
      exact (Lp.integral_dualOneEquiv_symm_mul gStrong _).trans
        (Lp.setIntegral_dualOneEquiv_symm gStrong hs).symm
    have heq_lhs (k : ℕ) :
        (∫ t, fLp (φ k) t * indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) t ∂μ) =
          ∫ t in s, fLp (φ k) t ∂μ := by
      rw [← Lp.toDual_apply (𝕜 := ℝ) (μ := μ) (q := ∞) (q' := 1) (fLp (φ k)),
        Lp.toDual_indicatorConstLp]
      simp
    rw [heq_rhs] at hlim
    simp_rw [heq_lhs] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae (fMem (φ k)).coeFn_toLp,
      ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)] with t htk htI
    rw [htk]
    exact (hf_bd (φ k) t htI).1
  have hw_le_one : (wLp : ℝ → ℝ) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have hnonneg : 0 ≤ᵐ[μ] fun t ↦ (1 : ℝ) - wLp t := by
      refine ae_nonneg_of_forall_setIntegral_nonneg (μ := μ)
        ((integrable_const (1 : ℝ)).sub ((Lp.memLp wLp).integrable le_top)) fun s hs _ ↦ ?_
      have hsub : ∫ t in s, ((1 : ℝ) - wLp t) ∂μ = μ.real s - ∫ t in s, wLp t ∂μ := by
        rw [integral_sub ((integrable_const 1).integrableOn)
          (((Lp.memLp wLp).integrable le_top).integrableOn), setIntegral_const, smul_eq_mul,
          mul_one]
      rw [hsub, sub_nonneg]
      have hlim := hlim_eval (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))
      have heq_rhs : (∫ t, wLp t * indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) t ∂μ) =
          ∫ t in s, wLp t ∂μ := by
        dsimp only [wLp]
        exact (Lp.integral_dualOneEquiv_symm_mul gStrong _).trans
          (Lp.setIntegral_dualOneEquiv_symm gStrong hs).symm
      have heq_lhs (k : ℕ) :
          (∫ t, fLp (φ k) t * indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) t ∂μ) =
            ∫ t in s, fLp (φ k) t ∂μ := by
        rw [← Lp.toDual_apply (𝕜 := ℝ) (μ := μ) (q := ∞) (q' := 1) (fLp (φ k)),
          Lp.toDual_indicatorConstLp]
        simp
      rw [heq_rhs] at hlim
      simp_rw [heq_lhs] at hlim
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      have hle : ∫ t in s, fLp (φ k) t ∂μ ≤ ∫ t in s, (1 : ℝ) ∂μ := by
        refine setIntegral_mono_ae_restrict
          (((Lp.memLp (fLp (φ k))).integrable le_top).integrableOn)
          (integrableOn_const (measure_ne_top μ s)) ?_
        filter_upwards [ae_restrict_of_ae (fMem (φ k)).coeFn_toLp,
          ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)] with t htk htI
        rw [htk]
        exact (hf_bd (φ k) t htI).2
      simpa [setIntegral_const] using hle
    filter_upwards [hnonneg] with t ht
    exact sub_nonneg.mp ht
  let w_raw : ℝ → ℝ := (Lp.aestronglyMeasurable wLp).mk wLp
  have hw_raw_meas : Measurable w_raw :=
    (Lp.aestronglyMeasurable wLp).stronglyMeasurable_mk.measurable
  have hw_raw_ae : (wLp : ℝ → ℝ) =ᵐ[μ] w_raw := (Lp.aestronglyMeasurable wLp).ae_eq_mk
  let w : ℝ → ℝ := fun t ↦ max 0 (min 1 (w_raw t))
  have hw_meas : Measurable w := measurable_const.max (measurable_const.min hw_raw_meas)
  have hw_mem (t : ℝ) : w t ∈ Icc 0 1 :=
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hw_ae : (wLp : ℝ → ℝ) =ᵐ[μ] w := by
    filter_upwards [hw_nonneg, hw_le_one, hw_raw_ae] with t ht0 ht1 htr
    have ht0' : (0 : ℝ) ≤ wLp t := ht0
    change wLp t = max 0 (min 1 (w_raw t))
    rw [← htr, min_eq_right ht1, max_eq_right ht0']
  refine ⟨φ, w, hφ_mono, hw_meas, hw_mem, fun ψ hψ ↦ ?_⟩
  have hψ_mem : MemLp ψ 1 μ := memLp_one_iff_integrable.mpr hψ
  let u : Lp ℝ 1 μ := hψ_mem.toLp ψ
  have hlim := hlim_eval u
  have heq_lhs (k : ℕ) : (∫ t, fLp (φ k) t * u t ∂μ) = ∫ t in Icc 0 T, ψ t * f (φ k) t := by
    refine integral_congr_ae ?_
    filter_upwards [(fMem (φ k)).coeFn_toLp, hψ_mem.coeFn_toLp] with t htf htψ
    rw [htf, htψ, mul_comm]
  have heq_rhs : (∫ t, wLp t * u t ∂μ) = ∫ t in Icc 0 T, ψ t * w t := by
    refine integral_congr_ae ?_
    filter_upwards [hw_ae, hψ_mem.coeFn_toLp] with t htw htψ
    rw [htw, htψ, mul_comm]
  simpa only [heq_lhs, heq_rhs] using hlim

end WeakStarCompact

/-! ### Fubini convolution identities, AC differentiation, and `sSup` comparison -/

section ConvolutionCalculus

private lemma measurePreserving_sub_left_vol (c : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ c - x) volume volume := by
  have heq : (fun x : ℝ ↦ c - x) = (fun y : ℝ ↦ c + y) ∘ Neg.neg := by
    ext x; simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)

private lemma ae_eq_sub_left_Ioc {T : ℝ} {g g₀ : ℝ → ℝ}
    (hg : g =ᵐ[volume.restrict (Ioc 0 T)] g₀) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    (fun u ↦ g (s - u)) =ᵐ[volume.restrict (Ioc 0 s)] (fun u ↦ g₀ (s - u)) := by
  rw [← restrict_Ico_eq_restrict_Ioc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
  have hg' : ∀ᵐ x ∂volume, x ∈ Ioc 0 T → g x = g₀ x :=
    (ae_restrict_iff' measurableSet_Ioc).mp hg
  filter_upwards [(measurePreserving_sub_left_vol s).quasiMeasurePreserving.ae hg'] with u hu huI
  exact hu ⟨sub_pos.mpr huI.2, by linarith [huI.1, hs.2]⟩

private lemma integral_sub_right_Ioc {g : ℝ → ℝ} {u t : ℝ} (hu : u ≤ t) :
    (∫ s in Ioc u t, g (s - u)) = ∫ x in Ioc 0 (t - u), g x := by
  rw [← intervalIntegral.integral_of_le hu, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hu),
    intervalIntegral.integral_comp_sub_right g u]
  simp

private lemma integral_sub_left_Ioc {g : ℝ → ℝ} {u t : ℝ} (hu : u ≤ t) :
    (∫ v in Ioc u t, g (t - v)) = ∫ x in Ioc 0 (t - u), g x := by
  rw [← intervalIntegral.integral_of_le hu, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hu),
    intervalIntegral.integral_comp_sub_left g t]
  simp

private lemma integrable_triangle_mul_sub {T : ℝ} {k g : ℝ → ℝ}
    (hk : IntegrableOn k (Ioc 0 T) volume) (hg : IntegrableOn g (Ioc 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let k₀ := hk.aestronglyMeasurable.mk k
    let g₀ := hg.aestronglyMeasurable.mk g
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t}
    Integrable (S.indicator fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1))
      (volume.prod volume) := by
  intro k₀ g₀ S
  have hk₀_m : Measurable k₀ := hk.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_m : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hfun_m : Measurable (S.indicator fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) :=
    ((hk₀_m.comp measurable_fst).mul
      (hg₀_m.comp (measurable_snd.sub measurable_fst))).indicator hS_m
  refine ⟨hfun_m.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have henorm : (fun p : ℝ × ℝ ↦ ‖S.indicator (fun p ↦ k₀ p.1 * g₀ (p.2 - p.1)) p‖ₑ) =
      fun p : ℝ × ℝ ↦ S.indicator (fun p ↦ ‖k₀ p.1 * g₀ (p.2 - p.1)‖ₑ) p := by
    ext p
    by_cases hp : p ∈ S <;> simp [hp]
  rw [henorm, lintegral_prod _ (by fun_prop)]
  have hinner (u : ℝ) :
      (∫⁻ s : ℝ, S.indicator (fun p ↦ ‖k₀ p.1 * g₀ (p.2 - p.1)‖ₑ) (u, s) ∂volume) =
        (Ioc 0 t).indicator (fun u ↦ ‖k₀ u‖ₑ * ∫⁻ s in Ioc u t, ‖g₀ (s - u)‖ₑ) u := by
    by_cases hu : u ∈ Ioc 0 t
    · rw [indicator_of_mem hu]
      have hsec : (fun s : ℝ ↦ S.indicator (fun p ↦ ‖k₀ p.1 * g₀ (p.2 - p.1)‖ₑ) (u, s)) =
          (Ioc u t).indicator (fun s ↦ ‖k₀ u‖ₑ * ‖g₀ (s - u)‖ₑ) := by
        ext s
        by_cases hs : s ∈ Ioc u t
        · rw [indicator_of_mem (show (u, s) ∈ S from ⟨hu.1, hs.1, hs.2⟩), indicator_of_mem hs,
            eNorm_mul]
        · rw [indicator_of_notMem hs, indicator_of_notMem]
          intro hmem
          exact hs ⟨hmem.2.1, hmem.2.2⟩
      rw [hsec, lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (by fun_prop)]
    · have hzero : (fun s : ℝ ↦ S.indicator (fun p ↦ ‖k₀ p.1 * g₀ (p.2 - p.1)‖ₑ) (u, s)) =
          fun _ ↦ 0 := by
        ext s
        exact indicator_of_notMem (by rintro ⟨h0, h1, h2⟩; exact hu ⟨h0, h1.le.trans h2⟩) _
      rw [indicator_of_notMem hu, hzero, lintegral_zero]
  simp_rw [hinner, lintegral_indicator measurableSet_Ioc]
  have hbd (u : ℝ) (hu : u ∈ Ioc 0 t) :
      ‖k₀ u‖ₑ * (∫⁻ s in Ioc u t, ‖g₀ (s - u)‖ₑ) ≤ ‖k₀ u‖ₑ * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ := by
    refine mul_le_mul_right ?_ _
    have hmap : ∫⁻ s in Ioc u t, ‖g₀ (s - u)‖ₑ = ∫⁻ x in Ioc 0 (t - u), ‖g₀ x‖ₑ := by
      have hmp := ((measurePreserving_sub_right volume u).lintegral_comp_emb
        (measurableEmbedding_subRight u) ((Ioc 0 (t - u)).indicator fun x ↦ ‖g₀ x‖ₑ)).symm
      simp only [lintegral_indicator measurableSet_Ioc] at hmp
      rw [← lintegral_indicator measurableSet_Ioc, hmp]
      refine lintegral_congr fun s ↦ ?_
      simp only [Set.indicator_apply, mem_Ioc, sub_pos, tsub_le_iff_right]
      by_cases hs : u < s ∧ s ≤ t <;> simp [hs]
    rw [hmap]
    exact lintegral_mono_set (Ioc_subset_Ioc_right (by linarith [hu.1, ht.2]))
  calc ∫⁻ u in Ioc 0 t, ‖k₀ u‖ₑ * ∫⁻ s in Ioc u t, ‖g₀ (s - u)‖ₑ
      ≤ ∫⁻ u in Ioc 0 t, ‖k₀ u‖ₑ * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ :=
        setLIntegral_mono' measurableSet_Ioc hbd
    _ ≤ (∫⁻ u in Ioc 0 T, ‖k₀ u‖ₑ) * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ := by
        rw [lintegral_mul_const _ (by fun_prop)]
        exact mul_le_mul_left (lintegral_mono_set (Ioc_subset_Ioc_right ht.2)) _
    _ < ∞ := by
        have hk_lt : ∫⁻ u in Ioc 0 T, ‖k₀ u‖ₑ < ∞ := by
          have hk0 : k =ᵐ[volume.restrict (Ioc 0 T)] k₀ := hk.aestronglyMeasurable.ae_eq_mk
          rw [← lintegral_congr_ae (hk0.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
          exact hk.2
        have hg_lt : ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ < ∞ := by
          have hg0 : g =ᵐ[volume.restrict (Ioc 0 T)] g₀ := hg.aestronglyMeasurable.ae_eq_mk
          rw [← lintegral_congr_ae (hg0.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
          exact hg.2
        exact ENNReal.mul_lt_top hk_lt hg_lt

private lemma integrable_triangle_mul_sub_left {T : ℝ} {k g : ℝ → ℝ}
    (hk : IntegrableOn k (Ioc 0 T) volume) (hg : IntegrableOn g (Ioc 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let k₀ := hk.aestronglyMeasurable.mk k
    let g₀ := hg.aestronglyMeasurable.mk g
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t}
    Integrable (S.indicator fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2))
      (volume.prod volume) := by
  intro k₀ g₀ S
  have hk₀_m : Measurable k₀ := hk.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_m : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hfun_m : Measurable (S.indicator fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) :=
    ((hk₀_m.comp measurable_fst).mul
      (hg₀_m.comp (measurable_const.sub measurable_snd))).indicator hS_m
  refine ⟨hfun_m.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have henorm : (fun p : ℝ × ℝ ↦ ‖S.indicator (fun p ↦ k₀ p.1 * g₀ (t - p.2)) p‖ₑ) =
      fun p : ℝ × ℝ ↦ S.indicator (fun p ↦ ‖k₀ p.1 * g₀ (t - p.2)‖ₑ) p := by
    ext p
    by_cases hp : p ∈ S <;> simp [hp]
  rw [henorm, lintegral_prod _ (by fun_prop)]
  have hinner (u : ℝ) :
      (∫⁻ v : ℝ, S.indicator (fun p ↦ ‖k₀ p.1 * g₀ (t - p.2)‖ₑ) (u, v) ∂volume) =
        (Ioc 0 t).indicator (fun u ↦ ‖k₀ u‖ₑ * ∫⁻ v in Ioc u t, ‖g₀ (t - v)‖ₑ) u := by
    by_cases hu : u ∈ Ioc 0 t
    · rw [indicator_of_mem hu]
      have hsec : (fun v : ℝ ↦ S.indicator (fun p ↦ ‖k₀ p.1 * g₀ (t - p.2)‖ₑ) (u, v)) =
          (Ioc u t).indicator (fun v ↦ ‖k₀ u‖ₑ * ‖g₀ (t - v)‖ₑ) := by
        ext v
        by_cases hv : v ∈ Ioc u t
        · rw [indicator_of_mem (show (u, v) ∈ S from ⟨hu.1, hv.1, hv.2⟩), indicator_of_mem hv,
            eNorm_mul]
        · rw [indicator_of_notMem hv, indicator_of_notMem]
          intro hmem
          exact hv ⟨hmem.2.1, hmem.2.2⟩
      rw [hsec, lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (by fun_prop)]
    · have hzero : (fun v : ℝ ↦ S.indicator (fun p ↦ ‖k₀ p.1 * g₀ (t - p.2)‖ₑ) (u, v)) =
          fun _ ↦ 0 := by
        ext v
        exact indicator_of_notMem (by rintro ⟨h0, h1, h2⟩; exact hu ⟨h0, h1.le.trans h2⟩) _
      rw [indicator_of_notMem hu, hzero, lintegral_zero]
  simp_rw [hinner, lintegral_indicator measurableSet_Ioc]
  have hbd (u : ℝ) (hu : u ∈ Ioc 0 t) :
      ‖k₀ u‖ₑ * (∫⁻ v in Ioc u t, ‖g₀ (t - v)‖ₑ) ≤ ‖k₀ u‖ₑ * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ := by
    refine mul_le_mul_right ?_ _
    have hmap : ∫⁻ v in Ioc u t, ‖g₀ (t - v)‖ₑ = ∫⁻ x in Ico 0 (t - u), ‖g₀ x‖ₑ := by
      have hmp := ((measurePreserving_sub_left_vol t).lintegral_comp_emb
        (measurableEmbedding_subLeft t) ((Ico 0 (t - u)).indicator fun x ↦ ‖g₀ x‖ₑ)).symm
      simp only [lintegral_indicator measurableSet_Ico] at hmp
      rw [← lintegral_indicator measurableSet_Ioc, hmp]
      refine lintegral_congr fun v ↦ ?_
      simp only [Set.indicator_apply, mem_Ico, mem_Ioc]
      by_cases hv : u < v ∧ v ≤ t
      · simp [hv, show 0 ≤ t - v by linarith, show t - v < t - u by linarith]
      · by_cases htv : 0 ≤ t - v ∧ t - v < t - u
        · exact (hv ⟨by linarith, by linarith⟩).elim
        · simp only [hv, htv, ↓reduceIte]
    rw [hmap, ← restrict_Ico_eq_restrict_Ioc]
    exact lintegral_mono_set
      (Ico_subset_Ico_right (by linarith [hu.1, ht.2]) : Ico 0 (t - u) ⊆ Ico 0 T)
  calc ∫⁻ u in Ioc 0 t, ‖k₀ u‖ₑ * ∫⁻ v in Ioc u t, ‖g₀ (t - v)‖ₑ
      ≤ ∫⁻ u in Ioc 0 t, ‖k₀ u‖ₑ * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ :=
        setLIntegral_mono' measurableSet_Ioc hbd
    _ ≤ (∫⁻ u in Ioc 0 T, ‖k₀ u‖ₑ) * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ := by
        rw [lintegral_mul_const _ (by fun_prop)]
        exact mul_le_mul_left (lintegral_mono_set (Ioc_subset_Ioc_right ht.2)) _
    _ < ∞ := by
        have hk_lt : ∫⁻ u in Ioc 0 T, ‖k₀ u‖ₑ < ∞ := by
          have hk0 : k =ᵐ[volume.restrict (Ioc 0 T)] k₀ := hk.aestronglyMeasurable.ae_eq_mk
          rw [← lintegral_congr_ae (hk0.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
          exact hk.2
        have hg_lt : ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ < ∞ := by
          have hg0 : g =ᵐ[volume.restrict (Ioc 0 T)] g₀ := hg.aestronglyMeasurable.ae_eq_mk
          rw [← lintegral_congr_ae (hg0.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
          exact hg.2
        exact ENNReal.mul_lt_top hk_lt hg_lt

/-- **Fubini convolution identity**: for `k, g` integrable on `(0, T]` and `t ∈ [0, T]`,
`∫ u in Ioc 0 t, k u * (∫ x in Ioc 0 (t - u), g x) =
  ∫ s in Ioc 0 t, ∫ u in Ioc 0 s, k u * g (s - u)`. -/
theorem integral_Ioc_mul_kernelIntegral_eq {T : ℝ} {k g : ℝ → ℝ}
    (hk : IntegrableOn k (Ioc 0 T) volume) (hg : IntegrableOn g (Ioc 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ u in Ioc 0 t, k u * (∫ x in Ioc 0 (t - u), g x)) =
      ∫ s in Ioc 0 t, ∫ u in Ioc 0 s, k u * g (s - u) := by
  let k₀ := hk.aestronglyMeasurable.mk k
  let g₀ := hg.aestronglyMeasurable.mk g
  have hk_ae : k =ᵐ[volume.restrict (Ioc 0 T)] k₀ := hk.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[volume.restrict (Ioc 0 T)] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t}
  have hint := integrable_triangle_mul_sub hk hg ht
  have hlhs_ae : (fun u ↦ k u * ∫ x in Ioc 0 (t - u), g x) =ᵐ[volume.restrict (Ioc 0 t)]
      fun u ↦ k₀ u * ∫ x in Ioc 0 (t - u), g₀ x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hk_ae,
      ae_restrict_mem measurableSet_Ioc] with u hu huI
    rw [hu]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (by linarith [huI.1, ht.2])) hg_ae)
  have hrhs_ae : (fun s ↦ ∫ u in Ioc 0 s, k u * g (s - u)) =ᵐ[volume.restrict (Ioc 0 t)]
      fun s ↦ ∫ u in Ioc 0 s, k₀ u * g₀ (s - u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hsT.2) hk_ae,
      ae_eq_sub_left_Ioc hg_ae hsT] with u huk hug
    rw [huk, hug]
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae]
  have hfub : (∫ u : ℝ, ∫ s : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
      ∫ s : ℝ, ∫ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s) :=
    integral_integral_swap hint
  have h1 : (∫ u : ℝ, ∫ s : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
      ∫ u in Ioc 0 t, k₀ u * ∫ x in Ioc 0 (t - u), g₀ x := by
    have hsec (u : ℝ) :
        (∫ s : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
          (Ioc 0 t).indicator (fun u ↦ k₀ u * ∫ x in Ioc 0 (t - u), g₀ x) u := by
      by_cases hu : u ∈ Ioc 0 t
      · rw [indicator_of_mem hu]
        have hfn : (fun s : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
            (Ioc u t).indicator (fun s ↦ k₀ u * g₀ (s - u)) := by
          ext s
          by_cases hs : s ∈ Ioc u t
          · rw [indicator_of_mem (show (u, s) ∈ S from ⟨hu.1, hs.1, hs.2⟩), indicator_of_mem hs]
          · rw [indicator_of_notMem hs, indicator_of_notMem]
            rintro ⟨_, h1, h2⟩
            exact hs ⟨h1, h2⟩
        rw [hfn, integral_indicator measurableSet_Ioc, integral_const_mul,
          integral_sub_right_Ioc hu.2]
      · have hzero : (fun s : ℝ ↦ S.indicator (fun p ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
            fun _ ↦ 0 := by
          ext s
          exact indicator_of_notMem (by rintro ⟨h0, h1, h2⟩; exact hu ⟨h0, h1.le.trans h2⟩) _
        rw [indicator_of_notMem hu, hzero, integral_zero]
    simp_rw [hsec, integral_indicator measurableSet_Ioc]
  have h2 : (∫ s : ℝ, ∫ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
      ∫ s in Ioc 0 t, ∫ u in Ioc 0 s, k₀ u * g₀ (s - u) := by
    have hsec (s : ℝ) :
        (∫ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
          (Ioc 0 t).indicator (fun s ↦ ∫ u in Ioc 0 s, k₀ u * g₀ (s - u)) s := by
      by_cases hs : s ∈ Ioc 0 t
      · rw [indicator_of_mem hs]
        have hfn : (fun u : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
            (Ioo 0 s).indicator (fun u ↦ k₀ u * g₀ (s - u)) := by
          ext u
          by_cases hu : u ∈ Ioo 0 s
          · rw [indicator_of_mem (show (u, s) ∈ S from ⟨hu.1, hu.2, hs.2⟩), indicator_of_mem hu]
          · rw [indicator_of_notMem hu, indicator_of_notMem]
            rintro ⟨h0, h1, _⟩
            exact hu ⟨h0, h1⟩
        rw [hfn, integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc]
      · have hzero : (fun u : ℝ ↦ S.indicator (fun p ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
            fun _ ↦ 0 := by
          ext u
          exact indicator_of_notMem (by rintro ⟨h0, h1, h2⟩; exact hs ⟨h0.trans h1, h2⟩) _
        rw [indicator_of_notMem hs, hzero, integral_zero]
    simp_rw [hsec, integral_indicator measurableSet_Ioc]
  rw [← h1, ← h2]
  exact hfub

/-- Integrability of the convolution `s ↦ ∫ u in Ioc 0 s, k u * g (s - u)` on `(0, T]`. -/
theorem integrableOn_conv_Ioc {T : ℝ} (hT : 0 ≤ T) {k g : ℝ → ℝ}
    (hk : IntegrableOn k (Ioc 0 T) volume) (hg : IntegrableOn g (Ioc 0 T) volume) :
    IntegrableOn (fun s ↦ ∫ u in Ioc 0 s, k u * g (s - u)) (Ioc 0 T) volume := by
  let k₀ := hk.aestronglyMeasurable.mk k
  let g₀ := hg.aestronglyMeasurable.mk g
  have hk_ae : k =ᵐ[volume.restrict (Ioc 0 T)] k₀ := hk.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[volume.restrict (Ioc 0 T)] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ T}
  have hint := integrable_triangle_mul_sub hk hg (right_mem_Icc.mpr hT)
  have hint_s : Integrable (fun s ↦ ∫ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1))
      (u, s)) volume :=
    hint.integral_prod_right
  have heq_s (s : ℝ) : (s ∈ Ioc 0 T) →
      (∫ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
        ∫ u in Ioc 0 s, k u * g (s - u) := fun hs ↦ by
    have hfn : (fun u : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (p.2 - p.1)) (u, s)) =
        (Ioo 0 s).indicator (fun u ↦ k₀ u * g₀ (s - u)) := by
      ext u
      by_cases hu : u ∈ Ioo 0 s
      · rw [indicator_of_mem (show (u, s) ∈ S from ⟨hu.1, hu.2, hs.2⟩), indicator_of_mem hu]
      · rw [indicator_of_notMem hu, indicator_of_notMem]
        rintro ⟨h0, h1, _⟩
        exact hu ⟨h0, h1⟩
    rw [hfn, integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs.2) hk_ae,
      ae_eq_sub_left_Ioc hg_ae hs] with u huk hug
    rw [huk.symm, hug.symm]
  exact hint_s.integrableOn.congr_fun heq_s measurableSet_Ioc

/-- **Volterra integration by parts via Fubini**: for `k, g` integrable on `(0, T]` and
`t ∈ [0, T]`, `∫ u in Ioc 0 t, k u * (∫ x in Ioc 0 (t - u), g x) =
  ∫ v in Ioc 0 t, (∫ u in Ioc 0 v, k u) * g (t - v)`. -/
theorem integral_Ioc_mul_kernelIntegral_ibp {T : ℝ} {k g : ℝ → ℝ}
    (hk : IntegrableOn k (Ioc 0 T) volume) (hg : IntegrableOn g (Ioc 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ u in Ioc 0 t, k u * (∫ x in Ioc 0 (t - u), g x)) =
      ∫ v in Ioc 0 t, (∫ u in Ioc 0 v, k u) * g (t - v) := by
  let k₀ := hk.aestronglyMeasurable.mk k
  let g₀ := hg.aestronglyMeasurable.mk g
  have hk_ae : k =ᵐ[volume.restrict (Ioc 0 T)] k₀ := hk.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[volume.restrict (Ioc 0 T)] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t}
  have hint := integrable_triangle_mul_sub_left hk hg ht
  have hlhs_ae : (fun u ↦ k u * ∫ x in Ioc 0 (t - u), g x) =ᵐ[volume.restrict (Ioc 0 t)]
      fun u ↦ k₀ u * ∫ x in Ioc 0 (t - u), g₀ x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hk_ae,
      ae_restrict_mem measurableSet_Ioc] with u hu huI
    rw [hu]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (by linarith [huI.1, ht.2])) hg_ae)
  have hrhs_ae : (fun v ↦ (∫ u in Ioc 0 v, k u) * g (t - v)) =ᵐ[volume.restrict (Ioc 0 t)]
      fun v ↦ (∫ u in Ioc 0 v, k₀ u) * g₀ (t - v) := by
    have hsub_ae : (fun v ↦ g (t - v)) =ᵐ[volume.restrict (Ioc 0 t)] fun v ↦ g₀ (t - v) := by
      rw [← restrict_Ico_eq_restrict_Ioc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
      have hg' : ∀ᵐ x ∂volume, x ∈ Ioc 0 T → g x = g₀ x :=
        (ae_restrict_iff' measurableSet_Ioc).mp hg_ae
      filter_upwards [(measurePreserving_sub_left_vol t).quasiMeasurePreserving.ae hg']
        with v hv hvI
      exact hv ⟨sub_pos.mpr hvI.2, by linarith [hvI.1, ht.2]⟩
    filter_upwards [hsub_ae, ae_restrict_mem measurableSet_Ioc] with v hgv hvI
    rw [hgv]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (hvI.2.trans ht.2)) hk_ae)
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae]
  have hfub : (∫ u : ℝ, ∫ v : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
      ∫ v : ℝ, ∫ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) (u, v) :=
    integral_integral_swap hint
  have h1 : (∫ u : ℝ, ∫ v : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
      ∫ u in Ioc 0 t, k₀ u * ∫ x in Ioc 0 (t - u), g₀ x := by
    have hsec (u : ℝ) :
        (∫ v : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
          (Ioc 0 t).indicator (fun u ↦ k₀ u * ∫ x in Ioc 0 (t - u), g₀ x) u := by
      by_cases hu : u ∈ Ioc 0 t
      · rw [indicator_of_mem hu]
        have hfn : (fun v : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
            (Ioc u t).indicator (fun v ↦ k₀ u * g₀ (t - v)) := by
          ext v
          by_cases hv : v ∈ Ioc u t
          · rw [indicator_of_mem (show (u, v) ∈ S from ⟨hu.1, hv.1, hv.2⟩), indicator_of_mem hv]
          · rw [indicator_of_notMem hv, indicator_of_notMem]
            rintro ⟨_, h1, h2⟩
            exact hv ⟨h1, h2⟩
        rw [hfn, integral_indicator measurableSet_Ioc, integral_const_mul,
          integral_sub_left_Ioc hu.2]
      · have hzero : (fun v : ℝ ↦ S.indicator (fun p ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
            fun _ ↦ 0 := by
          ext v
          exact indicator_of_notMem (by rintro ⟨h0, h1, h2⟩; exact hu ⟨h0, h1.le.trans h2⟩) _
        rw [indicator_of_notMem hu, hzero, integral_zero]
    simp_rw [hsec, integral_indicator measurableSet_Ioc]
  have h2 : (∫ v : ℝ, ∫ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
      ∫ v in Ioc 0 t, (∫ u in Ioc 0 v, k₀ u) * g₀ (t - v) := by
    have hsec (v : ℝ) :
        (∫ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
          (Ioc 0 t).indicator (fun v ↦ (∫ u in Ioc 0 v, k₀ u) * g₀ (t - v)) v := by
      by_cases hv : v ∈ Ioc 0 t
      · rw [indicator_of_mem hv]
        have hfn : (fun u : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
            (Ioo 0 v).indicator (fun u ↦ k₀ u * g₀ (t - v)) := by
          ext u
          by_cases hu : u ∈ Ioo 0 v
          · rw [indicator_of_mem (show (u, v) ∈ S from ⟨hu.1, hu.2, hv.2⟩), indicator_of_mem hu]
          · rw [indicator_of_notMem hu, indicator_of_notMem]
            rintro ⟨h0, h1, _⟩
            exact hu ⟨h0, h1⟩
        rw [hfn, integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
          integral_mul_const]
      · have hzero : (fun u : ℝ ↦ S.indicator (fun p ↦ k₀ p.1 * g₀ (t - p.2)) (u, v)) =
            fun _ ↦ 0 := by
          ext u
          exact indicator_of_notMem (by rintro ⟨h0, h1, h2⟩; exact hv ⟨h0.trans h1, h2⟩) _
        rw [indicator_of_notMem hv, hzero, integral_zero]
    simp_rw [hsec, integral_indicator measurableSet_Ioc]
  rw [← h1, ← h2]
  exact hfub

/-- Continuity on `[0, T]` of `t ↦ ∫ u in Ioc 0 t, h u` for `h` integrable on `(0, T]`. -/
theorem continuousOn_integral_Ioc {T : ℝ} (hT : 0 ≤ T) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioc 0 T) volume) :
    ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, h u) (Icc 0 T) := by
  have hint : IntervalIntegrable h volume 0 T :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hT |>.mpr hh
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint (a := 0)
    (uIcc_of_le hT ▸ left_mem_Icc.mpr hT)
  rw [uIcc_of_le hT] at hcont
  refine hcont.congr fun t ht ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le ht.1]

/-- Lebesgue differentiation on `(0, T)` for `t ↦ ∫ u in Ioc 0 t, h u`:
`∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasDerivAt (fun s ↦ ∫ u in Ioc 0 s, h u) (h t) t`. -/
theorem ae_hasDerivAt_integral_Ioc {T : ℝ} (hT : 0 ≤ T) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioc 0 T) volume) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasDerivAt (fun s ↦ ∫ u in Ioc 0 s, h u) (h t) t := by
  have hint : IntervalIntegrable h volume 0 T :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hT |>.mpr hh
  have hldt := hint.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hldt] with t ht ht_mem
  have hts : t ∈ uIcc 0 T := uIcc_of_le hT ▸ ⟨ht_mem.1.le, ht_mem.2.le⟩
  have h0s : (0 : ℝ) ∈ uIcc 0 T := uIcc_of_le hT ▸ left_mem_Icc.mpr hT
  have hderiv := ht hts 0 h0s
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht_mem.1] with s hs
  rw [intervalIntegral.integral_of_le hs.le]

/-- At almost every point of `(a, b)` where a function `K ≤ M` reaches its upper bound `M` and
has derivative `k t`, `k t = 0`. -/
theorem ae_deriv_eq_zero_of_leOn {a b M : ℝ} {K k : ℝ → ℝ}
    (hle : ∀ t ∈ Icc a b, K t ≤ M)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt K (k t) t) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), K t = M → k t = 0 := by
  filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_mem ht_eq
  have hloc : IsLocalMax K t := by
    refine Filter.Eventually.mono (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun s hs ↦ ?_
    rw [ht_eq]
    exact hle s ⟨hs.1.le, hs.2.le⟩
  exact hloc.hasDerivAt_eq_zero ht_deriv

/-- At almost every point of `(a, b)` where a function `m ≤ K` reaches its lower bound `m` and
has derivative `k t`, `k t = 0`. -/
theorem ae_deriv_eq_zero_of_geOn {a b m : ℝ} {K k : ℝ → ℝ}
    (hge : ∀ t ∈ Icc a b, m ≤ K t)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt K (k t) t) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), K t = m → k t = 0 := by
  filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_mem ht_eq
  have hloc : IsLocalMin K t := by
    refine Filter.Eventually.mono (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun s hs ↦ ?_
    rw [ht_eq]
    exact hge s ⟨hs.1.le, hs.2.le⟩
  exact hloc.hasDerivAt_eq_zero ht_deriv

/-- **Last-exit comparison lemma** on `[a, b]`: if `K` is continuous on `[a, b]` with
`K v - K u = ∫ s in Ioc u v, k s` for `a ≤ u ≤ v ≤ b`, `K a ≤ c`, and `k t ≤ 0` for a.e.
`t ∈ (a, b]` where `c < K t`, then `K t ≤ c` for all `t ∈ [a, b]`. -/
theorem integral_Ioc_le_const_of_ae_deriv_le_zero {a b c : ℝ} {K k : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc a b))
    (hK_int : ∀ u v, a ≤ u → u ≤ v → v ≤ b → K v - K u = ∫ s in Ioc u v, k s)
    (ha : K a ≤ c)
    (hle : ∀ᵐ t ∂(volume.restrict (Ioc a b)), c < K t → k t ≤ 0) :
    ∀ t ∈ Icc a b, K t ≤ c := by
  intro t₀ ht₀
  by_contra hgt
  push Not at hgt
  let S : Set ℝ := {s ∈ Icc a t₀ | K s ≤ c}
  have hS_ne : S.Nonempty := ⟨a, ⟨⟨le_rfl, ht₀.1⟩, ha⟩⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hK_cont.mono (Icc_subset_Icc_right ht₀.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  let s := sSup S
  have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hst₀ : s < t₀ := lt_of_le_of_ne hs_mem.1.2 fun heq ↦ hgt.not_ge (heq ▸ hs_mem.2)
  have hIoc_gt : ∀ u ∈ Ioc s t₀, c < K u := by
    intro u hu
    by_contra hu_le
    push Not at hu_le
    have hu_mem : u ∈ S := ⟨⟨hs_mem.1.1.trans hu.1.le, hu.2⟩, hu_le⟩
    exact hu.1.not_ge (le_csSup hS_bdd hu_mem)
  have hk_nonpos : ∀ᵐ u ∂(volume.restrict (Ioc s t₀)), k u ≤ 0 := by
    have hsub : Ioc s t₀ ⊆ Ioc a b := Ioc_subset_Ioc hs_mem.1.1 ht₀.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hle,
      ae_restrict_mem measurableSet_Ioc] with u hu huI
    exact hu (hIoc_gt u huI)
  have hint_nonpos : ∫ u in Ioc s t₀, k u ≤ 0 :=
    integral_nonpos_of_ae hk_nonpos
  have heq : K t₀ - K s = ∫ u in Ioc s t₀, k u :=
    hK_int s t₀ hs_mem.1.1 hst₀.le ht₀.2
  linarith [hs_mem.2]

/-- Symmetric lower comparison lemma on `[a, b]`: if `c ≤ K a` and `0 ≤ k t` for a.e. `t ∈ (a, b]`
where `K t < c`, then `c ≤ K t` for all `t ∈ [a, b]`. -/
theorem const_le_integral_Ioc_of_ae_deriv_ge_zero {a b c : ℝ} {K k : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc a b))
    (hK_int : ∀ u v, a ≤ u → u ≤ v → v ≤ b → K v - K u = ∫ s in Ioc u v, k s)
    (ha : c ≤ K a)
    (hge : ∀ᵐ t ∂(volume.restrict (Ioc a b)), K t < c → 0 ≤ k t) :
    ∀ t ∈ Icc a b, c ≤ K t := by
  have hneg := integral_Ioc_le_const_of_ae_deriv_le_zero (c := -c) (K := fun t ↦ -K t)
    (k := fun t ↦ -k t) hK_cont.neg (fun u v hu huv hv ↦ by
      rw [show -K v - (-K u) = -(K v - K u) by ring, hK_int u v hu huv hv, integral_neg])
    (by linarith) (hge.mono fun t ht hlt ↦ by linarith [ht (by linarith)])
  intro t ht
  linarith [hneg t ht]

end ConvolutionCalculus

end Papers.arxiv_2511_07650
