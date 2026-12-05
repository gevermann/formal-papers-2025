module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.ReflectionGreen
public import Papers.arxiv_2501_11652.PeriodicPiecewise
public import Papers.arxiv_2501_11652.ConstantSignUnit
public import Papers.arxiv_2501_11652.ConstantSignGeneral

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_11652.KernelReduction
import Papers.arxiv_2501_11652.SecondOrderGreen

/-!
# Diagonal Minimum Candidates of `\overline{H}_{m, M}` for Arbitrary `T > 0`

Formalization of the diagonal minimum analysis in Section 5.4 of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, compiled lines 1985–2010):

- Diagonal lower bound `\overline{q}(s) ≤ \overline{H}_{m, M}(t, s)` (`m > 0`, `M ≥ 0`,
  `\overline{H}_{m, M} ≥ 0` off `D_t`).
- First and second derivatives of `\overline{q}` on `(-T, T) \ D` (`hasDerivAt_qBar_general`,
  `hasDerivAt_deriv_qBar_general`, TeX lines 2003–2004) and strict negativity `\overline{q}'' < 0`.
- Proposition 5.21 (`reflPieceGreen_min_candidates_of_pos_params`, lines 1985–1987): finite
  candidate minimum on `\overline{q}(T)`, `\overline{q}(n⁺)`, and `\overline{q}(n⁻)`
  (`n ∈ ℤ ∩ [-T, T]`).

Verified under standard Lean axioms. Source discrepancies: none in lines 1985–2010.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

public section

private lemma ae_ne_const' (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]

private lemma neg_mem_Icc' {T x : ℝ} (hx : x ∈ Icc (-T) T) : -x ∈ Icc (-T) T :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma Icc_integral_eq' {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    ∫ s in (-T)..T, f s = ∫ s in Icc (-T) T, f s := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

private lemma finite_reflBreakSet_local' (T : ℝ) : (reflBreakSet T).Finite :=
  (Set.finite_range (fun k : PieceIndex T ↦ (k.1 : ℝ))).subset fun _ hx ↦
    let ⟨k, hk⟩ := mem_reflBreakSet.mp hx; ⟨k, hk.symm⟩

private lemma zero_mem_reflBreakSet_local' {T : ℝ} (hT : 0 ≤ T) : (0 : ℝ) ∈ reflBreakSet T :=
  ⟨zeroPieceIndex hT, by simp⟩

private lemma ne_zero_of_not_mem_reflBreakSet' {T x : ℝ} (hT : 0 ≤ T)
    (hx : x ∉ reflBreakSet T) : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem_reflBreakSet_local' hT)

private lemma neg_mem_reflBreakSet_iff_local' {T x : ℝ} :
    -x ∈ reflBreakSet T ↔ x ∈ reflBreakSet T :=
  ⟨fun h ↦ let ⟨k, hk⟩ := mem_reflBreakSet.mp h
    mem_reflBreakSet.mpr ⟨pieceIndexNeg T k, by simp; linarith⟩,
   fun h ↦ let ⟨k, hk⟩ := mem_reflBreakSet.mp h
    mem_reflBreakSet.mpr ⟨pieceIndexNeg T k, by simp; linarith⟩⟩

private lemma not_mem_reflBreakSet_sdiff_zero_iff_local' {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    t ∉ reflBreakSet T \ {0} ↔ ∀ k : ℤ, k ≠ 0 → t ≠ (k : ℝ) := by
  constructor
  · intro h k hk heq; apply h
    have hle : (-k : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by push_cast; linarith [ht.1])
    refine ⟨⟨⟨k, ⟨by omega, Int.le_floor.mpr (by linarith [ht.2])⟩⟩, heq⟩, by simpa [heq]⟩
  · rintro h ⟨⟨k, hk⟩, h0⟩; exact h k.1 (fun hz ↦ h0 (by simp [hk, hz])) hk

private lemma continuous_setIntegral_pieceInterval_reflGreen_local'
    (T m : ℝ) (i : PieceIndex T) :
    Continuous (fun t ↦ ∫ r in pieceInterval T i.1, reflGreen T m t r) := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1 / |Real.sin (m * T)|)
    (Eventually.of_forall fun _ ↦ ((measurable_reflGreen T m).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs]; exact abs_reflGreen_le T m t r)
    (integrableOn_const ((measure_mono (pieceInterval_subset_Icc T i.1)).trans_lt
      measure_Icc_lt_top).ne) ?_
  filter_upwards [ae_restrict_of_ae (ae_ne_const' t₀)] with r hr
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · rw [reflGreen_of_lt hlt]
    exact (by simp only [reflGreenLower_def]; fun_prop :
      ContinuousAt (fun t ↦ reflGreenLower T m t r) t₀).tendsto.congr' (by
        filter_upwards [Ioi_mem_nhds hlt] with t ht; exact (reflGreen_of_lt ht).symm)
  · rw [reflGreen_of_le hgt.le]
    exact (by simp only [reflGreenUpper_def]; fun_prop :
      ContinuousAt (fun t ↦ reflGreenUpper T m t r) t₀).tendsto.congr' (by
        filter_upwards [Iio_mem_nhds hgt] with t (ht : t < r); exact (reflGreen_of_le ht.le).symm)

private lemma antitoneOn_Icc_of_deriv_nonpos_finset {a b : ℝ} {f : ℝ → ℝ} (S : Finset ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → ∃ d ≤ 0, HasDerivAt f d x) : AntitoneOn f (Icc a b) := by
  induction hn : S.card using Nat.strong_induction_on generalizing a b S with
  | ind n ih =>
    by_cases hhit : ∃ c ∈ S, c ∈ Ioo a b
    · rcases hhit with ⟨c, hcS, hcab⟩
      have hsub1 : AntitoneOn f (Icc a c) :=
        ih (S.erase c).card (hn ▸ Finset.card_erase_lt_of_mem hcS) (S.erase c)
          (hf.mono (Icc_subset_Icc_right hcab.2.le))
          (fun x hx hxne ↦ hd x ⟨hx.1, hx.2.trans hcab.2⟩ fun hxS ↦
            hxne (Finset.mem_erase.mpr ⟨hx.2.ne, hxS⟩)) rfl
      have hsub2 : AntitoneOn f (Icc c b) :=
        ih (S.erase c).card (hn ▸ Finset.card_erase_lt_of_mem hcS) (S.erase c)
          (hf.mono (Icc_subset_Icc_left hcab.1.le))
          (fun x hx hxne ↦ hd x ⟨hcab.1.trans hx.1, hx.2⟩ fun hxS ↦
            hxne (Finset.mem_erase.mpr ⟨hx.1.ne', hxS⟩)) rfl
      intro x hx y hy hxy
      rcases le_or_gt x c with hxc | hcx
      · rcases le_or_gt y c with hyc | hcy
        · exact hsub1 ⟨hx.1, hxc⟩ ⟨hy.1, hyc⟩ hxy
        · exact (hsub2 ⟨le_rfl, hcab.2.le⟩ ⟨hcy.le, hy.2⟩ hcy.le).trans
            (hsub1 ⟨hx.1, hxc⟩ ⟨hcab.1.le, le_rfl⟩ hxc)
      · exact hsub2 ⟨hcx.le, hx.2⟩ ⟨hcx.le.trans hxy, hy.2⟩ hxy
    · push Not at hhit
      exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
        (fun x hx ↦
          have hx' : x ∈ Ioo a b := interior_Icc (α := ℝ) (a := a) (b := b) ▸ hx
          let ⟨d, _, hdx⟩ := hd x hx' fun h ↦ hhit x h hx'
          hdx.differentiableAt.differentiableWithinAt)
        fun x hx ↦
          have hx' : x ∈ Ioo a b := interior_Icc (α := ℝ) (a := a) (b := b) ▸ hx
          let ⟨d, hd0, hdx⟩ := hd x hx' fun h ↦ hhit x h hx'
          hdx.deriv ▸ hd0

private lemma strictAntiOn_Icc_of_deriv_neg_finset {a b : ℝ} {f : ℝ → ℝ} (S : Finset ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → ∃ d < 0, HasDerivAt f d x) : StrictAntiOn f (Icc a b) := by
  induction hn : S.card using Nat.strong_induction_on generalizing a b S with
  | ind n ih =>
    by_cases hhit : ∃ c ∈ S, c ∈ Ioo a b
    · rcases hhit with ⟨c, hcS, hcab⟩
      have hsub1 : StrictAntiOn f (Icc a c) :=
        ih (S.erase c).card (hn ▸ Finset.card_erase_lt_of_mem hcS) (S.erase c)
          (hf.mono (Icc_subset_Icc_right hcab.2.le))
          (fun x hx hxne ↦ hd x ⟨hx.1, hx.2.trans hcab.2⟩ fun hxS ↦
            hxne (Finset.mem_erase.mpr ⟨hx.2.ne, hxS⟩)) rfl
      have hsub2 : StrictAntiOn f (Icc c b) :=
        ih (S.erase c).card (hn ▸ Finset.card_erase_lt_of_mem hcS) (S.erase c)
          (hf.mono (Icc_subset_Icc_left hcab.1.le))
          (fun x hx hxne ↦ hd x ⟨hcab.1.trans hx.1, hx.2⟩ fun hxS ↦
            hxne (Finset.mem_erase.mpr ⟨hx.1.ne', hxS⟩)) rfl
      intro x hx y hy hxy
      rcases lt_trichotomy x c with hxc | rfl | hcx
      · rcases lt_trichotomy y c with hyc | rfl | hcy
        · exact hsub1 ⟨hx.1, hxc.le⟩ ⟨hy.1, hyc.le⟩ hxy
        · exact hsub1 ⟨hx.1, hxc.le⟩ ⟨hcab.1.le, le_rfl⟩ hxc
        · exact (hsub2 ⟨le_rfl, hcab.2.le⟩ ⟨hcy.le, hy.2⟩ hcy).trans
            (hsub1 ⟨hx.1, hxc.le⟩ ⟨hcab.1.le, le_rfl⟩ hxc)
      · exact hsub2 ⟨le_rfl, hcab.2.le⟩ ⟨hxy.le, hy.2⟩ hxy
      · exact hsub2 ⟨hcx.le, hx.2⟩ ⟨(hcx.trans hxy).le, hy.2⟩ hxy
    · push Not at hhit
      exact strictAntiOn_of_deriv_neg (convex_Icc a b) hf fun x hx ↦
        have hx' : x ∈ Ioo a b := interior_Icc (α := ℝ) (a := a) (b := b) ▸ hx
        let ⟨d, hd0, hdx⟩ := hd x hx' fun h ↦ hhit x h hx'
        hdx.deriv ▸ hd0

/-! ### 1. Diagonal lower bound for `m > 0`, `M ≥ 0` -/

private lemma qBar_le_reflPieceGreen_core {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hm0 : 0 < m) (hM0 : 0 ≤ M)
    (hnn_all : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 ≤ reflPieceGreen T m M t s)
    (s : ℝ) (hs : s ∈ Icc (-T) T) :
    let f : ℝ → ℝ := fun t ↦ reflPieceGreen T m M t s
    let fR : ℝ → ℝ := fun t ↦
      if t = s then reflPieceGreenLowerAt T m M s else reflPieceGreen T m M t s
    AntitoneOn f (Icc (-T) s) ∧ AntitoneOn fR (Icc s T) ∧
      ((∀ u ∈ Icc (-T) T, 0 < reflPieceGreen T m M u s) →
        StrictAntiOn f (Icc (-T) s) ∧ StrictAntiOn fR (Icc s T)) := by
  intro f fR
  let S : Finset ℝ := insert s (insert (-s)
    (Finset.image (fun k : PieceIndex T ↦ (k.1 : ℝ)) Finset.univ))
  let tailF : ℝ → ℝ := fun t ↦ M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
    reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
      ∫ r in pieceInterval T i.1, reflGreen T m t r
  have htail_cont : Continuous tailF := continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_setIntegral_pieceInterval_reflGreen_local' T m i))
  have hfL_eq : ∀ t ≤ s, f t = reflGreenUpper T m t s - tailF t := fun t ht ↦ by
    simp only [f, tailF, reflPieceGreen_eq_sum_pieceInterval hT.le, reflGreen_of_le ht]
  have hfR_eq : ∀ t ≥ s, fR t = reflGreenLower T m t s - tailF t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [fR, tailF, reflPieceGreenLowerAt_def]
    · simp only [fR, tailF, ite_eq_right hlt.ne', reflPieceGreen_eq_sum_pieceInterval hT.le,
        reflGreen_of_lt hlt]
  have hf_cont : ContinuousOn f (Icc (-T) s) :=
    (((continuous_reflGreenUpper T m).comp (continuous_id.prodMk continuous_const)).sub
      htail_cont).continuousOn.congr fun t ht ↦ hfL_eq t ht.2
  have hfR_cont : ContinuousOn fR (Icc s T) :=
    (((continuous_reflGreenLower T m).comp (continuous_id.prodMk continuous_const)).sub
      htail_cont).continuousOn.congr fun t ht ↦ hfR_eq t ht.1
  have hS_mem : ∀ {x : ℝ}, x ∉ S → x ≠ s ∧ x ≠ -s ∧ x ∉ reflBreakSet T \ {0} := fun {x} hx ↦
    ⟨fun h ↦ hx (by simp [S, h]), fun h ↦ hx (by simp [S, h]), fun h ↦ by
      rcases h with ⟨⟨k, hk⟩, _⟩
      exact hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)))⟩
  have hd_le : ∀ {x : ℝ}, x ∈ Ioo (-T) T → x ∉ S →
      HasDerivAt (fun t ↦ reflPieceGreen T m M t s)
        (-m * reflPieceGreen T m M (-x) s - M * reflPieceGreen T m M (truncZero x) s) x ∧
      -m * reflPieceGreen T m M (-x) s - M * reflPieceGreen T m M (truncZero x) s ≤ 0 := by
    intro x hx hxS
    obtain ⟨h1, h2, h3⟩ := hS_mem hxS
    refine ⟨hasDerivAt_reflPieceGreen_fst hT hm hdet hx h1 h2 h3, ?_⟩
    have hnx := neg_mem_Icc' (Ioo_subset_Icc_self hx)
    have htr := pieceIndex_coe_mem_Icc ⟨truncZero x, truncZero_mem_Icc (Ioo_subset_Icc_self hx)⟩
    have := hnn_all (-x) hnx s hs
    have := hnn_all (truncZero x) htr s hs
    nlinarith
  have hd_f : ∀ x ∈ Ioo (-T) s, x ∉ S → ∃ d ≤ 0, HasDerivAt f d x := fun x hx hxS ↦
    let ⟨hd, hle⟩ := hd_le ⟨hx.1, hx.2.trans_le hs.2⟩ hxS; ⟨_, hle, hd⟩
  have hd_fR : ∀ x ∈ Ioo s T, x ∉ S → ∃ d ≤ 0, HasDerivAt fR d x := fun x hx hxS ↦
    let ⟨hd, hle⟩ := hd_le ⟨hs.1.trans_lt hx.1, hx.2⟩ hxS
    ⟨_, hle, hd.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx.1)
      fun y (hy : s < y) ↦ by simp [fR, hy.ne'])⟩
  refine ⟨antitoneOn_Icc_of_deriv_nonpos_finset S hf_cont hd_f,
    antitoneOn_Icc_of_deriv_nonpos_finset S hfR_cont hd_fR, fun hpos ↦ ?_⟩
  have hd_neg : ∀ {x : ℝ}, x ∈ Ioo (-T) T → x ∉ S →
      -m * reflPieceGreen T m M (-x) s - M * reflPieceGreen T m M (truncZero x) s < 0 := by
    intro x hx hxS
    have h1 := hpos (-x) (neg_mem_Icc' (Ioo_subset_Icc_self hx))
    have h2 := hnn_all (truncZero x)
      (pieceIndex_coe_mem_Icc ⟨truncZero x, truncZero_mem_Icc (Ioo_subset_Icc_self hx)⟩) s hs
    nlinarith
  exact ⟨strictAntiOn_Icc_of_deriv_neg_finset S hf_cont fun x hx hxS ↦
      ⟨_, hd_neg ⟨hx.1, hx.2.trans_le hs.2⟩ hxS,
        (hd_le ⟨hx.1, hx.2.trans_le hs.2⟩ hxS).1⟩,
    strictAntiOn_Icc_of_deriv_neg_finset S hfR_cont fun x hx hxS ↦
      ⟨_, hd_neg ⟨hs.1.trans_lt hx.1, hx.2⟩ hxS,
        (hd_le ⟨hs.1.trans_lt hx.1, hx.2⟩ hxS).1.congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds hx.1) fun y (hy : s < y) ↦ by simp [fR, hy.ne'])⟩⟩

/-- Diagonal lower bound `\overline{q}(s) ≤ \overline{H}_{m, M}(t, s)` for arbitrary `T > 0`
when `m > 0`, `M ≥ 0`, and `\overline{H}_{m, M} ≥ 0` off `D_t` (with strict inequality off
`(t = s)` and `(t, s) = (T, -T)` whenever `0 < \overline{H}_{m, M}` everywhere on `[-T, T]^2`). -/
theorem qBar_le_reflPieceGreen_of_pos_params {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hm0 : 0 < m) (hM0 : 0 ≤ M)
    (hnn : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, qBar T m M s ≤ reflPieceGreen T m M t s) ∧
      ((∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M t s) →
        ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ≠ t →
          (t = T ∧ s = -T) ∨ qBar T m M s < reflPieceGreen T m M t s) := by
  have hnn_all := reflPieceGreen_ge_of_off_breakSet_general hT hdet hnn
  have hle_all : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      qBar T m M s ≤ reflPieceGreen T m M t s := fun t ht s hs ↦ by
    obtain ⟨hf_anti, hfR_anti, _⟩ := qBar_le_reflPieceGreen_core hT hm hdet hm0 hM0 hnn_all s hs
    rcases le_or_gt t s with hts | hst
    · rw [qBar_eq_reflPieceGreen_diag hT.le]; exact hf_anti ⟨ht.1, hts⟩ ⟨hs.1, le_rfl⟩ hts
    · rcases eq_or_lt_of_le hs.1 with hs_nT | hs_gt
      · have hle := hfR_anti ⟨hst.le, ht.2⟩ ⟨hs.2, le_rfl⟩ ht.2
        dsimp only at hle
        rw [ite_eq_right (by linarith : T ≠ s), ite_eq_right hst.ne', ← hs_nT] at hle
        rw [← hs_nT, ← qBar_period_general hT hdet, qBar_eq_reflPieceGreen_diag hT.le,
          reflPieceGreen_period_snd_Ioc hT hdet ⟨by linarith, le_rfl⟩]
        exact hle
      · have hs_lt : s < T := hst.trans_le ht.2
        have h1 := hf_anti (left_mem_Icc.mpr hs.1) ⟨hs.1, le_rfl⟩ hs.1
        dsimp only at h1; rw [← qBar_eq_reflPieceGreen_diag hT.le] at h1
        have h2 := hfR_anti ⟨hst.le, ht.2⟩ (right_mem_Icc.mpr hs.2) ht.2
        dsimp only at h2
        rw [ite_eq_right hs_lt.ne', ite_eq_right hst.ne',
          reflPieceGreen_period_fst hT.le ⟨hs_gt, hs_lt⟩] at h2
        exact h1.trans h2
  refine ⟨hle_all, fun hpos t ht s hs hst ↦ ?_⟩
  obtain ⟨_, _, hstrict⟩ := qBar_le_reflPieceGreen_core hT hm hdet hm0 hM0 hnn_all s hs
  obtain ⟨hf_s, hfR_s⟩ := hstrict (fun u hu ↦ hpos u hu s hs)
  rcases lt_or_gt_of_ne hst with hst' | hts
  · rcases eq_or_lt_of_le hs.1 with hs_nT | hs_gt
    · rcases eq_or_lt_of_le ht.2 with htT | ht_lt
      · exact Or.inl ⟨htT, hs_nT.symm⟩
      · right
        have hlt := hfR_s ⟨hst'.le, ht.2⟩ ⟨hs.2, le_rfl⟩ ht_lt
        dsimp only at hlt
        rw [ite_eq_right (by linarith : T ≠ s), ite_eq_right hst'.ne', ← hs_nT] at hlt
        rwa [← hs_nT, ← qBar_period_general hT hdet, qBar_eq_reflPieceGreen_diag hT.le,
          reflPieceGreen_period_snd_Ioc hT hdet ⟨by linarith, le_rfl⟩]
    · right
      have hs_lt : s < T := hst'.trans_le ht.2
      have h1 := hf_s (left_mem_Icc.mpr hs.1) ⟨hs.1, le_rfl⟩ hs_gt
      dsimp only at h1; rw [← qBar_eq_reflPieceGreen_diag hT.le] at h1
      have h2 := (hfR_s.antitoneOn) ⟨hst'.le, ht.2⟩ (right_mem_Icc.mpr hs.2) ht.2
      dsimp only at h2
      rw [ite_eq_right hs_lt.ne', ite_eq_right hst'.ne',
        reflPieceGreen_period_fst hT.le ⟨hs_gt, hs_lt⟩] at h2
      exact h1.trans_le h2
  · right; rw [qBar_eq_reflPieceGreen_diag hT.le]
    exact hf_s ⟨ht.1, hts.le⟩ ⟨hs.1, le_rfl⟩ hts

/-! ### 2. Derivatives of `\overline{q}` and Prop L1985–1987 -/

private lemma hasDerivAt_reflGreenUpper_diag {T m s : ℝ} (hsin : Real.sin (m * T) ≠ 0)
    (hs0 : s ≠ 0) :
    HasDerivAt (fun x ↦ reflGreenUpper T m x x)
      (m * (reflGreen T m s (-s) - reflGreen T m (-s) s)) s := by
  rcases lt_or_gt_of_ne hs0 with hsneg | hspos
  · have hd1 : HasDerivAt (fun x ↦ m * (T + 2 * x)) (2 * m) s :=
      ((((hasDerivAt_id s).const_mul 2).const_add T).const_mul m).congr_deriv (by ring)
    have hd := (((Real.hasDerivAt_cos _).comp s hd1).sub_const (Real.sin (m * T))).div_const
      (2 * Real.sin (m * T))
    refine (hd.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hsneg) fun x (hx : x < 0) ↦ by
      rw [reflGreenUpper_def, show x + x = 2 * x by ring, abs_of_nonpos (by linarith),
        show T - -(2 * x) = T + 2 * x by ring, show T - x + x = T by ring]; rfl)).congr_deriv ?_
    rw [reflGreen_of_le (by linarith : s ≤ -s), reflGreen_of_lt (by linarith : s < -s),
      reflGreenUpper_def, reflGreenLower_def, show s + -s = 0 by ring, show -s + s = 0 by ring,
      abs_zero, sub_zero, show T - (-s) + s = T + 2 * s by ring,
      show T + s - (-s) = T + 2 * s by ring]
    field_simp [hsin]; ring
  · have hd1 : HasDerivAt (fun x ↦ m * (T - 2 * x)) (-2 * m) s :=
      ((((hasDerivAt_id s).const_mul 2).const_sub T).const_mul m).congr_deriv (by ring)
    have hd := (((Real.hasDerivAt_cos _).comp s hd1).sub_const (Real.sin (m * T))).div_const
      (2 * Real.sin (m * T))
    refine (hd.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hspos) fun x (hx : 0 < x) ↦ by
      rw [reflGreenUpper_def, show x + x = 2 * x by ring, abs_of_nonneg (by linarith),
        show T - x + x = T by ring]; rfl)).congr_deriv ?_
    rw [reflGreen_of_lt (by linarith : -s < s), reflGreen_of_le (by linarith : -s ≤ s),
      reflGreenLower_def, reflGreenUpper_def, show s + -s = 0 by ring, show -s + s = 0 by ring,
      abs_zero, sub_zero, show T + (-s) - s = T - 2 * s by ring,
      show T - s + (-s) = T - 2 * s by ring]
    field_simp [hsin]; ring

private lemma hasDerivAt_reflGreen_antiDiag {T m s : ℝ} (hsin : Real.sin (m * T) ≠ 0)
    (hs0 : s ≠ 0) :
    HasDerivAt (fun x ↦ reflGreen T m x (-x))
      (-m * (reflGreenUpper T m s s + reflGreenLower T m (-s) (-s))) s := by
  rcases lt_or_gt_of_ne hs0 with hsneg | hspos
  · have hd1 : HasDerivAt (fun x ↦ m * (T + 2 * x)) (2 * m) s :=
      ((((hasDerivAt_id s).const_mul 2).const_add T).const_mul m).congr_deriv (by ring)
    have hd := ((hasDerivAt_const s (Real.cos (m * T))).sub
      ((Real.hasDerivAt_sin _).comp s hd1)).div_const (2 * Real.sin (m * T))
    refine (hd.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hsneg) fun x (hx : x < 0) ↦ by
      rw [reflGreen_of_le (by linarith : x ≤ -x), reflGreenUpper_def, show x + -x = 0 by ring,
        abs_zero, sub_zero, show T - -x + x = T + 2 * x by ring]; rfl)).congr_deriv ?_
    rw [reflGreenUpper_def, reflGreenLower_def, show s + s = 2 * s by ring,
      show -s + -s = -(2 * s) by ring, abs_neg, abs_of_nonpos (by linarith),
      show T - -(2 * s) = T + 2 * s by ring, show T - s + s = T by ring,
      show T + -s - -s = T by ring]
    field_simp [hsin]; ring
  · have hd1 : HasDerivAt (fun x ↦ m * (T - 2 * x)) (-2 * m) s :=
      ((((hasDerivAt_id s).const_mul 2).const_sub T).const_mul m).congr_deriv (by ring)
    have hd := ((hasDerivAt_const s (Real.cos (m * T))).add
      ((Real.hasDerivAt_sin _).comp s hd1)).div_const (2 * Real.sin (m * T))
    refine (hd.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hspos) fun x (hx : 0 < x) ↦ by
      rw [reflGreen_of_lt (by linarith : -x < x), reflGreenLower_def, show x + -x = 0 by ring,
        abs_zero, sub_zero, show T + -x - x = T - 2 * x by ring]; rfl)).congr_deriv ?_
    rw [reflGreenUpper_def, reflGreenLower_def, show s + s = 2 * s by ring,
      show -s + -s = -(2 * s) by ring, abs_neg, abs_of_nonneg (by linarith),
      show T - s + s = T by ring, show T + -s - -s = T by ring]
    field_simp [hsin]; ring

private lemma hasDerivAt_setIntegral_pieceInterval_reflGreen_local {T m s : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (i : PieceIndex T) (hs : s ∈ Ioo (-T) T)
    (hsD : s ∉ reflBreakSet T \ {0}) :
    HasDerivAt (fun x ↦ ∫ r in pieceInterval T i.1, reflGreen T m x r)
      ((if truncZero s = i.1 then (1 : ℝ) else 0) -
        m * ∫ r in pieceInterval T i.1, reflGreen T m (-s) r) s := by
  let F : ℝ → ℝ := fun x ↦ ∫ r in pieceInterval T i.1, reflGreen T m x r
  let χ : ℝ → ℝ := (pieceInterval T i.1).indicator (fun _ ↦ (1 : ℝ))
  let g : ℝ → ℝ := fun u ↦ χ u - m * F (-u)
  have hF_eq : ∀ x, F x = ∫ r in (-T)..T, reflGreen T m x r * χ r := fun x ↦ by
    rw [Icc_integral_eq' hT.le, show (fun r ↦ reflGreen T m x r * χ r) =
        (pieceInterval T i.1).indicator (reflGreen T m x) from by
      ext r; by_cases hr : r ∈ pieceInterval T i.1 <;> simp [χ, hr],
      setIntegral_indicator (measurableSet_pieceInterval T i.1),
      inter_eq_right.mpr (pieceInterval_subset_Icc T i.1)]
  have hχ_int : IntegrableOn χ (Icc (-T) T) :=
    (integrableOn_const measure_Icc_lt_top.ne).indicator (measurableSet_pieceInterval T i.1)
  have hsol : IsReflSolution T m χ F := by
    simpa only [← hF_eq] using isReflSolution_integral hT hm hχ_int
  have hF_cont : Continuous F := continuous_setIntegral_pieceInterval_reflGreen_local' T m i
  have hg_int : IntegrableOn g (Icc (-T) T) :=
    hχ_int.sub (continuous_const.mul (hF_cont.comp continuous_neg)).continuousOn.integrableOn_Icc
  have hF_intEq : ∀ x ∈ Icc (-T) T, F x = F (-T) + ∫ u in (-T)..x, g u :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (by linarith : -T ≤ T) hg_int).mp ⟨hsol.1, hsol.2.1⟩
  have hs_cc := Ioo_subset_Icc_self hs
  have hg_eq : g =ᶠ[𝓝 s] fun u ↦ (if truncZero s = i.1 then 1 else 0) - m * F (-u) := by
    filter_upwards [truncZero_eventuallyEq_const
      ((not_mem_reflBreakSet_sdiff_zero_iff_local' hs_cc).mp hsD),
      Ioo_mem_nhds hs.1 hs.2] with u hu huIoo
    have hm' : u ∈ pieceInterval T i.1 ↔ truncZero s = i.1 := by
      simp [mem_pieceInterval, Ioo_subset_Icc_self huIoo, hu]
    by_cases h : truncZero s = i.1 <;> simp [g, χ, h, hm'.mpr, hm'.not.mpr]
  have hd_int := @intervalIntegral.integral_hasDerivWithinAt_right ℝ _ _ _ g (-T) s
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_cc.1).mpr
      (hg_int.mono_set (Icc_subset_Icc_right hs_cc.2)))
    (Icc (-T) T) (Icc (-T) T) (@intervalIntegral.FTCFilter.nhdsIcc s (-T) T ⟨hs_cc⟩)
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hg_int.aestronglyMeasurable
      self_mem_nhdsWithin) ((continuous_const.sub (continuous_const.mul
      (hF_cont.comp continuous_neg))).continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (nhdsWithin_le_nhds hg_eq) (hg_eq.self_of_nhds))
  have hd_s : HasDerivWithinAt F ((if truncZero s = i.1 then (1 : ℝ) else 0) -
      m * ∫ r in pieceInterval T i.1, reflGreen T m (-s) r) (Icc (-T) T) s := by
    refine ((hd_int.const_add (F (-T))).congr hF_intEq (hF_intEq s hs_cc)).congr_deriv ?_
    have hm' : s ∈ pieceInterval T i.1 ↔ truncZero s = i.1 := by simp [mem_pieceInterval, hs_cc]
    by_cases h : truncZero s = i.1 <;> simp [g, χ, F, h, hm'.mpr, hm'.not.mpr]
  exact hd_s.hasDerivAt (Icc_mem_nhds hs.1 hs.2)

private lemma tail_apply_index_eq {T m M : ℝ} (hT : 0 ≤ T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (s₀ s : ℝ)
    (hs₀ : s₀ ∈ Icc (-T) T) :
    M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
        reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          (if truncZero s₀ = i.1 then (1 : ℝ) else 0) =
      M * reflPieceGreen T m M (truncZero s₀) s := by
  let l : PieceIndex T := ⟨truncZero s₀, truncZero_mem_Icc hs₀⟩
  rw [reflPieceGreen_def, combinedKernel_apply_index hT hdet l s]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single l (fun i _ hne ↦ by
    simp [show truncZero s₀ ≠ i.1 from fun h ↦ hne (Subtype.ext h.symm)])
    (fun h ↦ absurd (Finset.mem_univ l) h)]; simp [l, mul_comm]

/-- First derivative of `\overline{q}` on `(-T, T) \ D` for arbitrary `T > 0`:
`\overline{q}'(s) = m * \overline{H}_{m, M}(s, -s) - m * \overline{H}_{m, M}(-s, s)
- M * \overline{H}_{m, M}([s], s)`. -/
theorem hasDerivAt_qBar_general {T m M s : ℝ} (hT : 0 < T) (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hs : s ∈ Ioo (-T) T) (hsD : s ∉ reflBreakSet T) :
    HasDerivAt (qBar T m M)
      (m * reflPieceGreen T m M s (-s) - m * reflPieceGreen T m M (-s) s -
        M * reflPieceGreen T m M (truncZero s) s) s := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hs0 := ne_zero_of_not_mem_reflBreakSet' hT.le hsD
  have hsD' : s ∉ reflBreakSet T \ {0} := fun h ↦ hsD h.1
  have hhead := hasDerivAt_reflGreenUpper_diag (T := T) (m := m) hsin hs0
  have htail : HasDerivAt (fun x ↦ M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      reflGreen T m j.1 x * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m x r)
      (M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
        ((m * reflGreen T m j.1 (-s)) * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            (∫ r in pieceInterval T i.1, reflGreen T m s r) +
          (reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j) *
            ((if truncZero s = i.1 then (1 : ℝ) else 0) -
              m * ∫ r in pieceInterval T i.1, reflGreen T m (-s) r))) s :=
    HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_reflGreen_snd (T := T) (m := m) (fun h ↦ hsD ⟨j, h⟩)
        (fun h ↦ hsD ⟨pieceIndexNeg T j,
          by rw [pieceIndexNeg_apply_val, Int.cast_neg, ← h]⟩)).mul_const
          ((pieceMatrix T M (reflGreen T m))⁻¹ i j)).fun_mul
        (hasDerivAt_setIntegral_pieceInterval_reflGreen_local hT hm i hs hsD'))
  refine ((hhead.fun_sub htail).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    rw [qBar_eq_reflPieceGreen_diag hT.le, reflPieceGreen_eq_sum_pieceInterval hT.le,
      reflGreen_of_le le_rfl])).congr_deriv ?_
  have hpiece := tail_apply_index_eq (T := T) (m := m) (M := M) hT.le hdet s s
    (Ioo_subset_Icc_self hs)
  have hsplit : M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
        ((m * reflGreen T m j.1 (-s)) * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            (∫ r in pieceInterval T i.1, reflGreen T m s r) +
          (reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j) *
            ((if truncZero s = i.1 then (1 : ℝ) else 0) -
              m * ∫ r in pieceInterval T i.1, reflGreen T m (-s) r)) =
      m * (M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
          reflGreen T m j.1 (-s) * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m s r) +
        M * reflPieceGreen T m M (truncZero s) s -
        m * (M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
          reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m (-s) r) := by
    rw [← hpiece]
    simp_rw [Finset.mul_sum]; simp_rw [mul_add, mul_sub]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← add_sub_assoc]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [reflPieceGreen_eq_sum_pieceInterval hT.le m M s (-s),
    reflPieceGreen_eq_sum_pieceInterval hT.le m M (-s) s, hsplit]
  ring

private lemma hasDerivAt_reflPieceGreen_antiDiag {T m M s : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hs : s ∈ Ioo (-T) T) (hsD : s ∉ reflBreakSet T) :
    HasDerivAt (fun x ↦ reflPieceGreen T m M x (-x))
      (-m * (qBar T m M s + reflPieceGreenLowerAt T m M (-s)) -
        M * reflPieceGreen T m M (truncZero s) (-s)) s := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hs0 := ne_zero_of_not_mem_reflBreakSet' hT.le hsD
  have hsD' : s ∉ reflBreakSet T \ {0} := fun h ↦ hsD h.1
  have hnsD : -s ∉ reflBreakSet T := neg_mem_reflBreakSet_iff_local'.not.mpr hsD
  have hhead := hasDerivAt_reflGreen_antiDiag (T := T) (m := m) hsin hs0
  have htail : HasDerivAt (fun x ↦ M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      reflGreen T m j.1 (-x) * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m x r)
      (M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
        ((-m * reflGreen T m j.1 s) * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            (∫ r in pieceInterval T i.1, reflGreen T m s r) +
          (reflGreen T m j.1 (-s) * (pieceMatrix T M (reflGreen T m))⁻¹ i j) *
            ((if truncZero s = i.1 then (1 : ℝ) else 0) -
              m * ∫ r in pieceInterval T i.1, reflGreen T m (-s) r))) s := by
    refine HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_)
    have hj_neg : HasDerivAt (fun x ↦ reflGreen T m j.1 (-x)) (-m * reflGreen T m j.1 s) s :=
      ((((hasDerivAt_reflGreen_snd (T := T) (m := m) (fun h ↦ hnsD ⟨j, h⟩)
        (fun h ↦ hnsD ⟨pieceIndexNeg T j,
          by rw [pieceIndexNeg_apply_val, Int.cast_neg, ← h]⟩)).comp s
        (hasDerivAt_neg s)).congr_deriv
        (show m * reflGreen T m j.1 (-(-s)) * -1 = -m * reflGreen T m j.1 s by
          simp only [neg_neg]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    exact (hj_neg.mul_const ((pieceMatrix T M (reflGreen T m))⁻¹ i j)).fun_mul
      (hasDerivAt_setIntegral_pieceInterval_reflGreen_local hT hm i hs hsD')
  refine ((hhead.fun_sub htail).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    rw [reflPieceGreen_eq_sum_pieceInterval hT.le])).congr_deriv ?_
  have hpiece := tail_apply_index_eq (T := T) (m := m) (M := M) hT.le hdet s (-s)
    (Ioo_subset_Icc_self hs)
  have hsplit : M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
        ((-m * reflGreen T m j.1 s) * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            (∫ r in pieceInterval T i.1, reflGreen T m s r) +
          (reflGreen T m j.1 (-s) * (pieceMatrix T M (reflGreen T m))⁻¹ i j) *
            ((if truncZero s = i.1 then (1 : ℝ) else 0) -
              m * ∫ r in pieceInterval T i.1, reflGreen T m (-s) r)) =
      -m * (M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
          reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m s r) +
        M * reflPieceGreen T m M (truncZero s) (-s) -
        m * (M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
          reflGreen T m j.1 (-s) * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m (-s) r) := by
    rw [← hpiece]
    simp_rw [Finset.mul_sum]; simp_rw [mul_add, mul_sub]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← add_sub_assoc]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [qBar_def, reflPieceGreenUpperAt_def, reflPieceGreenLowerAt_def, hsplit]
  ring

/-- Exact second derivative of `\overline{q}` on `(-T, T) \ D` for arbitrary `T > 0`:
`\overline{q}''(s) = -2 m^2 (\overline{q}(s) + \overline{H}_{m, M}((-s)^+, -s))
- m M (\overline{H}_{m, M}(-[s], s) + 2 \overline{H}_{m, M}([s], -s))`. -/
theorem hasDerivAt_deriv_qBar_general {T m M s : ℝ} (hT : 0 < T) (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hs : s ∈ Ioo (-T) T) (hsD : s ∉ reflBreakSet T) :
    HasDerivAt (deriv (qBar T m M))
      (-2 * m ^ 2 * (qBar T m M s + reflPieceGreenLowerAt T m M (-s)) -
        m * M * (reflPieceGreen T m M (-truncZero s) s +
          2 * reflPieceGreen T m M (truncZero s) (-s))) s := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hns : -s ∈ Ioo (-T) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hnsD : -s ∉ reflBreakSet T := neg_mem_reflBreakSet_iff_local'.not.mpr hsD
  have hd1 := hasDerivAt_reflPieceGreen_antiDiag hT hm hdet hs hsD
  have hd2 : HasDerivAt (fun x ↦ reflPieceGreen T m M (-x) x)
      ((-m * (qBar T m M (-s) + reflPieceGreenLowerAt T m M (-(-s))) -
        M * reflPieceGreen T m M (truncZero (-s)) (-(-s))) * -1) s :=
    ((hasDerivAt_reflPieceGreen_antiDiag hT hm hdet hns hnsD).comp s
      (hasDerivAt_neg s)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  have hnotD : ∀ k : ℤ, k ≠ 0 → s ≠ (k : ℝ) :=
    (not_mem_reflBreakSet_sdiff_zero_iff_local' (Ioo_subset_Icc_self hs)).mp (fun h ↦ hsD h.1)
  have htr_const : (fun x ↦ reflPieceGreen T m M (truncZero x) x) =ᶠ[𝓝 s]
      fun x ↦ reflPieceGreen T m M (truncZero s) x := by
    filter_upwards [truncZero_eventuallyEq_const hnotD] with x hx; rw [hx]
  have hsD_tr : s ∉ reflBreakSetAt T (truncZero s) := by
    rw [mem_reflBreakSetAt]; rintro (h | h | h)
    · exact hsD h
    · exact hsD ⟨⟨truncZero s, truncZero_mem_Icc (Ioo_subset_Icc_self hs)⟩, h⟩
    · exact hsD ⟨pieceIndexNeg T ⟨truncZero s, truncZero_mem_Icc (Ioo_subset_Icc_self hs)⟩,
        by rw [pieceIndexNeg_apply_val, Int.cast_neg, ← h]⟩
  have hd3 := (hasDerivAt_reflPieceGreen_snd (T := T) (m := m) (M := M) (t := truncZero s)
    hT.le hsD_tr).congr_of_eventuallyEq htr_const
  have hsum := ((hd1.const_mul m).fun_sub (hd2.const_mul m)).fun_sub (hd3.const_mul M)
  have hOpen : Ioo (-T) T \ reflBreakSet T ∈ 𝓝 s :=
    (isOpen_Ioo.sdiff (finite_reflBreakSet_local' T).isClosed).mem_nhds ⟨hs, hsD⟩
  have hderiv_ev : deriv (qBar T m M) =ᶠ[𝓝 s] fun x ↦
      m * reflPieceGreen T m M x (-x) - m * reflPieceGreen T m M (-x) x -
        M * reflPieceGreen T m M (truncZero x) x := by
    filter_upwards [hOpen] with x hx
    exact (hasDerivAt_qBar_general hT hm hdet hx.1 hx.2).deriv
  refine (hsum.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
  have hswap_sum : qBar T m M (-s) + reflPieceGreenLowerAt T m M s =
      qBar T m M s + reflPieceGreenLowerAt T m M (-s) := by
    simp only [qBar_def]
    linarith [reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt (T := T) (m := m) (M := M) hsin s,
      reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt (T := T) (m := m) (M := M) hsin (-s)]
  simp only [neg_neg, truncZero_neg, Int.cast_neg] at hswap_sum ⊢
  linear_combination -m ^ 2 * hswap_sum

/-- Strict negativity of `\overline{q}''(s)` on `(-T, T) \ D` when `m > 0`, `M ≥ 0`, and
`\overline{H}_{m, M} ≥ 0` off `D_t`. -/
theorem qBar_secondDeriv_neg_of_nonneg_params {T m M s : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hm0 : 0 < m) (hM0 : 0 ≤ M)
    (hnn : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s)
    (hs : s ∈ Ioo (-T) T) (hsD : s ∉ reflBreakSet T) :
    deriv (deriv (qBar T m M)) s < 0 := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hnn_all := reflPieceGreen_ge_of_off_breakSet_general hT hdet hnn
  rw [(hasDerivAt_deriv_qBar_general hT hm hdet hs hsD).deriv]
  have hns_cc := neg_mem_Icc' (Ioo_subset_Icc_self hs)
  have hs_cc := Ioo_subset_Icc_self hs
  have hq_nn : 0 ≤ qBar T m M s := by
    rw [qBar_eq_reflPieceGreen_diag hT.le]; exact hnn_all s hs_cc s hs_cc
  have hns_nn : 0 ≤ qBar T m M (-s) := by
    rw [qBar_eq_reflPieceGreen_diag hT.le]; exact hnn_all (-s) hns_cc (-s) hns_cc
  have hL_ge : 1 ≤ reflPieceGreenLowerAt T m M (-s) := by
    rw [qBar_def] at hns_nn
    linarith [reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt (T := T) (m := m) (M := M) hsin (-s)]
  have htr_cc : ((truncZero s : ℤ) : ℝ) ∈ Icc (-T) T :=
    pieceIndex_coe_mem_Icc ⟨truncZero s, truncZero_mem_Icc hs_cc⟩
  have hsum1 : 1 ≤ qBar T m M s + reflPieceGreenLowerAt T m M (-s) := by linarith
  have hsum2 : 0 ≤ reflPieceGreen T m M (-(truncZero s : ℝ)) s +
      2 * reflPieceGreen T m M (truncZero s) (-s) := by
    have h1 := hnn_all (-(truncZero s : ℝ)) (neg_mem_Icc' htr_cc) s hs_cc
    have h2 := hnn_all (truncZero s) htr_cc (-s) hns_cc
    linarith
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm0.ne'
  have hmM : 0 ≤ m * M := mul_nonneg hm0.le hM0
  nlinarith

private lemma strictConcaveOn_min_lt_general {a b s : ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Icc a b) f) (hs : s ∈ Ioo a b) : min (f a) (f b) < f s := by
  have hab : 0 < b - a := sub_pos.mpr (hs.1.trans hs.2)
  have hsc := hf.2 (left_mem_Icc.mpr (hs.1.trans hs.2).le)
    (right_mem_Icc.mpr (hs.1.trans hs.2).le) (hs.1.trans hs.2).ne
    (div_pos (sub_pos.mpr hs.2) hab) (div_pos (sub_pos.mpr hs.1) hab)
    (by field_simp [hab.ne']; ring)
  rw [show ((b - s) / (b - a)) • a + ((s - a) / (b - a)) • b = s by
      simp only [smul_eq_mul]; field_simp [hab.ne']; ring, smul_eq_mul, smul_eq_mul] at hsc
  have hmin : min (f a) (f b) =
      ((b - s) / (b - a)) * min (f a) (f b) + ((s - a) / (b - a)) * min (f a) (f b) := by
    rw [← add_mul, show (b - s) / (b - a) + (s - a) / (b - a) = 1 by field_simp [hab.ne']; ring,
      one_mul]
  linarith [mul_le_mul_of_nonneg_left (min_le_left (f a) (f b))
      (div_nonneg (sub_nonneg.mpr hs.2.le) hab.le),
    mul_le_mul_of_nonneg_left (min_le_right (f a) (f b))
      (div_nonneg (sub_nonneg.mpr hs.1.le) hab.le)]

/-- Candidate minimum characterization for `m > 0`, `M ≥ 0`, and `\overline{H}_{m, M} ≥ 0` off
`D_t`: every value `\overline{H}_{m, M}(t, s)` on `[-T, T]^2` is bounded below by the finite
candidate minimum over `\overline{q}(T)`, `\overline{q}(n^+)`, and `\overline{q}(n^-)`
(`n ∈ ℤ ∩ [-T, T]`), with strict inequality whenever `s ∈ (-T, T) \ D`. Furthermore, when
`0 < \overline{H}_{m, M}` everywhere on `[-T, T]^2`, the candidate minimum can only be attained at
`s ∈ D ∪ {-T, T}` with `t = s` or `(t, s) = (T, -T)`. -/
theorem reflPieceGreen_min_candidates_of_pos_params {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hm0 : 0 < m) (hM0 : 0 ≤ M)
    (hnn : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s) :
    let cands : Finset ℝ := insert (qBar T m M T)
      (Finset.image (fun n : PieceIndex T ↦ qBar T m M n.1) Finset.univ ∪
        Finset.image (qBarBreakLeft T m M) Finset.univ)
    have hne : cands.Nonempty := ⟨qBar T m M T, Finset.mem_insert_self _ _⟩
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, cands.min' hne ≤ reflPieceGreen T m M t s) ∧
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∈ Ioo (-T) T \ reflBreakSet T →
      cands.min' hne < reflPieceGreen T m M t s) ∧
    ((∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M t s) →
      ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
        reflPieceGreen T m M t s = cands.min' hne →
        (s ∈ reflBreakSet T ∨ s = -T ∨ s = T) ∧ (t = s ∨ (t = T ∧ s = -T))) := by
  intro cands hne
  obtain ⟨hq_le, hq_lt⟩ := qBar_le_reflPieceGreen_of_pos_params hT hm hdet hm0 hM0 hnn
  have hper := qBar_period_general hT hdet
  have hq_min_oo : ∀ s ∈ Ioo (-T) T \ reflBreakSet T, cands.min' hne < qBar T m M s := by
    intro s ⟨hs_oo, hsD⟩
    let pts : Finset ℝ := insert (-T) (insert T
      (Finset.image (fun n : PieceIndex T ↦ (n.1 : ℝ)) Finset.univ))
    let loPts := pts.filter (· < s)
    let hiPts := pts.filter (s < ·)
    have hlo : loPts.Nonempty := ⟨-T, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hs_oo.1⟩⟩
    have hhi : hiPts.Nonempty := ⟨T, Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hs_oo.2⟩⟩
    let a := loPts.max' hlo
    let b := hiPts.min' hhi
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem loPts hlo)
    have hb_mem := Finset.mem_filter.mp (Finset.min'_mem hiPts hhi)
    have has : a < s := ha_mem.2
    have hsb : s < b := hb_mem.2
    have hab : a < b := has.trans hsb
    have hno_pts : ∀ x ∈ pts, x ∉ Ioo a b := fun x hx hxo ↦ by
      rcases lt_trichotomy x s with hxs | rfl | hsx
      · exact (Finset.le_max' loPts x (Finset.mem_filter.mpr ⟨hx, hxs⟩)).not_gt hxo.1
      · exact hsD (by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact absurd hs_oo.1 (lt_irrefl _)
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact absurd hs_oo.2 (lt_irrefl _)
            · rcases Finset.mem_image.mp hx2 with ⟨n, _, rfl⟩; exact ⟨n, rfl⟩)
      · exact (Finset.min'_le hiPts x (Finset.mem_filter.mpr ⟨hx, hsx⟩)).not_gt hxo.2
    have hIoo_sub : ∀ x ∈ Ioo a b, x ∈ Ioo (-T) T ∧ x ∉ reflBreakSet T := fun x hx ↦ by
      have ha_ge : -T ≤ a := Finset.le_max' loPts (-T)
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hs_oo.1⟩)
      have hb_le : b ≤ T := Finset.min'_le hiPts T
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hs_oo.2⟩)
      refine ⟨⟨ha_ge.trans_lt hx.1, hx.2.trans_le hb_le⟩, fun ⟨n, hn⟩ ↦ ?_⟩
      exact hno_pts n.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩))) (hn ▸ hx)
    let g : ℝ → ℝ := fun x ↦ if x = b then qBarLeftLimit T m M b else qBar T m M x
    have hg_eq : ∀ x ∈ Ioo a b, g x = qBar T m M x := fun x hx ↦ ite_eq_right hx.2.ne
    have hg_cont : ContinuousOn g (Icc a b) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · have hIcc_ins : Icc a b = insert a (Ioc a b) := (Set.insert_left_Ioc hab.le).symm
        rw [ContinuousWithinAt, hIcc_ins, nhdsWithin_insert, tendsto_sup]
        refine ⟨tendsto_pure_nhds g a, ?_⟩
        have hlim : Tendsto g (𝓝[Ioc a b] a) (𝓝 (qBar T m M a)) :=
          ((tendsto_qBar_right hT.le m M a).mono_left
            (nhdsWithin_mono a (Ioc_subset_Ioi_self : Ioc a b ⊆ Ioi a))).congr' ?_
        · simpa only [g, ite_eq_right hab.ne] using hlim
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab), self_mem_nhdsWithin] with
            y hy1 hy2
          exact (hg_eq y ⟨hy2.1, hy1⟩).symm
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · have hIcc_ins : Icc a b = insert b (Ico a b) := (Set.insert_right_Ico hab.le).symm
          rw [ContinuousWithinAt, hIcc_ins, nhdsWithin_insert, tendsto_sup]
          refine ⟨tendsto_pure_nhds g b, ?_⟩
          have hlim : Tendsto g (𝓝[Ico a b] b) (𝓝 (qBarLeftLimit T m M b)) :=
            ((tendsto_qBar_left hT.le m M b).mono_left
              (nhdsWithin_mono b (Ico_subset_Iio_self : Ico a b ⊆ Iio b))).congr' ?_
          · simpa only [g, ↓reduceIte] using hlim
          · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with
              y hy1 hy2
            exact (hg_eq y ⟨hy1, hy2.2⟩).symm
        · have hx' := hIoo_sub x ⟨hax, hxb⟩
          have hd := hasDerivAt_qBar_general hT hm hdet hx'.1 hx'.2
          have hev : g =ᶠ[𝓝 x] qBar T m M :=
            Eventually.mono (Ioo_mem_nhds hax hxb) fun y hy ↦ hg_eq y hy
          exact (hd.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
    have hsc : StrictConcaveOn ℝ (Icc a b) g := by
      refine strictConcaveOn_of_deriv2_neg (convex_Icc a b) hg_cont fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx' := hIoo_sub x hx
      have hev : deriv g =ᶠ[𝓝 x] deriv (qBar T m M) :=
        Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
          Filter.EventuallyEq.deriv_eq
            (Eventually.mono (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ hg_eq z hz)
      rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq]
      exact qBar_secondDeriv_neg_of_nonneg_params hT hm hdet hm0 hM0 hnn hx'.1 hx'.2
    have hga_mem : g a ∈ cands := by
      dsimp only [g]
      rw [ite_eq_right hab.ne]
      dsimp only [a]
      rcases Finset.mem_insert.mp ha_mem.1 with h1 | h1
      · rw [h1, ← hper]; exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exfalso
          have hTb : T < b := h2 ▸ hab
          exact (not_lt.mpr (Finset.min'_le hiPts T
            (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              hs_oo.2⟩))) hTb
        · rcases Finset.mem_image.mp h2 with ⟨n, _, hn⟩
          rw [← hn]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩))
    have hgb_mem : g b ∈ cands := by
      simp only [g, ↓reduceIte]
      dsimp only [b]
      rcases Finset.mem_insert.mp hb_mem.1 with h1 | h1
      · exfalso
        have hanT : a < -T := h1 ▸ hab
        exact (not_lt.mpr (Finset.le_max' loPts (-T)
          (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hs_oo.1⟩))) hanT
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · rw [h2]
          by_cases hTD : T ∈ reflBreakSet T
          · rcases hTD with ⟨n, hn⟩
            have hn_eq : (n.1 : ℝ) = T := hn.symm
            have hnot_oo : (n.1 : ℝ) ∉ Ioo (-T) T := fun h ↦ by linarith [h.2]
            rw [show qBarLeftLimit T m M T = qBarBreakLeft T m M n by
                rw [qBarBreakLeft_def, hn_eq],
              qBarBreakLeft_eq_self_of_not_Ioo hdet hnot_oo, hn_eq]
            exact Finset.mem_insert_self _ _
          · rw [qBarLeftLimit_eq_self_of_not_mem m M hTD]; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_image.mp h2 with ⟨n, _, hn⟩
          rw [← hn, ← qBarBreakLeft_def]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩))
    have hlt := strictConcaveOn_min_lt_general hsc ⟨has, hsb⟩
    rw [hg_eq s ⟨has, hsb⟩] at hlt
    exact (le_min (Finset.min'_le cands (g a) hga_mem)
      (Finset.min'_le cands (g b) hgb_mem)).trans_lt hlt
  have h1 : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      cands.min' hne ≤ reflPieceGreen T m M t s := fun t ht s hs ↦ by
    refine le_trans ?_ (hq_le t ht s hs)
    by_cases hsD : s ∈ reflBreakSet T
    · rcases hsD with ⟨n, hn⟩
      rw [hn]
      exact Finset.min'_le cands _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩)))
    · rcases eq_or_lt_of_le hs.1 with hs_nT | hgt
      · rw [← hs_nT, ← hper]; exact Finset.min'_le cands _ (Finset.mem_insert_self _ _)
      · rcases eq_or_lt_of_le hs.2 with hs_T | hlt
        · rw [hs_T]; exact Finset.min'_le cands _ (Finset.mem_insert_self _ _)
        · exact (hq_min_oo s ⟨⟨hgt, hlt⟩, hsD⟩).le
  have h2 : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∈ Ioo (-T) T \ reflBreakSet T →
      cands.min' hne < reflPieceGreen T m M t s := fun t ht s hs hmem ↦
    (hq_min_oo s hmem).trans_le (hq_le t ht s hs)
  refine ⟨h1, h2, fun hpos t ht s hs heq ↦ ⟨?_, ?_⟩⟩
  · by_contra hnot; push Not at hnot
    have hmem : s ∈ Ioo (-T) T \ reflBreakSet T :=
      ⟨⟨hs.1.lt_of_ne' hnot.2.1, hs.2.lt_of_ne hnot.2.2⟩, hnot.1⟩
    exact (h2 t ht s hs hmem).ne heq.symm
  · by_contra hnot; push Not at hnot
    have hst : s ≠ t := fun h ↦ hnot.1 h.symm
    rcases hq_lt hpos t ht s hs hst with hTT | hlt
    · exact hnot.2 hTT.1 hTT.2
    · have hc := (h1 s hs s hs).trans_eq (qBar_eq_reflPieceGreen_diag hT.le m M s).symm
      linarith

end

end Papers.arxiv_2501_11652
