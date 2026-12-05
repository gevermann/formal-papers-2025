module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.FullSpaceCompactness

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2501_18428.WeakL1Compactness

/-!
# Proposition 1 (`P_k, M_ℓ → ∞`) and Full-Space Limit PDE

This module formalizes Section 2.3 and Appendix B (Proposition 1, `\label{prop.PMinfty}`) of
`arXiv:2501.18428` under standard Lean axioms (see `GlobalLlogLRefutation.lean` for the
companion refutation of the global `v ∈ C(0, T; L log L(ℝ))` claim on nonconstant `(H1)` data):

1. `continuous_nonlocalConv`: global continuity of `(x, t) ↦ (K ⋆ v(·, t))(x)` when
   `K ∈ L¹(ℝ)`, `v` is continuous, and `v` is bounded.
2. `prop_PMinfty_of_periodic_family` and `prop_PMinfty`: two-stage limit (`ℓ → ∞` via
   `periodic_fejer_limit_step`, then `k → ∞` via Arzelà–Ascoli Cantor diagonalization and
   weak-`L¹` compactness on `ℝ`), extracting a continuous nondecreasing distributional transport and
   eikonal solution `(v, vx)` with `v ∈ L^∞(ℝ × (0, T))`, local `C([0, T]; L log L([-R, R]))`
   continuity for every `R : ℝ`, global logarithmic modulus of continuity, and
   `vx ∈ L^∞(0, T; L log L(ℝ))` with `vx ≥ 0` a.e.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Section 2.3, Proposition 1 (`\label{prop.PMinfty}`, `main.tex` lines 411–417) and Appendix B
  (`\label{app.proofPMinfty}`, `main.tex` lines 1443–1521): `prop_PMinfty_of_periodic_family`,
  `prop_PMinfty`.

## Formalization notes

* `main.tex` line 414 claims `v ∈ C(0, T; L log L(ℝ))`, which is false whenever `v₀(x)` has a
  nonzero limit as `x → +∞` (such as Section 6's `v₀(x) = (2 / π) arctan(x) + 1`); see
  `GlobalLlogLRefutation.lean`. The sharp repaired conclusion proven in `prop_PMinfty` is
  `v ∈ L^∞(ℝ × (0, T)) ∩ C(ℝ × [0, T])` and `∀ R : ℝ, t ↦ v(·, t) ∈ C([0, T]; L log L([-R, R]))`,
  together with `∂_x v ∈ L^∞(0, T; L log L(ℝ))`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### 1. Continuity of the Full-Space Nonlocal Velocity -/

/-- Global continuity of `(x, t) ↦ nonlocalConv K (fun z ↦ v (z, t)) x` when `K ∈ L¹(ℝ)`, `v` is
continuous on `ℝ × ℝ`, and `|v (x, t)| ≤ α`. -/
theorem continuous_nonlocalConv {K : ℝ → ℝ} (hK : Integrable K volume) {v : ℝ × ℝ → ℝ}
    (hv_cont : Continuous v) {α : ℝ} (hv_linf : ∀ x t, |v (x, t)| ≤ α) :
    Continuous (fun p : ℝ × ℝ ↦ nonlocalConv K (fun z ↦ v (z, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ nonlocalConv K (fun z ↦ v (z, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ ∫ z : ℝ, K z * v (p.1 - z, p.2) := by
    ext p
    rw [nonlocalConv_def,
      ← integral_sub_left_eq_self (fun z ↦ K (p.1 - z) * v (z, p.2)) volume p.1]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring_nf)
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (F := fun (p : ℝ × ℝ) (z : ℝ) ↦ K z * v (p.1 - z, p.2))
    (bound := fun z ↦ |K z| * max α 0)
    (fun p ↦ hK.aestronglyMeasurable.mul
      ((hv_cont.comp ((continuous_const.sub continuous_id).prodMk
        continuous_const : Continuous fun z : ℝ ↦ (p.1 - z, p.2))).aestronglyMeasurable))
    (fun p ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hv_linf _ _).trans (le_max_left _ _)) (abs_nonneg _))
    (hK.abs.mul_const (max α 0))
    (Eventually.of_forall fun z ↦ continuous_const.mul
      (hv_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))

/-! ### 2. Test-Function Support Extraction, Periodic Lifting, and Uniform Box Limits -/

private lemma compact_test_bounds {T : ℝ} (hT : 0 < T) {φ : ℝ × ℝ → ℝ}
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ univ ×ˢ Ioo 0 T) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ δ : ℝ, 0 < δ ∧ δ < T / 2 ∧
      ∀ x t, (x, t) ∈ tsupport φ → |x| ≤ R ∧ t ∈ Icc δ (T - δ) := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).1
    (hsupp.isCompact.image continuous_fst).isBounded
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hRx : ∀ x t, (x, t) ∈ tsupport φ → |x| ≤ R := fun x t hp ↦ by
    have hmem := hR₀ ⟨(x, t), hp, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  let S : Set ℝ := Prod.snd '' tsupport φ
  have hS_comp : IsCompact S := hsupp.isCompact.image continuous_snd
  have hS_sub : S ⊆ Ioo 0 T := by
    rintro t ⟨⟨x, t'⟩, hp, rfl⟩
    exact (hsub hp).2
  by_cases hne : S.Nonempty
  · obtain ⟨tMin, htMin_mem, htMin_le⟩ := hS_comp.exists_isMinOn hne continuousOn_id
    obtain ⟨tMax, htMax_mem, htMax_ge⟩ := hS_comp.exists_isMaxOn hne continuousOn_id
    have htMin_ioo : tMin ∈ Ioo 0 T := hS_sub htMin_mem
    have htMax_ioo : tMax ∈ Ioo 0 T := hS_sub htMax_mem
    let δ : ℝ := min (tMin / 2) ((T - tMax) / 2)
    have hδ0 : 0 < δ := lt_min (by linarith [htMin_ioo.1]) (by linarith [htMax_ioo.2])
    have hδT : δ < T / 2 := (min_le_left _ _).trans_lt (by linarith [htMin_ioo.2])
    refine ⟨R, hR_nn, δ, hδ0, hδT, fun x t hp ↦ ⟨hRx x t hp, ?_, ?_⟩⟩
    · have h1 : tMin ≤ t := htMin_le ⟨(x, t), hp, rfl⟩
      have h2 : δ ≤ tMin / 2 := min_le_left _ _
      linarith [htMin_ioo.1]
    · have h1 : t ≤ tMax := htMax_ge ⟨(x, t), hp, rfl⟩
      have h2 : δ ≤ (T - tMax) / 2 := min_le_right _ _
      linarith [htMax_ioo.2]
  · refine ⟨R, hR_nn, T / 4, by linarith, by linarith, fun x t hp ↦ ?_⟩
    exfalso; exact hne ⟨t, ⟨(x, t), hp, rfl⟩⟩

private lemma deriv_fst_eq_zero_of_notMem_tsupport {φ : ℝ × ℝ → ℝ} {x t : ℝ}
    (hx : (x, t) ∉ tsupport φ) : deriv (fun y ↦ φ (y, t)) x = 0 := by
  have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport (f := φ)).isOpen_compl
  have hnhds : (tsupport φ)ᶜ ∈ 𝓝 (x, t) := hopen.mem_nhds hx
  have hev : (fun y ↦ φ (y, t)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (y, t)) x :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hcont.preimage_mem_nhds hnhds] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.deriv_eq, deriv_const']

private lemma deriv_snd_eq_zero_of_notMem_tsupport {φ : ℝ × ℝ → ℝ} {x t : ℝ}
    (hx : (x, t) ∉ tsupport φ) : deriv (fun s ↦ φ (x, s)) t = 0 := by
  have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport (f := φ)).isOpen_compl
  have hnhds : (tsupport φ)ᶜ ∈ 𝓝 (x, t) := hopen.mem_nhds hx
  have hev : (fun s ↦ φ (x, s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (x, s)) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hcont.preimage_mem_nhds hnhds] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  rw [hev.deriv_eq, deriv_const']

private lemma contDiff_periodicLift_test {R P T δ : ℝ} (hRP : R + 1 ≤ P)
    (hR_nn : 0 ≤ R) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hbound : ∀ x t, (x, t) ∈ tsupport φ → |x| ≤ R ∧ t ∈ Icc δ (T - δ)) :
    let Φ : ℝ × ℝ → ℝ := fun p ↦ φ (wrapPeriodic P p.1, p.2)
    ContDiff ℝ (⊤ : ℕ∞) Φ ∧
    (∀ x t, Φ (x + 2 * P, t) = Φ (x, t)) ∧
    (∀ x t, t ∉ Icc δ (T - δ) → Φ (x, t) = 0) ∧
    (∀ p ∈ Ico (-P) P ×ˢ Ioo 0 T, Φ p = φ p) ∧
    (∀ p ∈ Ico (-P) P ×ˢ Ioo 0 T,
      deriv (fun y ↦ Φ (y, p.2)) p.1 = deriv (fun y ↦ φ (y, p.2)) p.1) ∧
    (∀ p ∈ Ico (-P) P ×ˢ Ioo 0 T,
      deriv (fun s ↦ Φ (p.1, s)) p.2 = deriv (fun s ↦ φ (p.1, s)) p.2) := by
  have hP1 : 1 ≤ P := by linarith
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  let Φ : ℝ × ℝ → ℝ := fun p ↦ φ (wrapPeriodic P p.1, p.2)
  have hwrap_per : Function.Periodic (wrapPeriodic P) (2 * P) := fun x ↦ wrapPeriodic_per hP x
  have hwrap_shift : ∀ (k : ℤ) (x : ℝ), wrapPeriodic P (x - (k : ℝ) * (2 * P)) =
      wrapPeriodic P x := fun k x ↦ by
    have heq : x = (x - (k : ℝ) * (2 * P)) + (k : ℝ) * (2 * P) := by ring
    conv_rhs => rw [heq, hwrap_per.int_mul k (x - (k : ℝ) * (2 * P))]
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨x₀, t₀⟩
    let k : ℤ := ⌊(x₀ + P) / (2 * P)⌋
    let y₀ : ℝ := wrapPeriodic P x₀
    have hy₀_eq : y₀ = x₀ - (k : ℝ) * (2 * P) := wrapPeriodic_def P x₀
    have hy₀_mem : y₀ ∈ Ico (-P) P := wrapPeriodic_mem_Ico hP x₀
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - x₀| < 1 / 4}
    have hU_open : IsOpen U := isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
    have hU_nhds : U ∈ 𝓝 (x₀, t₀) := hU_open.mem_nhds (by simp [U])
    by_cases hmid : |y₀| < P - 1 / 2
    · have hev : Φ =ᶠ[𝓝 (x₀, t₀)] fun p ↦ φ (p.1 - (k : ℝ) * (2 * P), p.2) := by
        filter_upwards [hU_nhds] with p hp
        have hp' : |p.1 - x₀| < 1 / 4 := hp
        have hy_mem : p.1 - (k : ℝ) * (2 * P) ∈ Ico (-P) P := by
          have h1 := (abs_lt.1 hp').1
          have h2 := (abs_lt.1 hp').2
          have h3 := abs_lt.1 hmid
          exact ⟨by linarith, by linarith⟩
        dsimp only [Φ]
        rw [← hwrap_shift k p.1, wrapPeriodic_eq_self hP hy_mem]
      have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ φ (p.1 - (k : ℝ) * (2 * P), p.2)) :=
        hφ.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
      exact hsub.contDiffAt.congr_of_eventuallyEq hev
    · have hfar : P - 1 / 2 ≤ |y₀| := not_lt.1 hmid
      have hev : Φ =ᶠ[𝓝 (x₀, t₀)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hU_nhds] with p hp
        have hd_y : |p.1 - (k : ℝ) * (2 * P) - y₀| < 1 / 4 := by
          rw [hy₀_eq, show p.1 - (k : ℝ) * (2 * P) - (x₀ - (k : ℝ) * (2 * P)) = p.1 - x₀ by ring]
          exact hp
        have hlt_R : R < |wrapPeriodic P p.1| := by
          set y : ℝ := p.1 - (k : ℝ) * (2 * P)
          rw [← hwrap_shift k p.1]
          rcases lt_or_ge y₀ 0 with hy₀_neg | hy₀_nn
          · have hy₀_le : y₀ ≤ -P + 1 / 2 := by
              rw [abs_of_neg hy₀_neg] at hfar; linarith
            rcases le_or_gt (-P) y with hy_ge | hy_lt
            · have hy_mem : y ∈ Ico (-P) P := ⟨hy_ge, by linarith [(abs_lt.1 hd_y).2]⟩
              rw [wrapPeriodic_eq_self hP hy_mem, abs_of_neg (by linarith [(abs_lt.1 hd_y).2])]
              linarith [(abs_lt.1 hd_y).2]
            · have hy2_mem : y + 2 * P ∈ Ico (-P) P :=
                ⟨by linarith [(abs_lt.1 hd_y).1, hy₀_mem.1], by linarith⟩
              have hwp : wrapPeriodic P y = y + 2 * P := by
                have heq : y + 2 * P = y + ((1 : ℤ) : ℝ) * (2 * P) := by ring
                rw [← hwrap_per.int_mul 1 y, ← heq, wrapPeriodic_eq_self hP hy2_mem]
              rw [hwp, abs_of_pos (by linarith [(abs_lt.1 hd_y).1, hy₀_mem.1])]
              linarith [(abs_lt.1 hd_y).1, hy₀_mem.1]
          · have hy₀_ge : P - 1 / 2 ≤ y₀ := by
              rw [abs_of_nonneg hy₀_nn] at hfar; exact hfar
            rcases lt_or_ge y P with hy_lt | hy_ge
            · have hy_mem : y ∈ Ico (-P) P :=
                ⟨by linarith [(abs_lt.1 hd_y).1], hy_lt⟩
              rw [wrapPeriodic_eq_self hP hy_mem,
                abs_of_pos (by linarith [(abs_lt.1 hd_y).1])]
              linarith [(abs_lt.1 hd_y).1]
            · have hy2_mem : y - 2 * P ∈ Ico (-P) P :=
                ⟨by linarith, by linarith [(abs_lt.1 hd_y).2, hy₀_mem.2]⟩
              have hwp : wrapPeriodic P y = y - 2 * P := by
                have heq : y - 2 * P = y + ((-1 : ℤ) : ℝ) * (2 * P) := by ring
                rw [← hwrap_per.int_mul (-1) y, ← heq, wrapPeriodic_eq_self hP hy2_mem]
              rw [hwp, abs_of_neg (by linarith [(abs_lt.1 hd_y).2, hy₀_mem.2])]
              linarith [(abs_lt.1 hd_y).2, hy₀_mem.2]
        dsimp only [Φ]
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        linarith [(hbound _ _ hmem).1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hΦ_smooth, fun x t ↦ ?_, fun x t ht ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp only [Φ]; rw [wrapPeriodic_per hP x]
  · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    exact ht (hbound _ _ hmem).2
  · dsimp only [Φ]; rw [wrapPeriodic_eq_self hP hp.1]
  · rcases eq_or_lt_of_le hp.1.1 with hx_eq | hx_lt
    · have hnot_Φ : (p.1, p.2) ∉ tsupport Φ := by
        let B : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1 - (-P)| < 1 / 4}
        have hopen : IsOpen B :=
          isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
        have hzero : ∀ q ∈ B, Φ q = 0 := fun q hq ↦ by
          have hq' : |q.1 - (-P)| < 1 / 4 := hq
          have hlt_R : R < |wrapPeriodic P q.1| := by
            rcases le_or_gt (-P) q.1 with hge | hlt
            · have hq_mem : q.1 ∈ Ico (-P) P := ⟨hge, by linarith [(abs_lt.1 hq').2]⟩
              rw [wrapPeriodic_eq_self hP hq_mem, abs_of_neg (by linarith [(abs_lt.1 hq').2])]
              linarith [(abs_lt.1 hq').2]
            · have hq2_mem : q.1 + 2 * P ∈ Ico (-P) P :=
                ⟨by linarith [(abs_lt.1 hq').1], by linarith⟩
              have hwp : wrapPeriodic P q.1 = q.1 + 2 * P := by
                have heq : q.1 + 2 * P = q.1 + ((1 : ℤ) : ℝ) * (2 * P) := by ring
                rw [← hwrap_per.int_mul 1 q.1, ← heq, wrapPeriodic_eq_self hP hq2_mem]
              rw [hwp, abs_of_pos (by linarith [(abs_lt.1 hq').1])]
              linarith [(abs_lt.1 hq').1]
          dsimp only [Φ]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hbound _ _ hm).1]
        intro hm
        have hsub_compl : Function.support Φ ⊆ Bᶜ := fun q hqs hqb ↦ hqs (hzero q hqb)
        exact (closure_minimal hsub_compl hopen.isClosed_compl hm) (by simp [B, hx_eq])
      have hnot_φ : (p.1, p.2) ∉ tsupport φ := fun hm ↦ by
        have h1 := (hbound _ _ hm).1
        rw [← hx_eq, abs_neg, abs_of_pos hP] at h1
        linarith
      rw [deriv_fst_eq_zero_of_notMem_tsupport hnot_Φ,
        deriv_fst_eq_zero_of_notMem_tsupport hnot_φ]
    · have hev : (fun y ↦ Φ (y, p.2)) =ᶠ[𝓝 p.1] fun y ↦ φ (y, p.2) := by
        filter_upwards [Ioo_mem_nhds hx_lt hp.1.2] with y hy
        dsimp only [Φ]; rw [wrapPeriodic_eq_self hP (Ioo_subset_Ico_self hy)]
      exact hev.deriv_eq
  · have heq : (fun s ↦ Φ (p.1, s)) = fun s ↦ φ (p.1, s) := funext fun s ↦ by
      dsimp only [Φ]; rw [wrapPeriodic_eq_self hP hp.1]
    rw [heq]

private lemma setIntegral_restrict_eq_of_zero_outside {S Ω : Set (ℝ × ℝ)}
    (hS_sub : S ⊆ Ω) (hS_meas : MeasurableSet S) (hΩ_meas : MeasurableSet Ω)
    (h : ℝ × ℝ → ℝ) (hzero : ∀ p ∈ Ω, p ∉ S → h p = 0) :
    ∫ p in Ω, h p = ∫ p in S, h p := by
  have h1 : ∫ p in Ω, h p = ∫ p in Ω, S.indicator h p :=
    setIntegral_congr_fun hΩ_meas fun p hp ↦ by
      by_cases hpS : p ∈ S
      · rw [indicator_of_mem hpS]
      · rw [indicator_of_notMem hpS, hzero p hp hpS]
  rw [h1, integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
    inter_eq_self_of_subset_left hS_sub]

private lemma tendsto_integral_uniform_box {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T)
    {uSeq : ℕ → ℝ × ℝ → ℝ} {v g : ℝ × ℝ → ℝ}
    (hu_unif : TendstoUniformlyOn uSeq v atTop (Icc (-R) R ×ˢ Icc 0 T))
    (hu_cont : ∀ m, Continuous (uSeq m)) (hv_cont : Continuous v) (hg_cont : Continuous g)
    (hg_out : ∀ x t, R < |x| → g (x, t) = 0) :
    Tendsto (fun m ↦ ∫ p in Icc (-R) R ×ˢ Ioo 0 T, uSeq m p * g p) atTop
      (𝓝 (∫ p in univ ×ˢ Ioo 0 T, v p * g p)) := by
  let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Ioo 0 T
  let Kbox : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
  have hbox_sub : box ⊆ Kbox := prod_mono Subset.rfl Ioo_subset_Icc_self
  have hKbox_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Bg, hBg⟩ := hKbox_comp.exists_bound_of_continuousOn hg_cont.continuousOn
  set Bg₀ : ℝ := max Bg 0
  have hBg₀_nn : 0 ≤ Bg₀ := le_max_right Bg 0
  have hint_lim : IntegrableOn (fun p ↦ v p * g p) box volume :=
    ((hv_cont.mul hg_cont).continuousOn.integrableOn_compact hKbox_comp).mono_set hbox_sub
  have hint_seq : ∀ m, IntegrableOn (fun p ↦ uSeq m p * g p) box volume := fun m ↦
    (((hu_cont m).mul hg_cont).continuousOn.integrableOn_compact hKbox_comp).mono_set hbox_sub
  have hvol_box : volume.real box = 2 * R * T := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Ioo, sub_zero, show R - -R = 2 * R by ring,
      ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by positivity)]
  have hconv : Tendsto (fun m ↦ ∫ p in box, uSeq m p * g p) atTop
      (𝓝 (∫ p in box, v p * g p)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℝ := max (2 * R * T * Bg₀) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.1 hu_unif) (ε / (2 * M)) (div_pos hε (by positivity)))
    refine ⟨K₀, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub (hint_seq m) hint_lim]
    have hpt : ∀ p ∈ box, ‖uSeq m p * g p - v p * g p‖ ≤ Bg₀ * (ε / (2 * M)) := fun p hp ↦ by
      rw [Real.norm_eq_abs, show uSeq m p * g p - v p * g p = (uSeq m p - v p) * g p by ring,
        abs_mul, mul_comm]
      have hg_bd : |g p| ≤ Bg₀ := (hBg p (hbox_sub hp)).trans (le_max_left Bg 0)
      have hdu : |uSeq m p - v p| ≤ ε / (2 * M) := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (hK₀ m hm p (hbox_sub hp)).le
      exact mul_le_mul hg_bd hdu (abs_nonneg _) hBg₀_nn
    have hnorm := norm_integral_le_integral_norm
      (fun p ↦ uSeq m p * g p - v p * g p) (μ := volume.restrict box)
    rw [Real.norm_eq_abs] at hnorm
    have hmono := setIntegral_mono_on ((hint_seq m).sub hint_lim).norm
      (integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      (measurableSet_Icc.prod measurableSet_Ioo) hpt
    rw [setIntegral_const, smul_eq_mul, hvol_box] at hmono
    have hM_ge : 2 * R * T * Bg₀ ≤ M := le_max_left _ _
    calc |∫ p in box, (uSeq m p * g p - v p * g p)|
        ≤ (2 * R * T * Bg₀) * (ε / (2 * M)) := hnorm.trans (hmono.trans_eq (by ring))
      _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hM_ge (div_pos hε (by positivity)).le
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε
  have hlim_eq : ∫ p in univ ×ˢ Ioo 0 T, v p * g p = ∫ p in box, v p * g p :=
    setIntegral_restrict_eq_of_zero_outside (prod_mono (subset_univ _) Subset.rfl)
      (measurableSet_Icc.prod measurableSet_Ioo) (MeasurableSet.univ.prod measurableSet_Ioo)
      (fun p ↦ v p * g p) fun p hp hp_not ↦ by
        have hx_out : R < |p.1| := by
          by_contra hx_le
          exact hp_not ⟨abs_le.1 (not_lt.1 hx_le), hp.2⟩
        rw [hg_out p.1 p.2 hx_out, mul_zero]
  rwa [hlim_eq]

private lemma integrableOn_mul_of_continuous_compactSupport {Ω : Set (ℝ × ℝ)}
    {w g : ℝ × ℝ → ℝ} (hw : IntegrableOn w Ω volume) (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) :
    IntegrableOn (fun p ↦ g p * w p) Ω volume := by
  obtain ⟨B, hB⟩ := hg_supp.exists_bound_of_continuous hg_cont
  refine (hw.norm.mul_const (max B 0)).mono'
    (hg_cont.aestronglyMeasurable.mul hw.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hB p).trans (le_max_left B 0)) (abs_nonneg _)

/-! ### 3. Proposition 1 (`\label{prop.PMinfty}`): Two-Stage Limit (`ℓ → ∞`, `k → ∞`) -/

private lemma slice_integrableOn_of_univ_bound {T Ax : ℝ}
    {θ : ℝ × ℝ → ℝ}
    (hθ_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ θ (x, t)) univ volume ∧
      IntegrableOn (fun x ↦ entropyF |θ (x, t)|) univ volume ∧
      (∫ x in univ, |θ (x, t)|) + (∫ x in univ, entropyF |θ (x, t)|) ≤ Ax) :
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ θ (x, t)) univ volume ∧
      (∫ x in (univ : Set ℝ), |θ (x, t)|) ≤ Ax) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      MemLlogL (fun x ↦ θ (x, t)) volume ∧
      llogLNorm (fun x ↦ θ (x, t)) volume ≤ 1 + Ax * Real.log (1 + Real.exp 2)) := by
  have hlog2_ge1 : 1 ≤ Real.log (1 + Real.exp 2) := by
    have hle : Real.exp 1 ≤ 1 + Real.exp 2 := by
      have := Real.exp_le_exp.2 (by norm_num : (1 : ℝ) ≤ 2); linarith
    have := Real.log_le_log (Real.exp_pos 1) hle
    rwa [Real.log_exp] at this
  have hlog2_nn : 0 ≤ Real.log (1 + Real.exp 2) := zero_le_one.trans hlog2_ge1
  constructor
  · filter_upwards [hθ_slice] with t ht
    exact ⟨ht.1, (le_add_of_nonneg_right
      (setIntegral_nonneg MeasurableSet.univ fun _ _ ↦ entropyF_nonneg _)).trans ht.2.2⟩
  · filter_upwards [hθ_slice] with t ⟨ht_int, ht_ent, ht_sum⟩
    rw [integrableOn_univ] at ht_int ht_ent
    have hnn : ∀ᵐ x ∂volume, 0 ≤ |θ (x, t)| := Eventually.of_forall fun _ ↦ abs_nonneg _
    have ha_mem : MemLlogL (fun x ↦ |θ (x, t)|) volume :=
      (integrable_entropyF_iff_memLlogL ht_int.abs hnn).1 ht_ent
    have hmem : MemLlogL (fun x ↦ θ (x, t)) volume :=
      memLlogL_of_abs ht_int.aestronglyMeasurable ha_mem
    have h1 := llogLNorm_le_integral_entropyF ht_int.abs hnn ht_ent
    rw [llogLNorm_abs] at h1
    have h_ent_nn : 0 ≤ ∫ x, entropyF |θ (x, t)| :=
      integral_nonneg fun _ ↦ entropyF_nonneg _
    have hcomb : (∫ x, |θ (x, t)|) * Real.log (1 + Real.exp 2) + ∫ x, entropyF |θ (x, t)| ≤
        ((∫ x, |θ (x, t)|) + ∫ x, entropyF |θ (x, t)|) * Real.log (1 + Real.exp 2) := by
      nlinarith
    have hsum' : (∫ x, |θ (x, t)|) + ∫ x, entropyF |θ (x, t)| ≤ Ax := by
      simpa only [setIntegral_univ] using ht_sum
    have hmul := mul_le_mul_of_nonneg_right hsum' hlog2_nn
    exact ⟨hmem, by linarith⟩

private lemma prop_PMinfty_pde_passage
    {T α Ax : ℝ} (hT : 0 < T) (hAx_nn : 0 ≤ Ax)
    {K v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K)
    {P : ℕ → ℝ} (hP_one : ∀ k, 1 ≤ P k) (hP_tend : Tendsto P atTop atTop)
    {u ux : ℕ → ℝ × ℝ → ℝ} (hu_cont : ∀ k, Continuous (u k))
    (hu_per : ∀ k x t, u k (x + 2 * P k, t) = u k (x, t))
    (hu_linf : ∀ k x t, |u k (x, t)| ≤ α)
    (hux_slice : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ ux k (x, t)) (Ico (-P k) (P k)) volume ∧
      IntegrableOn (fun x ↦ entropyF |ux k (x, t)|) (Ico (-P k) (P k)) volume ∧
      (∫ x in Ico (-P k) (P k), |ux k (x, t)|) +
        (∫ x in Ico (-P k) (P k), entropyF |ux k (x, t)|) ≤ Ax)
    (hux_meas : ∀ k, AEStronglyMeasurable (ux k) (volume.restrict (Ico (-P k) (P k) ×ˢ Ioo 0 T)))
    (hwd_x : ∀ k, ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ x t, φ (x + 2 * P k, t) = φ (x, t)) →
      (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φ (x, t) = 0) →
      ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T, u k p * deriv (fun x ↦ φ (x, p.2)) p.1 =
        - ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T, ux k p * φ p)
    (hpde_k : ∀ k, ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ x t, φ (x + 2 * P k, t) = φ (x, t)) →
      (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φ (x, t) = 0) →
      - ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T, u k p * deriv (fun t ↦ φ (p.1, t)) p.2 =
        ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T,
          (periodicConv (P k)
            (fun z ↦ let _ : Fact (0 < 2 * P k) := ⟨by linarith [hP_one k]⟩
              (periodicKernel K (P k) (z : AddCircle (2 * P k))).re)
            (fun y ↦ u k (y, p.2)) p.1 - 4 * kernelTailMass K (P k) * u k p) *
          (ux k p + periodicSlopeLP v₀ (P k)) * φ p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v vx : ℝ × ℝ → ℝ}
    (hv_cont : Continuous v) (hv_linf : ∀ x t, |v (x, t)| ≤ α)
    (hv_unif : ∀ R : ℝ, TendstoUniformlyOn (fun m p ↦ u (φ m) p) v atTop
      (Icc (-R) R ×ˢ Icc 0 T))
    (hvx_int : IntegrableOn vx (univ ×ˢ Ioo 0 T) volume)
    (hvx_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun m ↦ ∫ p in univ ×ˢ Ioo 0 T,
        (if p.1 ∈ Ico (-P (φ m)) (P (φ m)) then ux (φ m) p else 0) * ψ p)
        atTop (𝓝 (∫ p in univ ×ˢ Ioo 0 T, vx p * ψ p)))
    (v_init : ∀ x, v (x, 0) = v₀ x) :
    IsDistributionalTransportSolution T K v₀ v vx := by
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 T
  let θ : ℕ → ℝ × ℝ → ℝ := fun k p ↦ if p.1 ∈ Ico (-P k) (P k) then ux k p else 0
  have hθ_int_bound : ∀ k, IntegrableOn (θ k) Ω volume ∧ ∫ p in Ω, |θ k p| ≤ T * Ax := fun k ↦ by
    let Ωk : Set (ℝ × ℝ) := Ico (-P k) (P k) ×ˢ Ioo 0 T
    have hΩk_meas : MeasurableSet Ωk := measurableSet_Ico.prod measurableSet_Ioo
    have hΩk_sub : Ωk ⊆ Ω := prod_mono (subset_univ _) Subset.rfl
    have hθ_ind : ∀ p ∈ Ω, θ k p = Ωk.indicator (ux k) p := fun p hp ↦ by
      dsimp only [θ, Ωk]
      by_cases hx : p.1 ∈ Ico (-P k) (P k)
      · simp [hx, hp.2]
      · simp [hx]
    have hind : AEStronglyMeasurable (Ωk.indicator (ux k)) (volume.restrict Ω) :=
      (aestronglyMeasurable_indicator_iff hΩk_meas).2 (by
        rw [Measure.restrict_restrict hΩk_meas, inter_eq_self_of_subset_left hΩk_sub]
        exact hux_meas k)
    have hθ_meas : AEStronglyMeasurable (θ k) (volume.restrict Ω) :=
      hind.congr ((ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono fun p hp ↦
        (hθ_ind p hp).symm)
    have hθ_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        IntegrableOn (fun x ↦ θ k (x, t)) univ volume ∧
        (∫ x in (univ : Set ℝ), |θ k (x, t)|) ≤ Ax := by
      filter_upwards [hux_slice k] with t ⟨hint, _, hsum⟩
      have h_eq : (fun x ↦ θ k (x, t)) = (Ico (-P k) (P k)).indicator (fun x ↦ ux k (x, t)) :=
        funext fun x ↦ by
          dsimp only [θ]; by_cases hx : x ∈ Ico (-P k) (P k) <;> simp [hx]
      have h_abs : (fun x ↦ |θ k (x, t)|) = (Ico (-P k) (P k)).indicator (fun x ↦ |ux k (x, t)|) :=
        funext fun x ↦ by
          dsimp only [θ]; by_cases hx : x ∈ Ico (-P k) (P k) <;> simp [hx]
      refine ⟨?_, ?_⟩
      · rw [integrableOn_univ, h_eq]
        exact (integrable_indicator_iff measurableSet_Ico).2 hint
      · rw [setIntegral_univ, h_abs, integral_indicator measurableSet_Ico]
        exact (le_add_of_nonneg_right
          (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)).trans hsum
    have hθ_int := integrableOn_univ_Ioo_of_slicewise_l1_bound hθ_meas hθ_slice
    refine ⟨hθ_int, ?_⟩
    let μI : Measure ℝ := volume.restrict univ
    let μT : Measure ℝ := volume.restrict (Ioo 0 T)
    have hμΩ : volume.restrict Ω = μI.prod μT := (Measure.prod_restrict univ (Ioo 0 T)).symm
    have hmeas_abs : AEMeasurable (fun p ↦ ENNReal.ofReal |θ k p|) (μI.prod μT) := by
      rw [← hμΩ]; exact ((ENNReal.continuous_ofReal.comp continuous_abs).comp_aestronglyMeasurable
        hθ_meas).aemeasurable
    have hofReal_abs : ENNReal.ofReal (∫ p in Ω, |θ k p|) =
        ∫⁻ p, ENNReal.ofReal |θ k p| ∂(μI.prod μT) := by
      rw [ofReal_integral_eq_lintegral_ofReal hθ_int.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _), hμΩ]
    have hlint_le : ∫⁻ p, ENNReal.ofReal |θ k p| ∂(μI.prod μT) ≤
        ENNReal.ofReal (T * Ax) := by
      rw [lintegral_prod_symm _ hmeas_abs]
      have hslice_e : ∀ᵐ t ∂μT, ∫⁻ x, ENNReal.ofReal |θ k (x, t)| ∂μI ≤ ENNReal.ofReal Ax := by
        filter_upwards [hθ_slice] with t ⟨hint, hle⟩
        rw [← ofReal_integral_eq_lintegral_ofReal hint.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hle
      calc ∫⁻ t, ∫⁻ x, ENNReal.ofReal |θ k (x, t)| ∂μI ∂μT
          ≤ ∫⁻ _ : ℝ, ENNReal.ofReal Ax ∂μT := lintegral_mono_ae hslice_e
        _ = ENNReal.ofReal (T * Ax) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ENNReal.ofReal_mul hT.le, mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.le hAx_nn)).1 (hofReal_abs ▸ hlint_le)
  have hPφ_pos : ∀ m, 0 < P (φ m) := fun m ↦ lt_of_lt_of_le zero_lt_one (hP_one (φ m))
  have hPφ_tend : Tendsto (fun m ↦ P (φ m)) atTop atTop := hP_tend.comp hφ.tendsto_atTop
  have hv_loc : LocallyIntegrableOn v Ω volume :=
    (hv_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn Ω
  have hvx_loc : LocallyIntegrableOn vx Ω volume := hvx_int.locallyIntegrableOn
  refine ⟨v_init, hv_loc, hvx_loc, fun f hf hf_supp hf_sub ↦ ?_, fun f hf hf_supp hf_sub ↦ ?_⟩
  · obtain ⟨R, hR_nn, δ, hδ0, hδT, hbound⟩ := compact_test_bounds hT hf_supp hf_sub
    have hf_dx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ f (x, p.2)) p.1) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ f (x, p.2)) p.1) = fun p ↦ fderiv ℝ f p (1, 0) :=
        funext fun p ↦ (((hf.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.1
          (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv
      rw [heq]
      exact ((hf.of_le (WithTop.coe_le_coe.2 le_top)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    have hf_dx_out : ∀ x t, R < |x| → deriv (fun y ↦ f (y, t)) x = 0 := fun x t hx ↦
      deriv_fst_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hbound x t hm).1]
    have hlhs_lim := tendsto_integral_uniform_box hR_nn hT (hv_unif R)
      (fun m ↦ hu_cont (φ m)) hv_cont hf_dx_cont hf_dx_out
    have hrhs_lim : Tendsto (fun m ↦ - ∫ p in Ω, θ (φ m) p * f p) atTop
        (𝓝 (- ∫ p in Ω, vx p * f p)) := (hvx_test f hf.continuous hf_supp).neg
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hPφ_tend.eventually (eventually_ge_atTop (R + 1)))
    have hmatch : ∀ m ≥ M₀,
        (∫ p in Icc (-R) R ×ˢ Ioo 0 T, u (φ m) p * deriv (fun x ↦ f (x, p.2)) p.1) =
          - ∫ p in Ω, θ (φ m) p * f p := fun m hm ↦ by
      have hPm := hM₀ m hm
      obtain ⟨hΦ_sm, hΦ_per, hΦ_supp, hΦ_eq, hΦ_dx, _⟩ :=
        contDiff_periodicLift_test hPm hR_nn hf hbound
      let Ωm : Set (ℝ × ℝ) := Ico (-P (φ m)) (P (φ m)) ×ˢ Ioo 0 T
      have hΩm_meas : MeasurableSet Ωm := measurableSet_Ico.prod measurableSet_Ioo
      have hbox_sub_Ωm : Icc (-R) R ×ˢ Ioo 0 T ⊆ Ωm :=
        prod_mono (Icc_subset_Ico (by linarith) (by linarith)) Subset.rfl
      have hΩm_sub_Ω : Ωm ⊆ Ω := prod_mono (subset_univ _) Subset.rfl
      have hlhs_eq : ∫ p in Ωm,
            u (φ m) p * deriv (fun x ↦ f (wrapPeriodic (P (φ m)) x, p.2)) p.1 =
          ∫ p in Icc (-R) R ×ˢ Ioo 0 T, u (φ m) p * deriv (fun x ↦ f (x, p.2)) p.1 := by
        have hcg : ∫ p in Ωm, u (φ m) p * deriv (fun x ↦ f (wrapPeriodic (P (φ m)) x, p.2)) p.1 =
            ∫ p in Ωm, u (φ m) p * deriv (fun x ↦ f (x, p.2)) p.1 :=
          setIntegral_congr_fun hΩm_meas fun p hp ↦ by rw [hΦ_dx p hp]
        rw [hcg]
        exact setIntegral_restrict_eq_of_zero_outside hbox_sub_Ωm
          (measurableSet_Icc.prod measurableSet_Ioo) hΩm_meas _ fun p hp hp_not ↦ by
            have hx_out : R < |p.1| := by
              by_contra hle; exact hp_not ⟨abs_le.1 (not_lt.1 hle), hp.2⟩
            rw [hf_dx_out p.1 p.2 hx_out, mul_zero]
      have hrhs_eq : ∫ p in Ωm, ux (φ m) p * f (wrapPeriodic (P (φ m)) p.1, p.2) =
          ∫ p in Ω, θ (φ m) p * f p := by
        have hcg : ∫ p in Ωm, ux (φ m) p * f (wrapPeriodic (P (φ m)) p.1, p.2) =
            ∫ p in Ωm, θ (φ m) p * f p :=
          setIntegral_congr_fun hΩm_meas fun p hp ↦ by
            have hΦ_p : f (wrapPeriodic (P (φ m)) p.1, p.2) = f p := hΦ_eq p hp
            rw [hΦ_p]; dsimp only [θ]; simp only [hp.1, ↓reduceIte]
        rw [hcg]
        exact (setIntegral_restrict_eq_of_zero_outside hΩm_sub_Ω hΩm_meas
          (MeasurableSet.univ.prod measurableSet_Ioo) _ fun p hp hp_not ↦ by
            have hx_not : p.1 ∉ Ico (-P (φ m)) (P (φ m)) := fun hx ↦ hp_not ⟨hx, hp.2⟩
            have hnot : p ∉ tsupport f := fun hm ↦ by
              have h1 := (hbound p.1 p.2 hm).1
              exact hx_not ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
            rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]).symm
      rw [← hlhs_eq, ← hrhs_eq]
      exact hwd_x (φ m) (fun p ↦ f (wrapPeriodic (P (φ m)) p.1, p.2)) hΦ_sm hΦ_per
        ⟨δ, hδ0, hδT, hΦ_supp⟩
    exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' (eventually_atTop.2 ⟨M₀, fun m hm ↦
      (hmatch m hm).symm⟩))
  · obtain ⟨R, hR_nn, δ, hδ0, hδT, hbound⟩ := compact_test_bounds hT hf_supp hf_sub
    let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Ioo 0 T
    let Kbox : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
    have hKbox_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    have hf_dt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ f (p.1, t)) p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ f (p.1, t)) p.2) = fun p ↦ fderiv ℝ f p (0, 1) :=
        funext fun p ↦ (((hf.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.2
          (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv
      rw [heq]
      exact ((hf.of_le (WithTop.coe_le_coe.2 le_top)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    have hf_dt_out : ∀ x t, R < |x| → deriv (fun s ↦ f (x, s)) t = 0 := fun x t hx ↦
      deriv_snd_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hbound x t hm).1]
    have hlhs_lim := (tendsto_integral_uniform_box hR_nn hT (hv_unif R)
      (fun m ↦ hu_cont (φ m)) hv_cont hf_dt_cont hf_dt_out).neg
    let velLim : ℝ × ℝ → ℝ := fun p ↦ nonlocalConv K (fun z ↦ v (z, p.2)) p.1
    have hvelLim_cont : Continuous velLim := continuous_nonlocalConv hK.integrable hv_cont hv_linf
    let velSeq : ℕ → ℝ × ℝ → ℝ := fun m p ↦
      periodicConv (P (φ m)) (fun z ↦ (periodicKernel K (P (φ m)) (z : AddCircle (2 * P (φ m)))).re)
        (fun y ↦ u (φ m) (y, p.2)) p.1 - 4 * kernelTailMass K (P (φ m)) * u (φ m) p
    have hvel_unif := tendstoUniformlyOn_periodicConv_sub_tail_nonlocalConv hK.integrable
      hPφ_pos hPφ_tend (fun m ↦ hu_cont (φ m)) (fun m x t ↦ hu_per (φ m) x t)
      (fun m x t ↦ hu_linf (φ m) x t) hv_cont hv_linf hv_unif R
    have hvelSeq_cont : ∀ m, Continuous (velSeq m) := fun m ↦ by
      have hP0 := hPφ_pos m
      let _ : Fact (0 < 2 * P (φ m)) := ⟨by linarith⟩
      have heq : velSeq m = fun p : ℝ × ℝ ↦
          (∫ z in Ioc (-P (φ m)) (P (φ m)), K z * u (φ m) (p.1 - z, p.2)) -
            4 * kernelTailMass K (P (φ m)) * u (φ m) p := by
        ext p
        have hw_c : Continuous (fun y ↦ u (φ m) (y, p.2)) :=
          (hu_cont (φ m)).comp (continuous_id.prodMk continuous_const)
        have hpc := periodicConv_periodicKernel_eq_Ioc hP0 hK.integrable hw_c
          (fun y ↦ hu_per (φ m) y p.2) p.1
        dsimp only [velSeq]; rw [hpc]
      rw [heq]
      have hint_c : Continuous (fun p : ℝ × ℝ ↦
          ∫ z in Ioc (-P (φ m)) (P (φ m)), K z * u (φ m) (p.1 - z, p.2)) :=
        MeasureTheory.continuous_of_dominated
          (F := fun (p : ℝ × ℝ) (z : ℝ) ↦ K z * u (φ m) (p.1 - z, p.2))
          (bound := fun z ↦ |K z| * max α 0)
          (fun p ↦ (hK.integrable.integrableOn
            (s := Ioc (-P (φ m)) (P (φ m)))).aestronglyMeasurable.mul
            (((hu_cont (φ m)).comp ((continuous_const.sub continuous_id).prodMk
              continuous_const : Continuous fun z : ℝ ↦ (p.1 - z, p.2))).aestronglyMeasurable))
          (fun p ↦ Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left ((hu_linf (φ m) _ _).trans (le_max_left _ _))
              (abs_nonneg _))
          (hK.integrable.integrableOn.abs.mul_const (max α 0))
          (Eventually.of_forall fun z ↦ continuous_const.mul
            ((hu_cont (φ m)).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))
      exact hint_c.sub (continuous_const.mul (hu_cont (φ m)))
    obtain ⟨Bf, hBf⟩ := hKbox_comp.exists_bound_of_continuousOn hf.continuous.continuousOn
    set Bf₀ : ℝ := max Bf 0
    have hBf₀_nn : 0 ≤ Bf₀ := le_max_right Bf 0
    obtain ⟨Bv, hBv⟩ := hKbox_comp.exists_bound_of_continuousOn hvelLim_cont.continuousOn
    set Bv₀ : ℝ := max Bv 0
    have hBv₀_nn : 0 ≤ Bv₀ := le_max_right Bv 0
    have hf_out_Ω : ∀ p ∈ Ω, p ∉ box → f p = 0 := fun p _ hp_not ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ hp_not ⟨abs_le.1 (hbound p.1 p.2 hm).1, ?_⟩
      exact (hf_sub hm).2
    have hweak_vx : Tendsto (fun m ↦ ∫ p in Ω, velLim p * θ (φ m) p * f p) atTop
        (𝓝 (∫ p in Ω, velLim p * vx p * f p)) := by
      have heq_s : (fun m ↦ ∫ p in Ω, velLim p * θ (φ m) p * f p) =
          fun m ↦ ∫ p in Ω, θ (φ m) p * (velLim p * f p) :=
        funext fun m ↦ setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo)
          fun p _ ↦ by ring
      have heq_l : ∫ p in Ω, velLim p * vx p * f p = ∫ p in Ω, vx p * (velLim p * f p) :=
        setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo) fun p _ ↦ by ring
      rw [heq_s, heq_l]
      exact hvx_test (fun p ↦ velLim p * f p) (hvelLim_cont.mul hf.continuous) hf_supp.mul_left
    have herr_vel : Tendsto (fun m ↦ ∫ p in Ω, (velSeq m p - velLim p) * θ (φ m) p * f p)
        atTop (𝓝 0) := by
      let S : ℝ := max (Bf₀ * (T * Ax)) 1
      have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
        ((Metric.tendstoUniformlyOn_iff.1 hvel_unif) (ε / (2 * S)) (div_pos hε (by positivity)))
      refine ⟨K₀, fun m hm ↦ ?_⟩
      rw [Real.dist_0_eq_abs]
      have hθ_m := hθ_int_bound (φ m)
      have herr_int : IntegrableOn (fun p ↦ (velSeq m p - velLim p) * θ (φ m) p * f p)
          Ω volume := by
        have heq : (fun p ↦ (velSeq m p - velLim p) * θ (φ m) p * f p) =
            fun p ↦ ((velSeq m p - velLim p) * f p) * θ (φ m) p := funext fun p ↦ by ring
        rw [heq]
        exact integrableOn_mul_of_continuous_compactSupport hθ_m.1
          (((hvelSeq_cont m).sub hvelLim_cont).mul hf.continuous) hf_supp.mul_left
      have hpt_bd : ∀ᵐ p ∂(volume.restrict Ω),
          ‖(velSeq m p - velLim p) * θ (φ m) p * f p‖ ≤ (ε / (2 * S) * Bf₀) * |θ (φ m) p| := by
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with p hp
        by_cases hp_box : p ∈ box
        · have hv_d := hK₀ m hm p ⟨hp_box.1, Ioo_subset_Icc_self hp_box.2⟩
          rw [dist_comm, Real.dist_eq] at hv_d
          have hf_bd : |f p| ≤ Bf₀ :=
            ((Real.norm_eq_abs _).symm.trans_le
              (hBf p ⟨hp_box.1, Ioo_subset_Icc_self hp_box.2⟩)).trans (le_max_left Bf 0)
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |velSeq m p - velLim p| * |θ (φ m) p| * |f p|
              = (|velSeq m p - velLim p| * |f p|) * |θ (φ m) p| := by ring
            _ ≤ (ε / (2 * S) * Bf₀) * |θ (φ m) p| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hv_d.le hf_bd (abs_nonneg _) (div_pos hε (by positivity)).le)
                  (abs_nonneg _)
        · rw [hf_out_Ω p hp hp_box, mul_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (div_pos hε (by positivity)).le hBf₀_nn) (abs_nonneg _)
      have hnorm := norm_integral_le_integral_norm (μ := volume.restrict Ω)
        (fun p ↦ (velSeq m p - velLim p) * θ (φ m) p * f p)
      rw [Real.norm_eq_abs] at hnorm
      have hint_le := integral_mono_ae herr_int.norm (hθ_m.1.abs.const_mul _) hpt_bd
      rw [integral_const_mul] at hint_le
      have hprod_le : (ε / (2 * S) * Bf₀) * ∫ p in Ω, |θ (φ m) p| ≤
          (ε / (2 * S)) * (Bf₀ * (T * Ax)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_m.2 hBf₀_nn)
          (div_pos hε (by positivity)).le
      have hS_ge : Bf₀ * (T * Ax) ≤ S := le_max_left _ _
      calc |∫ p in Ω, (velSeq m p - velLim p) * θ (φ m) p * f p|
          ≤ (ε / (2 * S)) * (Bf₀ * (T * Ax)) := hnorm.trans (hint_le.trans hprod_le)
        _ ≤ (ε / (2 * S)) * S := mul_le_mul_of_nonneg_left hS_ge (div_pos hε (by positivity)).le
        _ = ε / 2 := by field_simp [hS_pos.ne']
        _ < ε := half_lt_self hε
    have herr_LP : Tendsto (fun m ↦
        ∫ p in Ω, velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p) atTop (𝓝 0) := by
      have hLP_tend : Tendsto (fun m ↦ periodicSlopeLP v₀ (P (φ m))) atTop (𝓝 0) := by
        have hlim := (tendsto_inv_atTop_zero.comp hPφ_tend).const_mul (linftyNormReal v₀)
        rw [mul_zero] at hlim
        refine squeeze_zero (fun m ↦ periodicSlopeLP_nonneg hv (hPφ_pos m)) (fun m ↦ ?_) hlim
        simpa [div_eq_mul_inv] using periodicSlopeLP_le hv (hPφ_pos m)
      have hvol_box : volume.real box = 2 * R * T := by
        rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          Real.volume_Ioo, sub_zero, show R - -R = 2 * R by ring,
          ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by positivity)]
      let C₁ : ℝ := (Bv₀ + 1) * Bf₀ * (2 * R * T)
      have h_le : ∀ᶠ m in atTop,
          ‖∫ p in Ω, velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p‖ ≤
            C₁ * periodicSlopeLP v₀ (P (φ m)) := by
        filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hvel_unif) 1 zero_lt_one] with m hm
        have hrew : ∫ p in Ω, velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p =
            ∫ p in box, velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p :=
          setIntegral_restrict_eq_of_zero_outside (prod_mono (subset_univ _) Subset.rfl)
            (measurableSet_Icc.prod measurableSet_Ioo) (MeasurableSet.univ.prod measurableSet_Ioo)
            _ fun p hp hp_not ↦ by rw [hf_out_Ω p hp hp_not, mul_zero]
        rw [hrew, Real.norm_eq_abs]
        have hint_b : IntegrableOn (fun p ↦ velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p)
            box volume :=
          ((((hvelSeq_cont m).mul continuous_const).mul
            hf.continuous).continuousOn.integrableOn_compact
            hKbox_comp).mono_set (prod_mono Subset.rfl Ioo_subset_Icc_self)
        have hnorm := norm_integral_le_integral_norm (μ := volume.restrict box)
          (fun p ↦ velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p)
        rw [Real.norm_eq_abs] at hnorm
        have hpt : ∀ p ∈ box, ‖velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p‖ ≤
            (Bv₀ + 1) * Bf₀ * periodicSlopeLP v₀ (P (φ m)) := fun p hp ↦ by
          have hpK : p ∈ Kbox := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
          have hd := hm p hpK
          rw [dist_comm, Real.dist_eq] at hd
          have hv1 : |velSeq m p| ≤ Bv₀ + 1 := by
            have hb : |velLim p| ≤ Bv₀ := ((Real.norm_eq_abs _).symm.trans_le (hBv p hpK)).trans
              (le_max_left _ _)
            linarith [abs_sub_abs_le_abs_sub (velSeq m p) (velLim p)]
          have hf1 : |f p| ≤ Bf₀ := ((Real.norm_eq_abs _).symm.trans_le (hBf p hpK)).trans
            (le_max_left _ _)
          have hLP_nn := periodicSlopeLP_nonneg hv (hPφ_pos m)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hLP_nn]
          calc |velSeq m p| * periodicSlopeLP v₀ (P (φ m)) * |f p|
              = (|velSeq m p| * |f p|) * periodicSlopeLP v₀ (P (φ m)) := by ring
            _ ≤ ((Bv₀ + 1) * Bf₀) * periodicSlopeLP v₀ (P (φ m)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hv1 hf1 (abs_nonneg _) (by positivity))
                  hLP_nn
        have hmono := setIntegral_mono_on hint_b.norm
          (integrableOn_const (by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
          (measurableSet_Icc.prod measurableSet_Ioo) hpt
        rw [setIntegral_const, smul_eq_mul, hvol_box] at hmono
        exact hnorm.trans (hmono.trans_eq (by dsimp only [C₁]; ring))
      have h0_lim : Tendsto (fun m ↦ C₁ * periodicSlopeLP v₀ (P (φ m))) atTop (𝓝 0) := by
        simpa using hLP_tend.const_mul C₁
      exact squeeze_zero_norm' h_le h0_lim
    have hrhs_lim : Tendsto (fun m ↦
        ∫ p in Ω, velSeq m p * (θ (φ m) p + periodicSlopeLP v₀ (P (φ m))) * f p) atTop
        (𝓝 (∫ p in Ω, velLim p * vx p * f p)) := by
      have hsum := ((herr_vel.add hweak_vx).add herr_LP).congr' (Eventually.of_forall fun m ↦ by
        have hθ_m := (hθ_int_bound (φ m)).1
        have hint_a : IntegrableOn (fun p ↦ (velSeq m p - velLim p) * θ (φ m) p * f p)
            Ω volume := by
          have heq : (fun p ↦ (velSeq m p - velLim p) * θ (φ m) p * f p) =
              fun p ↦ ((velSeq m p - velLim p) * f p) * θ (φ m) p := funext fun p ↦ by ring
          rw [heq]
          exact integrableOn_mul_of_continuous_compactSupport hθ_m
            (((hvelSeq_cont m).sub hvelLim_cont).mul hf.continuous) hf_supp.mul_left
        have hint_b : IntegrableOn (fun p ↦ velLim p * θ (φ m) p * f p) Ω volume := by
          have heq : (fun p ↦ velLim p * θ (φ m) p * f p) =
              fun p ↦ (velLim p * f p) * θ (φ m) p := funext fun p ↦ by ring
          rw [heq]
          exact integrableOn_mul_of_continuous_compactSupport hθ_m
            (hvelLim_cont.mul hf.continuous) hf_supp.mul_left
        have hint_c : IntegrableOn (fun p ↦ velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p)
            Ω volume :=
          ((((hvelSeq_cont m).mul continuous_const).mul
            hf.continuous).integrable_of_hasCompactSupport hf_supp.mul_left).integrableOn
        have h12 := integral_add hint_a hint_b
        have h123 := integral_add (hint_a.add hint_b) hint_c
        dsimp only [Pi.add_apply] at h12 h123
        have htot := h123.trans
          (congrArg (· + ∫ p in Ω, velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p) h12)
        have hcongr : ∫ p in Ω,
            ((velSeq m p - velLim p) * θ (φ m) p * f p + velLim p * θ (φ m) p * f p) +
              velSeq m p * periodicSlopeLP v₀ (P (φ m)) * f p =
            ∫ p in Ω, velSeq m p * (θ (φ m) p + periodicSlopeLP v₀ (P (φ m))) * f p :=
          setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo) fun p _ ↦ by ring
        exact (htot.symm.trans hcongr))
      simpa only [zero_add, add_zero] using hsum
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hPφ_tend.eventually (eventually_ge_atTop (R + 1)))
    have hmatch : ∀ m ≥ M₀,
        (- ∫ p in Icc (-R) R ×ˢ Ioo 0 T, u (φ m) p * deriv (fun s ↦ f (p.1, s)) p.2) =
          ∫ p in Ω, velSeq m p * (θ (φ m) p + periodicSlopeLP v₀ (P (φ m))) * f p := fun m hm ↦ by
      have hPm := hM₀ m hm
      obtain ⟨hΦ_sm, hΦ_per, hΦ_supp, hΦ_eq, _, hΦ_dt⟩ :=
        contDiff_periodicLift_test hPm hR_nn hf hbound
      let Ωm : Set (ℝ × ℝ) := Ico (-P (φ m)) (P (φ m)) ×ˢ Ioo 0 T
      have hΩm_meas : MeasurableSet Ωm := measurableSet_Ico.prod measurableSet_Ioo
      have hbox_sub_Ωm : Icc (-R) R ×ˢ Ioo 0 T ⊆ Ωm :=
        prod_mono (Icc_subset_Ico (by linarith) (by linarith)) Subset.rfl
      have hΩm_sub_Ω : Ωm ⊆ Ω := prod_mono (subset_univ _) Subset.rfl
      have hlhs_eq : (- ∫ p in Ωm,
            u (φ m) p * deriv (fun s ↦ f (wrapPeriodic (P (φ m)) p.1, s)) p.2) =
          - ∫ p in Icc (-R) R ×ˢ Ioo 0 T, u (φ m) p * deriv (fun s ↦ f (p.1, s)) p.2 := by
        congr 1
        have hcg : ∫ p in Ωm, u (φ m) p * deriv (fun s ↦ f (wrapPeriodic (P (φ m)) p.1, s)) p.2 =
            ∫ p in Ωm, u (φ m) p * deriv (fun s ↦ f (p.1, s)) p.2 :=
          setIntegral_congr_fun hΩm_meas fun p hp ↦ by rw [hΦ_dt p hp]
        rw [hcg]
        exact setIntegral_restrict_eq_of_zero_outside hbox_sub_Ωm
          (measurableSet_Icc.prod measurableSet_Ioo) hΩm_meas _ fun p hp hp_not ↦ by
            have hx_out : R < |p.1| := by
              by_contra hle; exact hp_not ⟨abs_le.1 (not_lt.1 hle), hp.2⟩
            rw [hf_dt_out p.1 p.2 hx_out, mul_zero]
      have hrhs_eq : ∫ p in Ωm,
            velSeq m p * (ux (φ m) p + periodicSlopeLP v₀ (P (φ m))) *
              f (wrapPeriodic (P (φ m)) p.1, p.2) =
          ∫ p in Ω, velSeq m p * (θ (φ m) p + periodicSlopeLP v₀ (P (φ m))) * f p := by
        have hcg : ∫ p in Ωm,
              velSeq m p * (ux (φ m) p + periodicSlopeLP v₀ (P (φ m))) *
                f (wrapPeriodic (P (φ m)) p.1, p.2) =
            ∫ p in Ωm, velSeq m p * (θ (φ m) p + periodicSlopeLP v₀ (P (φ m))) * f p :=
          setIntegral_congr_fun hΩm_meas fun p hp ↦ by
            have hΦ_p : f (wrapPeriodic (P (φ m)) p.1, p.2) = f p := hΦ_eq p hp
            rw [hΦ_p]; dsimp only [θ]; simp only [hp.1, ↓reduceIte]
        rw [hcg]
        exact (setIntegral_restrict_eq_of_zero_outside hΩm_sub_Ω hΩm_meas
          (MeasurableSet.univ.prod measurableSet_Ioo) _ fun p hp hp_not ↦ by
            have hx_not : p.1 ∉ Ico (-P (φ m)) (P (φ m)) := fun hx ↦ hp_not ⟨hx, hp.2⟩
            have hnot : p ∉ tsupport f := fun hm ↦ by
              have h1 := (hbound p.1 p.2 hm).1
              exact hx_not ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
            rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]).symm
      rw [← hlhs_eq, ← hrhs_eq]
      exact hpde_k (φ m) (fun p ↦ f (wrapPeriodic (P (φ m)) p.1, p.2)) hΦ_sm hΦ_per
        ⟨δ, hδ0, hδT, hΦ_supp⟩
    exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' (eventually_atTop.2 ⟨M₀, fun m hm ↦
      (hmatch m hm).symm⟩))

/-- **Proposition 1 (`\label{prop.PMinfty}`)** for an arbitrary `(P_k, M_ℓ)`-family of periodic
distributional solutions `(u_{k,ℓ}, ux_{k,ℓ}, ut_{k,ℓ})` satisfying Theorem 2's `(P ≥ 1, M)`-uniform
regularity bounds: passes sequentially to `ℓ → ∞` then `k → ∞` (up to extracted subsequences)
to obtain a globally continuous, nondecreasing, bounded distributional transport and eikonal
solution `(v, vx)` with local `C([0, T]; L log L([-R, R]))` continuity, logarithmic modulus of
continuity, and `vx ∈ L^∞(0, T; L log L(ℝ))` with `vx ≥ 0` a.e. -/
theorem prop_PMinfty_of_periodic_family
    {T : ℝ} {K v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (hT : 0 < T)
    {M : ℕ → ℕ} (hM_pos : ∀ ℓ, 0 < M ℓ) (hM_tend : Tendsto M atTop atTop)
    {P : ℕ → ℝ} (hP_one : 1 ≤ P 0) (hP_mono : Monotone P) (hP_tend : Tendsto P atTop atTop)
    (uSeq uxSeq utSeq : ℕ → ℕ → ℝ × ℝ → ℝ)
    (hreg : ∀ k ℓ, IsPeriodicLimitRegularity (P k) (periodicSlopeLP v₀ (P k)) T
      (unifAlpha T K v₀) (unifGEBoundDx T K v₀ dv₀) (unifGEBoundDt T K v₀ dv₀)
      (unifGEBoundC T K v₀ dv₀) (periodicInitialData v₀ (P k))
      (uSeq k ℓ) (uxSeq k ℓ) (utSeq k ℓ))
    (hpde : ∀ k ℓ, IsDistributionalPeriodicSolution (P k) (periodicSlopeLP v₀ (P k)) T
      (M ℓ) K (periodicInitialData v₀ (P k)) (uSeq k ℓ) (uxSeq k ℓ)) :
    ∃ (ψ : ℕ → ℕ → ℕ) (φ : ℕ → ℕ) (u : ℕ → ℝ × ℝ → ℝ) (v vx : ℝ × ℝ → ℝ),
      (∀ k, StrictMono (ψ k)) ∧
      StrictMono φ ∧
      (∀ k, TendstoUniformly (fun j p ↦ uSeq k (ψ k j) p) (u k) atTop) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun m p ↦ u (φ m) p) v atTop
        (Icc (-R) R ×ˢ Icc 0 T)) ∧
      Continuous v ∧
      (∀ x t, v (x, t) = v (x, min (max t 0) T)) ∧
      (∀ x, v (x, 0) = v₀ x) ∧
      (∀ x t, |v (x, t)| ≤ unifAlpha T K v₀) ∧
      MemLp v ⊤ (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      (∀ t, Monotone (fun x ↦ v (x, t))) ∧
      (∀ {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
        |v (x₂, t₂) - v (x₁, t₁)| ≤
          6 * unifGEBoundC T K v₀ dv₀ * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)) ∧
      (∀ R : ℝ, ∀ t : ℝ, MemLlogL (fun x ↦ v (x, t)) (volume.restrict (Icc (-R) R))) ∧
      (∀ R : ℝ, ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦
        llogLNorm (fun x ↦ v (x, t) - v (x, t₀)) (volume.restrict (Icc (-R) R)))
        (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
      AEStronglyMeasurable vx (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      IntegrableOn vx (univ ×ˢ Ioo 0 T) volume ∧
      (∀ᵐ p ∂(volume.restrict (univ ×ˢ Ioo 0 T)), 0 ≤ vx p) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        MemLlogL (fun x ↦ vx (x, t)) volume ∧
        llogLNorm (fun x ↦ vx (x, t)) volume ≤
          1 + llogLGradEntropySumBound (unifGEBoundDx T K v₀ dv₀) *
            Real.log (1 + Real.exp 2)) ∧
      IsDistributionalTransportSolution T K v₀ v vx ∧
      IsDistributionalEikonalSolution T K v₀ v vx := by
  have hP_ge1 : ∀ k, 1 ≤ P k := fun k ↦ hP_one.trans (hP_mono (Nat.zero_le k))
  have hP_pos : ∀ k, 0 < P k := fun k ↦ lt_of_lt_of_le zero_lt_one (hP_ge1 k)
  have hdx_nn : 0 ≤ unifGEBoundDx T K v₀ dv₀ := unifGEBoundDx_nonneg hT.le K v₀ dv₀
  have hc_nn : 0 ≤ unifGEBoundC T K v₀ dv₀ := (unifGEBoundC_pos T K v₀ dv₀).le
  have hstage1 : ∀ k : ℕ, ∃ (ψk : ℕ → ℕ) (uk uxk : ℝ × ℝ → ℝ),
      StrictMono ψk ∧
      Continuous uk ∧
      (∀ x t, uk (x + 2 * P k, t) = uk (x, t)) ∧
      (∀ x t, uk (x, t) = uk (x, min (max t 0) T)) ∧
      (∀ x, uk (x, 0) = periodicInitialData v₀ (P k) x) ∧
      (∀ x t, |uk (x, t)| ≤ unifAlpha T K v₀) ∧
      (∀ t, Monotone (fun x ↦ uk (x, t) + periodicSlopeLP v₀ (P k) * x)) ∧
      (∀ {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
        |uk (x₂, t₂) - uk (x₁, t₁)| ≤
          6 * unifGEBoundC T K v₀ dv₀ * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)) ∧
      TendstoUniformly (fun j p ↦ uSeq k (ψk j) p) uk atTop ∧
      (∀ x t, uxk (x + 2 * P k, t) = uxk (x, t)) ∧
      AEStronglyMeasurable uxk (volume.restrict (Ico (-P k) (P k) ×ˢ Ioo 0 T)) ∧
      IntegrableOn uxk (Ico (-P k) (P k) ×ˢ Ioo 0 T) volume ∧
      (∀ᵐ p ∂(volume.restrict (Ico (-P k) (P k) ×ˢ Ioo 0 T)),
        0 ≤ uxk p + periodicSlopeLP v₀ (P k)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        IntegrableOn (fun x ↦ uxk (x, t)) (Ico (-P k) (P k)) volume ∧
        IntegrableOn (fun x ↦ entropyF |uxk (x, t)|) (Ico (-P k) (P k)) volume ∧
        (∫ x in Ico (-P k) (P k), |uxk (x, t)|) +
          (∫ x in Ico (-P k) (P k), entropyF |uxk (x, t)|) ≤
            llogLGradEntropySumBound (unifGEBoundDx T K v₀ dv₀)) ∧
      (∀ ψt : ℝ × ℝ → ℝ, Continuous ψt → HasCompactSupport ψt →
        Tendsto (fun j ↦ ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T, uxSeq k (ψk j) p * ψt p)
          atTop (𝓝 (∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T, uxk p * ψt p))) ∧
      (∀ φt : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φt → (∀ x t, φt (x + 2 * P k, t) = φt (x, t)) →
        (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φt (x, t) = 0) →
        ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T, uk p * deriv (fun x ↦ φt (x, p.2)) p.1 =
          - ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T, uxk p * φt p) ∧
      (∀ φt : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φt → (∀ x t, φt (x + 2 * P k, t) = φt (x, t)) →
        (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φt (x, t) = 0) →
        - ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T, uk p * deriv (fun t ↦ φt (p.1, t)) p.2 =
          ∫ p in Ico (-P k) (P k) ×ˢ Ioo 0 T,
            (periodicConv (P k) (fun z ↦ let _ : Fact (0 < 2 * P k) := ⟨by linarith [hP_pos k]⟩
              (periodicKernel K (P k) (z : AddCircle (2 * P k))).re)
              (fun y ↦ uk (y, p.2)) p.1 - 4 * kernelTailMass K (P k) * uk p) *
            (uxk p + periodicSlopeLP v₀ (P k)) * φt p) := fun k ↦
    periodic_fejer_limit_step (hP_pos k) hT (periodicSlopeLP_nonneg hv (hP_pos k))
      hdx_nn hc_nn hK hM_pos hM_tend (hreg k) (hpde k)
  choose ψ u ux hstep1 using hstage1
  obtain ⟨φ₁, v, hφ₁, hv_cont, hv_clamp, hv_unif₁⟩ :=
    exists_subseq_tendstoUniformlyOn_compact_Icc hT hc_nn
      (fun k ↦ (hstep1 k).2.1) (fun k x t ↦ (hstep1 k).2.2.2.2.2.1 x t)
      (fun k _ _ _ _ ht₁ ht₂ ↦ (hstep1 k).2.2.2.2.2.2.2.1 ht₁ ht₂)
  let Ax : ℝ := llogLGradEntropySumBound (unifGEBoundDx T K v₀ dv₀)
  have hAx_nn : 0 ≤ Ax := llogLGradEntropySumBound_nonneg hdx_nn
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 T
  let θ₁ : ℕ → ℝ × ℝ → ℝ := fun m p ↦
    if p.1 ∈ Ico (-P (φ₁ m)) (P (φ₁ m)) then ux (φ₁ m) p else 0
  have hθ₁_meas : ∀ m, AEStronglyMeasurable (θ₁ m) (volume.restrict Ω) := fun m ↦ by
    let Ωm : Set (ℝ × ℝ) := Ico (-P (φ₁ m)) (P (φ₁ m)) ×ˢ Ioo 0 T
    have hΩm_meas : MeasurableSet Ωm := measurableSet_Ico.prod measurableSet_Ioo
    have hΩm_sub : Ωm ⊆ Ω := prod_mono (subset_univ _) Subset.rfl
    have hθ_ind : ∀ p ∈ Ω, θ₁ m p = Ωm.indicator (ux (φ₁ m)) p := fun p hp ↦ by
      dsimp only [θ₁, Ωm]
      by_cases hx : p.1 ∈ Ico (-P (φ₁ m)) (P (φ₁ m))
      · simp [hx, hp.2]
      · simp [hx]
    have hind : AEStronglyMeasurable (Ωm.indicator (ux (φ₁ m))) (volume.restrict Ω) :=
      (aestronglyMeasurable_indicator_iff hΩm_meas).2 (by
        rw [Measure.restrict_restrict hΩm_meas, inter_eq_self_of_subset_left hΩm_sub]
        exact (hstep1 (φ₁ m)).2.2.2.2.2.2.2.2.2.2.1)
    exact hind.congr
      ((ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono fun p hp ↦
        (hθ_ind p hp).symm)
  have hθ₁_slice : ∀ m, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ θ₁ m (x, t)) univ volume ∧
      IntegrableOn (fun x ↦ entropyF |θ₁ m (x, t)|) univ volume ∧
      (∫ x in univ, |θ₁ m (x, t)|) + (∫ x in univ, entropyF |θ₁ m (x, t)|) ≤ Ax := fun m ↦ by
    filter_upwards [(hstep1 (φ₁ m)).2.2.2.2.2.2.2.2.2.2.2.2.2.1] with t ⟨hint, hent, hsum⟩
    have h_eq : (fun x ↦ θ₁ m (x, t)) =
        (Ico (-P (φ₁ m)) (P (φ₁ m))).indicator (fun x ↦ ux (φ₁ m) (x, t)) :=
      funext fun x ↦ by
        dsimp only [θ₁]; by_cases hx : x ∈ Ico (-P (φ₁ m)) (P (φ₁ m)) <;> simp [hx]
    have h_ent : (fun x ↦ entropyF |θ₁ m (x, t)|) =
        (Ico (-P (φ₁ m)) (P (φ₁ m))).indicator (fun x ↦ entropyF |ux (φ₁ m) (x, t)|) :=
      funext fun x ↦ by
        dsimp only [θ₁]; by_cases hx : x ∈ Ico (-P (φ₁ m)) (P (φ₁ m)) <;> simp [hx]
    have h_abs : (fun x ↦ |θ₁ m (x, t)|) =
        (Ico (-P (φ₁ m)) (P (φ₁ m))).indicator (fun x ↦ |ux (φ₁ m) (x, t)|) :=
      funext fun x ↦ by
        dsimp only [θ₁]; by_cases hx : x ∈ Ico (-P (φ₁ m)) (P (φ₁ m)) <;> simp [hx]
    refine ⟨?_, ?_, ?_⟩
    · rw [integrableOn_univ, h_eq]; exact (integrable_indicator_iff measurableSet_Ico).2 hint
    · rw [integrableOn_univ, h_ent]; exact (integrable_indicator_iff measurableSet_Ico).2 hent
    · rw [setIntegral_univ, setIntegral_univ, h_abs, h_ent,
        integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ico]
      exact hsum
  obtain ⟨φ₂, vx, hφ₂, hvx_meas, hvx_slice, hvx_test⟩ :=
    exists_subseq_weak_l1_compactness MeasurableSet.univ hT hAx_nn hθ₁_meas hθ₁_slice
  let φ : ℕ → ℕ := fun m ↦ φ₁ (φ₂ m)
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hPφ_pos : ∀ m, 0 < P (φ m) := fun m ↦ hP_pos (φ m)
  have hPφ_tend : Tendsto (fun m ↦ P (φ m)) atTop atTop := hP_tend.comp hφ.tendsto_atTop
  have hv_unif : ∀ R : ℝ, TendstoUniformlyOn (fun m p ↦ u (φ m) p) v atTop
      (Icc (-R) R ×ˢ Icc 0 T) := fun R ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.1 (hv_unif₁ R)) ε hε)
    exact eventually_atTop.2 ⟨K₀, fun m hm p hp ↦
      hK₀ (φ₂ m) (hm.trans (hφ₂.id_le m)) p hp⟩
  have hv_init : ∀ x, v (x, 0) = v₀ x := fun x ↦ by
    have hpt1 : Tendsto (fun m ↦ u (φ m) (x, 0)) atTop (𝓝 (v (x, 0))) :=
      (hv_unif |x|).tendsto_at ⟨⟨neg_abs_le x, le_abs_self x⟩, ⟨le_rfl, hT.le⟩⟩
    have hLP_tend : Tendsto (fun m ↦ periodicSlopeLP v₀ (P (φ m)) * x) atTop (𝓝 0) := by
      have hLP0 : Tendsto (fun m ↦ periodicSlopeLP v₀ (P (φ m))) atTop (𝓝 0) := by
        have hlim := (tendsto_inv_atTop_zero.comp hPφ_tend).const_mul (linftyNormReal v₀)
        rw [mul_zero] at hlim
        refine squeeze_zero (fun m ↦ periodicSlopeLP_nonneg hv (hPφ_pos m)) (fun m ↦ ?_) hlim
        simpa [div_eq_mul_inv] using periodicSlopeLP_le hv (hPφ_pos m)
      simpa using hLP0.mul_const x
    have hpt2 : Tendsto (fun m ↦ u (φ m) (x, 0)) atTop (𝓝 (v₀ x)) := by
      have hlim := (tendsto_const_nhds (x := v₀ x)).sub hLP_tend
      rw [sub_zero] at hlim
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
        (hPφ_tend.eventually (eventually_ge_atTop (|x| + 1)))
      refine hlim.congr' (eventually_atTop.2 ⟨M₀, fun m hm ↦ ?_⟩)
      have hx_mem : x ∈ Ico (-P (φ m)) (P (φ m)) := by
        have h1 := hM₀ m hm
        exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      dsimp only
      rw [(hstep1 (φ m)).2.2.2.2.1 x,
        periodicInitialData_eq_on_Ico v₀ (hPφ_pos m) hx_mem]
    exact tendsto_nhds_unique hpt1 hpt2
  have hv_linf : ∀ x t, |v (x, t)| ≤ unifAlpha T K v₀ := fun x t ↦ by
    rw [hv_clamp x t]
    let s : ℝ := min (max t 0) T
    have hs : s ∈ Icc 0 T := ⟨le_min (le_max_right t 0) hT.le, min_le_right _ _⟩
    have hpt := (hv_unif |x|).tendsto_at (x := (x, s)) ⟨⟨neg_abs_le x, le_abs_self x⟩, hs⟩
    exact le_of_tendsto hpt.abs (Eventually.of_forall fun m ↦ (hstep1 (φ m)).2.2.2.2.2.1 x s)
  have hv_memLp_top : MemLp v ⊤ (volume.restrict Ω) :=
    memLp_top_of_bound hv_cont.aestronglyMeasurable (unifAlpha T K v₀)
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hv_linf p.1 p.2)
  have hv_mono : ∀ t, Monotone (fun x ↦ v (x, t)) := fun t x₁ x₂ h12 ↦ by
    dsimp only; rw [hv_clamp x₁ t, hv_clamp x₂ t]
    let s : ℝ := min (max t 0) T
    have hs : s ∈ Icc 0 T := ⟨le_min (le_max_right t 0) hT.le, min_le_right _ _⟩
    let R : ℝ := max |x₁| |x₂|
    have hpt1 := (hv_unif R).tendsto_at (x := (x₁, s))
      ⟨⟨(neg_le_neg (le_max_left _ _)).trans (neg_abs_le x₁),
        (le_abs_self x₁).trans (le_max_left _ _)⟩, hs⟩
    have hpt2 := (hv_unif R).tendsto_at (x := (x₂, s))
      ⟨⟨(neg_le_neg (le_max_right _ _)).trans (neg_abs_le x₂),
        (le_abs_self x₂).trans (le_max_right _ _)⟩, hs⟩
    have hLP0 : Tendsto (fun m ↦ periodicSlopeLP v₀ (P (φ m))) atTop (𝓝 0) := by
      have hlim := (tendsto_inv_atTop_zero.comp hPφ_tend).const_mul (linftyNormReal v₀)
      rw [mul_zero] at hlim
      refine squeeze_zero (fun m ↦ periodicSlopeLP_nonneg hv (hPφ_pos m)) (fun m ↦ ?_) hlim
      simpa [div_eq_mul_inv] using periodicSlopeLP_le hv (hPφ_pos m)
    have ht1 : Tendsto (fun m ↦ u (φ m) (x₁, s) + periodicSlopeLP v₀ (P (φ m)) * x₁) atTop
        (𝓝 (v (x₁, s))) := by
      simpa using hpt1.add (hLP0.mul_const x₁)
    have ht2 : Tendsto (fun m ↦ u (φ m) (x₂, s) + periodicSlopeLP v₀ (P (φ m)) * x₂) atTop
        (𝓝 (v (x₂, s))) := by
      simpa using hpt2.add (hLP0.mul_const x₂)
    exact le_of_tendsto_of_tendsto' ht1 ht2 fun m ↦ (hstep1 (φ m)).2.2.2.2.2.2.1 s h12
  have hv_mod : ∀ {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |v (x₂, t₂) - v (x₁, t₁)| ≤
        6 * unifGEBoundC T K v₀ dv₀ * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|) :=
    fun {x₁ x₂ t₁ t₂} ht₁ ht₂ ↦ by
      let R : ℝ := max |x₁| |x₂|
      have hpt1 := (hv_unif R).tendsto_at (x := (x₁, t₁))
        ⟨⟨(neg_le_neg (le_max_left _ _)).trans (neg_abs_le x₁),
          (le_abs_self x₁).trans (le_max_left _ _)⟩, ht₁⟩
      have hpt2 := (hv_unif R).tendsto_at (x := (x₂, t₂))
        ⟨⟨(neg_le_neg (le_max_right _ _)).trans (neg_abs_le x₂),
          (le_abs_self x₂).trans (le_max_right _ _)⟩, ht₂⟩
      exact le_of_tendsto ((hpt2.sub hpt1).abs)
        (Eventually.of_forall fun m ↦ (hstep1 (φ m)).2.2.2.2.2.2.2.1 ht₁ ht₂)
  have hv_llogL : ∀ R : ℝ,
      (∀ t : ℝ, MemLlogL (fun x ↦ v (x, t)) (volume.restrict (Icc (-R) R))) ∧
      (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦
        llogLNorm (fun x ↦ v (x, t) - v (x, t₀)) (volume.restrict (Icc (-R) R)))
        (𝓝[Icc 0 T] t₀) (𝓝 0)) := fun R ↦
    llogLNorm_diff_tendsto_zero_of_logModulus (T := T) (C := 6 * unifGEBoundC T K v₀ dv₀)
      (mul_nonneg (by norm_num) hc_nn) hv_cont (fun x t₁ ht₁ t₂ ht₂ ↦ by
        have h := hv_mod (x₁ := x) (x₂ := x) ht₁ ht₂
        simpa [sub_self, abs_zero, logModulus_zero, zero_add, mul_assoc] using h)
      (S := Icc (-R) R) (R := R) Subset.rfl
  obtain ⟨hvx_l1_slice, hvx_llogL_slice⟩ := slice_integrableOn_of_univ_bound hvx_slice
  have hvx_int : IntegrableOn vx Ω volume :=
    integrableOn_univ_Ioo_of_slicewise_l1_bound hvx_meas hvx_l1_slice
  have hvx_nn : ∀ᵐ p ∂(volume.restrict Ω), 0 ≤ vx p := by
    refine ae_nonneg_of_forall_integral_mul_nonneg_univ_Ioo hvx_int fun ψt hψc hψs hψnn ↦ ?_
    obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).1
      (hψs.isCompact.image continuous_fst).isBounded
    let R : ℝ := max R₀ 0
    have hRx : ∀ p ∈ tsupport ψt, |p.1| ≤ R := fun p hp ↦ by
      have hmem := hR₀ ⟨p, hp, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hmem
      exact hmem.trans (le_max_left R₀ 0)
    have hψ_int : IntegrableOn ψt Ω volume :=
      (hψc.integrable_of_hasCompactSupport hψs).integrableOn
    have hLP_tend : Tendsto (fun m ↦ periodicSlopeLP v₀ (P (φ m))) atTop (𝓝 0) := by
      have hlim := (tendsto_inv_atTop_zero.comp hPφ_tend).const_mul (linftyNormReal v₀)
      rw [mul_zero] at hlim
      refine squeeze_zero (fun m ↦ periodicSlopeLP_nonneg hv (hPφ_pos m)) (fun m ↦ ?_) hlim
      simpa [div_eq_mul_inv] using periodicSlopeLP_le hv (hPφ_pos m)
    have hlim_tot : Tendsto (fun m ↦
        ∫ p in Ω, (θ₁ (φ₂ m) p + periodicSlopeLP v₀ (P (φ m))) * ψt p)
        atTop (𝓝 (∫ p in Ω, vx p * ψt p)) := by
      have hadd := (hvx_test ψt hψc hψs).add (hLP_tend.mul_const (∫ p in Ω, ψt p))
      rw [zero_mul, add_zero] at hadd
      refine hadd.congr' (Eventually.of_forall fun m ↦ ?_)
      have hθm_int : IntegrableOn (θ₁ (φ₂ m)) Ω volume := by
        let Ωm : Set (ℝ × ℝ) := Ico (-P (φ m)) (P (φ m)) ×ˢ Ioo 0 T
        have hθ_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
            IntegrableOn (fun x ↦ θ₁ (φ₂ m) (x, t)) univ volume ∧
            (∫ x in (univ : Set ℝ), |θ₁ (φ₂ m) (x, t)|) ≤ Ax := by
          filter_upwards [hθ₁_slice (φ₂ m)] with t ht
          exact ⟨ht.1, (le_add_of_nonneg_right
            (setIntegral_nonneg MeasurableSet.univ fun _ _ ↦ entropyF_nonneg _)).trans ht.2.2⟩
        exact integrableOn_univ_Ioo_of_slicewise_l1_bound (hθ₁_meas (φ₂ m)) hθ_slice
      have h1 : IntegrableOn (fun p ↦ θ₁ (φ₂ m) p * ψt p) Ω volume := by
        simpa only [mul_comm] using
          integrableOn_mul_of_continuous_compactSupport hθm_int hψc hψs
      have h2 : IntegrableOn (fun p ↦ periodicSlopeLP v₀ (P (φ m)) * ψt p) Ω volume :=
        hψ_int.const_mul _
      change (∫ p in Ω, θ₁ (φ₂ m) p * ψt p) +
          periodicSlopeLP v₀ (P (φ m)) * ∫ p in Ω, ψt p =
        ∫ p in Ω, (θ₁ (φ₂ m) p + periodicSlopeLP v₀ (P (φ m))) * ψt p
      rw [← integral_const_mul, ← integral_add h1 h2]
      exact setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo) fun p _ ↦ by ring
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hPφ_tend.eventually (eventually_ge_atTop (R + 1)))
    refine ge_of_tendsto hlim_tot (eventually_atTop.2 ⟨M₀, fun m hm ↦ ?_⟩)
    have hPm := hM₀ m hm
    refine integral_nonneg_of_ae ?_
    have hae_k := (hstep1 (φ m)).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [ae_restrict_iff' (measurableSet_Ico.prod measurableSet_Ioo)] at hae_k
    filter_upwards [ae_restrict_of_ae hae_k,
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with p hp hpΩ
    change 0 ≤ (θ₁ (φ₂ m) p + periodicSlopeLP v₀ (P (φ m))) * ψt p
    by_cases hx : p.1 ∈ Ico (-P (φ m)) (P (φ m))
    · have h1 : θ₁ (φ₂ m) p = ux (φ m) p := by
        dsimp only [θ₁]; dsimp only [φ] at hx; split_ifs; rfl
      rw [h1]
      exact mul_nonneg (hp ⟨hx, hpΩ.2⟩) (hψnn p)
    · have hnot : p ∉ tsupport ψt := fun hmem ↦ by
        have h1 := hRx p hmem
        exact hx ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hpde_trans := prop_PMinfty_pde_passage hT hAx_nn hv hK hP_ge1 hP_tend
    (fun k ↦ (hstep1 k).2.1) (fun k ↦ (hstep1 k).2.2.1) (fun k ↦ (hstep1 k).2.2.2.2.2.1)
    (fun k ↦ (hstep1 k).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun k ↦ (hstep1 k).2.2.2.2.2.2.2.2.2.2.1)
    (fun k ↦ (hstep1 k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun k ↦ (hstep1 k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    hφ hv_cont hv_linf hv_unif hvx_int (fun ψt hψc hψs ↦ hvx_test ψt hψc hψs) hv_init
  have hpde_eik := hpde_trans.toEikonal hvx_nn
  exact ⟨ψ, φ, u, v, vx, fun k ↦ (hstep1 k).1, hφ,
    fun k ↦ (hstep1 k).2.2.2.2.2.2.2.2.1, hv_unif, hv_cont, hv_clamp, hv_init, hv_linf,
    hv_memLp_top, hv_mono, hv_mod, fun R t ↦ (hv_llogL R).1 t,
    fun R t₀ ht₀ ↦ (hv_llogL R).2 t₀ ht₀, hvx_meas, hvx_int, hvx_nn, hvx_llogL_slice,
    hpde_trans, hpde_eik⟩

/-- **Proposition 1 (`\label{prop.PMinfty}`, `main.tex` lines 411–417)**: under `(H1)` and `(H2)`,
for any `T > 0`, `M_ℓ → ∞`, and `P_k → ∞` (`1 ≤ P_0`, nondecreasing), there exists a family
`(u_{k,ℓ}, ux_{k,ℓ}, ut_{k,ℓ})` of distributional periodic solutions to `\eqref{1.equPaux}`
(via `exists_distributional_periodic_solution`) converging along extracted subsequences (first
`ℓ → ∞`, then `k → ∞`) uniformly on every compact box `[-R, R] × [0, T]` to a globally
continuous, nondecreasing, bounded distributional transport and eikonal solution `(v, vx)` with
local `C([0, T]; L log L([-R, R]))` continuity, logarithmic modulus of continuity, and
`vx ∈ L^∞(0, T; L log L(ℝ))` with `vx ≥ 0` a.e. -/
theorem prop_PMinfty
    {T : ℝ} {K v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (hT : 0 < T)
    {M : ℕ → ℕ} (hM_pos : ∀ ℓ, 0 < M ℓ) (hM_tend : Tendsto M atTop atTop)
    {P : ℕ → ℝ} (hP_one : 1 ≤ P 0) (hP_mono : Monotone P) (hP_tend : Tendsto P atTop atTop) :
    ∃ (uSeq uxSeq utSeq : ℕ → ℕ → ℝ × ℝ → ℝ),
      (∀ k ℓ, IsPeriodicLimitRegularity (P k) (periodicSlopeLP v₀ (P k)) T
        (unifAlpha T K v₀) (unifGEBoundDx T K v₀ dv₀) (unifGEBoundDt T K v₀ dv₀)
        (unifGEBoundC T K v₀ dv₀) (periodicInitialData v₀ (P k))
        (uSeq k ℓ) (uxSeq k ℓ) (utSeq k ℓ)) ∧
      (∀ k ℓ, IsDistributionalPeriodicSolution (P k) (periodicSlopeLP v₀ (P k)) T
        (M ℓ) K (periodicInitialData v₀ (P k)) (uSeq k ℓ) (uxSeq k ℓ)) ∧
      ∃ (ψ : ℕ → ℕ → ℕ) (φ : ℕ → ℕ) (u : ℕ → ℝ × ℝ → ℝ) (v vx : ℝ × ℝ → ℝ),
        (∀ k, StrictMono (ψ k)) ∧
        StrictMono φ ∧
        (∀ k, TendstoUniformly (fun j p ↦ uSeq k (ψ k j) p) (u k) atTop) ∧
        (∀ R : ℝ, TendstoUniformlyOn (fun m p ↦ u (φ m) p) v atTop
          (Icc (-R) R ×ˢ Icc 0 T)) ∧
        Continuous v ∧
        (∀ x t, v (x, t) = v (x, min (max t 0) T)) ∧
        (∀ x, v (x, 0) = v₀ x) ∧
        (∀ x t, |v (x, t)| ≤ unifAlpha T K v₀) ∧
        MemLp v ⊤ (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
        (∀ t, Monotone (fun x ↦ v (x, t))) ∧
        (∀ {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
          |v (x₂, t₂) - v (x₁, t₁)| ≤
            6 * unifGEBoundC T K v₀ dv₀ * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)) ∧
        (∀ R : ℝ, ∀ t : ℝ, MemLlogL (fun x ↦ v (x, t)) (volume.restrict (Icc (-R) R))) ∧
        (∀ R : ℝ, ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦
          llogLNorm (fun x ↦ v (x, t) - v (x, t₀)) (volume.restrict (Icc (-R) R)))
          (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
        AEStronglyMeasurable vx (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
        IntegrableOn vx (univ ×ˢ Ioo 0 T) volume ∧
        (∀ᵐ p ∂(volume.restrict (univ ×ˢ Ioo 0 T)), 0 ≤ vx p) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          MemLlogL (fun x ↦ vx (x, t)) volume ∧
          llogLNorm (fun x ↦ vx (x, t)) volume ≤
            1 + llogLGradEntropySumBound (unifGEBoundDx T K v₀ dv₀) *
              Real.log (1 + Real.exp 2)) ∧
        IsDistributionalTransportSolution T K v₀ v vx ∧
        IsDistributionalEikonalSolution T K v₀ v vx := by
  have hP_ge1 : ∀ k, 1 ≤ P k := fun k ↦ hP_one.trans (hP_mono (Nat.zero_le k))
  have hP_pos : ∀ k, 0 < P k := fun k ↦ lt_of_lt_of_le zero_lt_one (hP_ge1 k)
  have hex : ∀ k ℓ, ∃ uLim uxLim utLim : ℝ × ℝ → ℝ,
      IsPeriodicLimitRegularity (P k) (periodicSlopeLP v₀ (P k)) T (unifAlpha T K v₀)
        (unifGEBoundDx T K v₀ dv₀) (unifGEBoundDt T K v₀ dv₀) (unifGEBoundC T K v₀ dv₀)
        (periodicInitialData v₀ (P k)) uLim uxLim utLim ∧
      IsDistributionalPeriodicSolution (P k) (periodicSlopeLP v₀ (P k)) T (M ℓ) K
        (periodicInitialData v₀ (P k)) uLim uxLim := fun k ℓ ↦
    exists_distributional_periodic_solution hv hK
      ((isPeriodicParamsH3_iff (P k) (M ℓ)).2 ⟨hP_pos k, hM_pos ℓ⟩) (hP_ge1 k) hT
  let uSeq : ℕ → ℕ → ℝ × ℝ → ℝ := fun k ℓ ↦ Classical.choose (hex k ℓ)
  let uxSeq : ℕ → ℕ → ℝ × ℝ → ℝ := fun k ℓ ↦ Classical.choose (Classical.choose_spec (hex k ℓ))
  let utSeq : ℕ → ℕ → ℝ × ℝ → ℝ := fun k ℓ ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex k ℓ)))
  have hreg : ∀ k ℓ, IsPeriodicLimitRegularity (P k) (periodicSlopeLP v₀ (P k)) T
      (unifAlpha T K v₀) (unifGEBoundDx T K v₀ dv₀) (unifGEBoundDt T K v₀ dv₀)
      (unifGEBoundC T K v₀ dv₀) (periodicInitialData v₀ (P k))
      (uSeq k ℓ) (uxSeq k ℓ) (utSeq k ℓ) := fun k ℓ ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex k ℓ)))).1
  have hpde : ∀ k ℓ, IsDistributionalPeriodicSolution (P k) (periodicSlopeLP v₀ (P k)) T
      (M ℓ) K (periodicInitialData v₀ (P k)) (uSeq k ℓ) (uxSeq k ℓ) := fun k ℓ ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex k ℓ)))).2
  exact ⟨uSeq, uxSeq, utSeq, hreg, hpde,
    prop_PMinfty_of_periodic_family hv hK hT hM_pos hM_tend hP_one hP_mono hP_tend
      uSeq uxSeq utSeq hreg hpde⟩

end Papers.arxiv_2501_18428

