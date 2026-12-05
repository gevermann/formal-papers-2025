module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Kernel Moment, Riemann-Sum, and Denominator Lower Bounds for Locally Stationary FTS

This module proves the quantitative kernel-moment and denominator bounds supporting Nadaraya–Watson
conditional distribution estimation for locally stationary functional time series under standard
Lean axioms.

## Main declarations

1. **Vogt's time-kernel Riemann-sum bounds** (`abs_timeKernel_riemann_sum_sub_one_le`,
   `timeKernel_riemann_sum_le`, `timeKernel_riemann_sum_ge`, `timeKernel_riemann_sum_le_const`):
   for `u ∈ interiorTimeInterval C₁ h` (`I_h = [C₁ h, 1 - C₁ h]`),
   `|(1 / (T * h)) * ∑_{a < T} K₁((u - (a+1)/T) / h) - 1| ≤ 2 * L₁ * (C₁ / (T h) + 1 / (T² h²))`.
2. **Ferraty–Vieu small-ball integral identity and lower bound**
   (`integral_scaledKernel_typeII_eq_neg_integral_deriv_mul_smallBall`,
   `integral_scaledKernel_typeII_ge`): Fubini's theorem on `[0, 1] × ℋ` combined with the FTC for
   `K₂(r) = -∫_r^1 K₂'(s) ds` gives `𝔼[K_{h,2}(dist x Z)] = -∫₀¹ K₂'(s) P(dist x Z ≤ s h) ds`
   and hence `(-C₂') * C_low * c_φ * φ(h) * ψ(x) ≤ 𝔼[K_{h,2}(dist x X_a(u))]`.
3. **Spatial kernel moments and conditional bias** (`expected_kernel2_sub_le`,
   `expected_kernel2_stat_le`, `expected_kernel2_le`, `expected_kernel_mul_indicator_sub_cdf_le`):
   local-stationarity `O(1 / (T h))` perturbation of the spatial kernel expectation, upper bound
   `O(1 / (T h) + φ(h) ψ(x))`, and conditional-CDF bias bound.
4. **Denominator expectation lower bounds and reciprocal tail reduction**
   (`expected_nwJ_sub_stat_le`, `expected_nwJ_stat_ge`, `expected_nwJ_ge_of_errors`,
   `expected_nwJ_eventually_ge`, `nwJ_inv_tail_le`): asymptotic positivity of `𝔼[J_{t,T}]` and
   reduction of reciprocal tails to centered denominator deviations (combined with Davydov
   $\beta$-mixing variance bounds in `DenominatorOp.lean`).

## Source correspondence

Corresponds to `wasslsfts.tex` (`arXiv:2504.06453v1`):
* Appendix B & Appendix C.1, Proposition 3(i)–(iii) (`\label{Lemma: E of K2}`, lines 810–820,
  949–995).
* Appendix C.2, Vogt's Lemma B.2 Riemann-sum bound (`\label{eqn: O1 sum}`, lines 1029–1036)
  and Ferraty–Vieu Eq. (4.3) (`lines 1043–1050`).
* Appendix B & Appendix C.2, Proposition 4 mean decomposition (`\label{lemma: J1 is Op(1)}`,
  lines 822–827, 997–1051).

## Formalization notes

See `README.md#formalization-notes` for documented refinements to the `U_{t,T}` moment exponent
(`ρ ≥ 1`), spatial kernel bound `K₂(0)`, and `HasVolumetricSmallBall`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Vogt's Time-Kernel Riemann Sum Estimate -/

section VogtRiemannSum

/-- For `h > 0`, `|v| > C₁ * h` implies `scaledKernel K₁ h v = 0`. -/
theorem scaledKernel_eq_zero_of_abs_gt {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ}
    (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁) {h : ℝ} (hh : 0 < h) {v : ℝ} (hv : C₁ * h < |v|) :
    scaledKernel K₁ h v = 0 := by
  rw [scaledKernel_apply]; apply hK₁.support_subset
  rw [abs_div, abs_of_pos hh]; exact (lt_div_iff₀ hh).mpr hv

private lemma card_filter_active_cells_le {T : ℕ} (hT : 1 ≤ T) {C₁ h u : ℝ}
    (hC₁ : 0 < C₁) (hh : 0 < h) :
    ((Finset.univ.filter fun a : Fin T ↦
      (a : ℝ) / (T : ℝ) ≤ u + C₁ * h ∧ u - C₁ * h ≤ rescaledTime T a).card : ℝ) ≤
      2 * C₁ * (T : ℝ) * h + 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let L : ℝ := (u - C₁ * h) * (T : ℝ) - 1
  let U : ℝ := (u + C₁ * h) * (T : ℝ)
  set S : Finset (Fin T) := Finset.univ.filter fun a : Fin T ↦
    (a : ℝ) / (T : ℝ) ≤ u + C₁ * h ∧ u - C₁ * h ≤ rescaledTime T a
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [hS, Finset.card_empty, Nat.cast_zero]; positivity
  · let a₀ : Fin T := S.min' hS
    let a₁ : Fin T := S.max' hS
    have ha₀_mem : a₀ ∈ S := Finset.min'_mem S hS
    have ha₁_mem : a₁ ∈ S := Finset.max'_mem S hS
    have ha₀_le : L ≤ (a₀ : ℝ) := by
      have ha := (Finset.mem_filter.mp ha₀_mem).2.2
      rw [rescaledTime_def, le_div_iff₀ hT_pos] at ha; linarith
    have ha₁_le : (a₁ : ℝ) ≤ U := by
      have ha := (Finset.mem_filter.mp ha₁_mem).2.1
      rwa [div_le_iff₀ hT_pos] at ha
    have hsub : S ⊆ Finset.Icc a₀ a₁ := fun a ha ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le S a ha, Finset.le_max' S a ha⟩
    have hcard_nat : S.card ≤ a₁.1 - a₀.1 + 1 := by
      refine (Finset.card_le_card hsub).trans ?_
      have hinj : Function.Injective (fun a : Fin T ↦ a.1) := Fin.val_injective
      rw [← Finset.card_image_of_injective (Finset.Icc a₀ a₁) hinj]
      refine (Finset.card_le_card (t := Finset.Icc a₀.1 a₁.1) fun x hx ↦ ?_).trans ?_
      · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
        exact Finset.mem_Icc.mpr ⟨Fin.le_def.mp ha1, Fin.le_def.mp ha2⟩
      · rw [Nat.card_Icc]; omega
    have hcard_real : (S.card : ℝ) ≤ (a₁ : ℝ) - (a₀ : ℝ) + 1 := by
      have ha01 : a₀.1 ≤ a₁.1 := (Finset.min'_le S a₁ ha₁_mem : a₀ ≤ a₁)
      have hcast : ((a₁.1 - a₀.1 + 1 : ℕ) : ℝ) = (a₁ : ℝ) - (a₀ : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub ha01, Nat.cast_one]
      exact (Nat.cast_le.mpr hcard_nat).trans_eq hcast
    calc (S.card : ℝ) ≤ (a₁ : ℝ) - (a₀ : ℝ) + 1 := hcard_real
      _ ≤ U - L + 1 := by linarith
      _ = 2 * C₁ * (T : ℝ) * h + 2 := by simp only [L, U]; ring

/-- Explicit Vogt-style Riemann-sum discretization bound on `interiorTimeInterval C₁ h`:
`|(1 / (T * h)) ∑_{a < T} K₁((u - (a+1)/T) / h) - 1| ≤ 2 * L₁ * (C₁ / (T * h) + 1 / (T² * h²))`. -/
theorem abs_timeKernel_riemann_sum_sub_one_le {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ}
    (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁) {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh : 0 < h)
    {u : ℝ} (hu : u ∈ interiorTimeInterval C₁ h) :
    |(1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) - 1| ≤
      2 * L₁ * (C₁ / ((T : ℝ) * h) + 1 / ((T : ℝ) ^ 2 * h ^ 2)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hL₁_nn : 0 ≤ L₁ := hK₁.L₁_nonneg
  let g : ℝ → ℝ := fun v ↦ (1 / h) * K₁ ((u - v) / h)
  have hg_int : Integrable g volume := by
    have hcomp : Integrable (fun v ↦ K₁ (u / h - v / h)) volume :=
      (hK₁.integrable.comp_sub_left (u / h)).comp_div hh.ne'
    exact (hcomp.congr (Eventually.of_forall fun v ↦ by rw [sub_div])).const_mul (1 / h)
  have hg_eq_one : ∫ v in Set.Icc (0 : ℝ) 1, g v = 1 := by
    have hsupp : ∀ v ∉ Set.Icc (0 : ℝ) 1, g v = 0 := fun v hv ↦ by
      have hgt : C₁ < |(u - v) / h| := by
        rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
        rcases lt_or_ge v 0 with hv0 | hv0
        · exact lt_of_lt_of_le (by linarith [hu.1]) (le_abs_self _)
        · have h1 : 1 < v := lt_of_not_ge fun hv1 ↦ hv ⟨hv0, hv1⟩
          have hsub : C₁ * h < v - u := by linarith [hu.2]
          exact lt_of_lt_of_le hsub (by rw [abs_sub_comm]; exact le_abs_self _)
      simp [g, hK₁.support_subset _ hgt]
    have hfull : (∫ v in Set.Icc (0 : ℝ) 1, g v) = ∫ v : ℝ, g v := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ Set.Icc (0 : ℝ) 1
      · simp [hv]
      · simp [hv, hsupp v hv]
    rw [hfull]
    calc ∫ v : ℝ, (1 / h) * K₁ ((u - v) / h)
        = (1 / h) * ∫ v : ℝ, K₁ (u / h - v / h) := by
            rw [integral_const_mul]; congr 2; ext v; rw [sub_div]
      _ = (1 / h) * (|h| • ∫ z : ℝ, K₁ (u / h - z)) := by
            rw [MeasureTheory.Measure.integral_comp_div (fun z ↦ K₁ (u / h - z)) h]
      _ = 1 := by
            rw [smul_eq_mul, abs_of_pos hh, one_div, inv_mul_cancel_left₀ hh.ne']
            simpa using (MeasureTheory.integral_sub_left_eq_self K₁ volume (u / h)).trans
              hK₁.integral_eq_one
  have hg_Ioc : ∫ v in Set.Ioc (0 : ℝ) 1, g v = 1 := by
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc, hg_eq_one]
  let cell : Fin T → Set ℝ := fun a ↦ Set.Ioc ((a : ℝ) / (T : ℝ)) (rescaledTime T a)
  have hcell_meas : ∀ a : Fin T, MeasurableSet (cell a) := fun _ ↦ measurableSet_Ioc
  have hcell_disj : Pairwise (fun a b : Fin T ↦ Disjoint (cell a) (cell b)) := fun a b hab ↦ by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      have hle : rescaledTime T a ≤ (b : ℝ) / (T : ℝ) := by
        rw [rescaledTime_def]; gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
      exact not_lt_of_ge (hv₁.2.trans hle) hv₂.1
    · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      have hle : rescaledTime T b ≤ (a : ℝ) / (T : ℝ) := by
        rw [rescaledTime_def]; gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
      exact not_lt_of_ge (hv₂.2.trans hle) hv₁.1
  have hcell_union : (⋃ a : Fin T, cell a) = Set.Ioc (0 : ℝ) 1 := by
    ext v; simp only [Set.mem_iUnion, Set.mem_Ioc, cell, rescaledTime_def]
    constructor
    · rintro ⟨a, ha1, ha2⟩
      exact ⟨lt_of_le_of_lt (by positivity) ha1,
        ha2.trans ((div_le_one hT_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt a.isLt))⟩
    · rintro ⟨hv0, hv1⟩
      have hvt : 0 < v * (T : ℝ) := mul_pos hv0 hT_pos
      have hvle : v * (T : ℝ) ≤ (T : ℝ) := (mul_le_iff_le_one_left hT_pos).mpr hv1
      let k : ℕ := ⌈v * (T : ℝ)⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈v * (T : ℝ)⌉₊ := Nat.ceil_pos.mpr hvt
      have hceil_le : ⌈v * (T : ℝ)⌉₊ ≤ T := Nat.ceil_le.mpr (by exact_mod_cast hvle)
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · rw [div_lt_iff₀ hT_pos, show (k : ℝ) = (⌈v * (T : ℝ)⌉₊ : ℝ) - 1 by
          simp [k, Nat.cast_sub hceil_pos]]
        by_contra hnot; push Not at hnot
        have hle_ceil : ⌈v * (T : ℝ)⌉₊ ≤ ⌈v * (T : ℝ)⌉₊ - 1 := Nat.ceil_le.mpr (by
          rw [Nat.cast_sub hceil_pos, Nat.cast_one]; exact hnot)
        omega
      · rw [le_div_iff₀ hT_pos, show ((k : ℕ) + 1 : ℝ) = (⌈v * (T : ℝ)⌉₊ : ℝ) by
          simp [k]; norm_cast; omega]
        exact Nat.le_ceil _
  have hsum_int : (∑ a : Fin T, ∫ v in cell a, g v) = 1 := by
    rw [← MeasureTheory.integral_iUnion_fintype hcell_meas hcell_disj
        (fun a ↦ hg_int.integrableOn),
      hcell_union, hg_Ioc]
  have hcell_vol : ∀ a : Fin T, volume.real (cell a) = 1 / (T : ℝ) := fun a ↦ by
    simp only [cell, Measure.real, Real.volume_Ioc, rescaledTime_def]
    rw [show ((a : ℕ) + 1 : ℝ) / (T : ℝ) - (a : ℝ) / (T : ℝ) = 1 / (T : ℝ) by ring,
      ENNReal.toReal_ofReal (by positivity)]
  have hcell_fin : ∀ a : Fin T, volume (cell a) ≠ ∞ := fun a ↦ by
    simp [cell, Real.volume_Ioc]
  have hLHS : (1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) =
      ∑ a : Fin T, ∫ _ in cell a, g (rescaledTime T a) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [setIntegral_const, hcell_vol a, smul_eq_mul, scaledKernel_apply]; simp only [g]; ring
  have hLHS_sub : (1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) - 1 =
      ∑ a : Fin T, ((∫ _ in cell a, g (rescaledTime T a)) - (∫ v in cell a, g v)) := by
    rw [hLHS, ← hsum_int, ← Finset.sum_sub_distrib]
  rw [hLHS_sub]
  let suppSet : Finset (Fin T) :=
    Finset.univ.filter fun a : Fin T ↦
      (a : ℝ) / (T : ℝ) ≤ u + C₁ * h ∧ u - C₁ * h ≤ rescaledTime T a
  have hterm_zero : ∀ a : Fin T, a ∉ suppSet →
      (∫ _ in cell a, g (rescaledTime T a)) - (∫ v in cell a, g v) = 0 := fun a ha ↦ by
    simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at ha
    have hga : g (rescaledTime T a) = 0 := by
      simp only [g]; rw [hK₁.support_subset _ ?_]; · simp
      rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
      rcases ha with h1 | h2
      · have hle_res : (a : ℝ) / (T : ℝ) ≤ rescaledTime T a := by
          rw [rescaledTime_def]; gcongr; linarith
        have hlt : C₁ * h < rescaledTime T a - u := by linarith
        exact lt_of_lt_of_le hlt (by rw [abs_sub_comm]; exact le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have hgv : Set.EqOn g 0 (cell a) := fun v hv ↦ by
      simp only [g, Pi.zero_apply]; rw [hK₁.support_subset _ ?_]; · simp
      rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
      rcases ha with h1 | h2
      · have hlt : C₁ * h < v - u := by linarith [hv.1]
        exact lt_of_lt_of_le hlt (by rw [abs_sub_comm]; exact le_abs_self _)
      · exact lt_of_lt_of_le (by linarith [hv.2]) (le_abs_self _)
    rw [setIntegral_const, hga, smul_zero, setIntegral_eq_zero_of_forall_eq_zero hgv, sub_zero]
  have hterm_bound : ∀ a : Fin T,
      |(∫ _ in cell a, g (rescaledTime T a)) - (∫ v in cell a, g v)| ≤
        L₁ / ((T : ℝ) ^ 2 * h ^ 2) := fun a ↦ by
    have hc_int : IntegrableOn (fun _ : ℝ ↦ g (rescaledTime T a)) (cell a) volume :=
      integrableOn_const (hs := hcell_fin a)
    rw [← integral_sub hc_int hg_int.integrableOn]
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_mono_on (hc_int.sub hg_int.integrableOn).abs
      (integrableOn_const (C := L₁ / ((T : ℝ) * h ^ 2)) (hs := hcell_fin a))
      (hcell_meas a) fun v hv ↦ ?_).trans_eq ?_
    · have hdiff : |rescaledTime T a - v| ≤ 1 / (T : ℝ) := by
        have hv1 : (a : ℝ) / (T : ℝ) < v := hv.1
        have hv2 : v ≤ rescaledTime T a := hv.2
        have hstep : rescaledTime T a - (a : ℝ) / (T : ℝ) = 1 / (T : ℝ) := by
          rw [rescaledTime_def]; ring
        rw [abs_of_nonneg (sub_nonneg.mpr hv2)]; linarith
      calc |g (rescaledTime T a) - g v|
          = (1 / h) * |K₁ ((u - rescaledTime T a) / h) - K₁ ((u - v) / h)| := by
              simp only [g, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hh)]
        _ ≤ (1 / h) * (L₁ * |(u - rescaledTime T a) / h - (u - v) / h|) :=
              mul_le_mul_of_nonneg_left (hK₁.lipschitz _ _) (by positivity)
        _ = (L₁ / h ^ 2) * |rescaledTime T a - v| := by
              rw [← sub_div, abs_div, abs_of_pos hh, show u - rescaledTime T a - (u - v) =
                -(rescaledTime T a - v) by ring, abs_neg]; ring
        _ ≤ (L₁ / h ^ 2) * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = L₁ / ((T : ℝ) * h ^ 2) := by ring
    · rw [setIntegral_const, hcell_vol a, smul_eq_mul]; ring
  rw [← Finset.sum_subset (Finset.subset_univ suppSet) fun a _ ha ↦ hterm_zero a ha]
  calc |∑ a ∈ suppSet, ((∫ _ in cell a, g (rescaledTime T a)) - (∫ v in cell a, g v))|
      ≤ ∑ a ∈ suppSet, |(∫ _ in cell a, g (rescaledTime T a)) - (∫ v in cell a, g v)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ suppSet, L₁ / ((T : ℝ) ^ 2 * h ^ 2) := Finset.sum_le_sum fun a _ ↦ hterm_bound a
    _ = (suppSet.card : ℝ) * (L₁ / ((T : ℝ) ^ 2 * h ^ 2)) := by simp
    _ ≤ (2 * C₁ * (T : ℝ) * h + 2) * (L₁ / ((T : ℝ) ^ 2 * h ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (card_filter_active_cells_le hT hK₁.C₁_pos hh) (by positivity)
    _ = 2 * L₁ * (C₁ / ((T : ℝ) * h) + 1 / ((T : ℝ) ^ 2 * h ^ 2)) := by field_simp

/-- Uniform upper bound `(1 / (T * h)) * ∑_{a < T} K₁((u - (a+1)/T) / h) ≤ 1 + err(T, h)` on
`interiorTimeInterval C₁ h`. -/
theorem timeKernel_riemann_sum_le {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ}
    (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁) {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh : 0 < h)
    {u : ℝ} (hu : u ∈ interiorTimeInterval C₁ h) :
    (1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) ≤
      1 + 2 * L₁ * (C₁ / ((T : ℝ) * h) + 1 / ((T : ℝ) ^ 2 * h ^ 2)) := by
  linarith [(abs_sub_le_iff.mp (abs_timeKernel_riemann_sum_sub_one_le hK₁ hT hh hu)).1]

/-- Uniform lower bound `1 - err(T, h) ≤ (1 / (T * h)) * ∑_{a < T} K₁((u - (a+1)/T) / h)` on
`interiorTimeInterval C₁ h`. -/
theorem timeKernel_riemann_sum_ge {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ}
    (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁) {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh : 0 < h)
    {u : ℝ} (hu : u ∈ interiorTimeInterval C₁ h) :
    1 - 2 * L₁ * (C₁ / ((T : ℝ) * h) + 1 / ((T : ℝ) ^ 2 * h ^ 2)) ≤
      (1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) := by
  linarith [(abs_sub_le_iff.mp (abs_timeKernel_riemann_sum_sub_one_le hK₁ hT hh hu)).2]

/-- Uniform global upper bound: for every `u ∈ ℝ` and every `h > 0`,
`(1 / (T * h)) * ∑_{a < T} K₁((u - (a+1)/T) / h) ≤ L₁ * C₁ * (2 * C₁ + 2 / (T * h))`. -/
theorem timeKernel_riemann_sum_le_const {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ}
    (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁) {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh : 0 < h)
    (u : ℝ) :
    (1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) ≤
      L₁ * C₁ * (2 * C₁ + 2 / ((T : ℝ) * h)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTh_pos : 0 < (T : ℝ) * h := mul_pos hT_pos hh
  let suppSet : Finset (Fin T) :=
    Finset.univ.filter fun a : Fin T ↦
      (a : ℝ) / (T : ℝ) ≤ u + C₁ * h ∧ u - C₁ * h ≤ rescaledTime T a
  have hzero : ∀ a : Fin T, a ∉ suppSet → scaledKernel K₁ h (u - rescaledTime T a) = 0 := by
    intro a ha
    simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at ha
    apply scaledKernel_eq_zero_of_abs_gt hK₁ hh
    rcases ha with h1 | h2
    · have hle_res : (a : ℝ) / (T : ℝ) ≤ rescaledTime T a := by
        rw [rescaledTime_def]; gcongr; linarith
      have hlt : C₁ * h < rescaledTime T a - u := by linarith
      exact lt_of_lt_of_le hlt (by rw [abs_sub_comm]; exact le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [← Finset.sum_subset (Finset.subset_univ suppSet) fun a _ ha ↦ hzero a ha]
  calc (1 / ((T : ℝ) * h)) * ∑ a ∈ suppSet, scaledKernel K₁ h (u - rescaledTime T a)
      ≤ (1 / ((T : ℝ) * h)) * ∑ _ ∈ suppSet, L₁ * C₁ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hK₁.le_mul _) (by positivity)
    _ = (suppSet.card : ℝ) * (L₁ * C₁) / ((T : ℝ) * h) := by simp; ring
    _ ≤ (2 * C₁ * (T : ℝ) * h + 2) * (L₁ * C₁) / ((T : ℝ) * h) := by
          gcongr
          · exact mul_nonneg hK₁.L₁_nonneg hK₁.C₁_pos.le
          · exact card_filter_active_cells_le hT hK₁.C₁_pos hh
    _ = L₁ * C₁ * (2 * C₁ + 2 / ((T : ℝ) * h)) := by field_simp

end VogtRiemannSum

/-! ### 2. Ferraty–Vieu Small-Ball Kernel Integral Identity and Lower Bound -/

section FerratyVieuSmallBall

private lemma hasDerivWithinAt_Ioi_of_mem_Ioo {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ r s : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂) (hr : 0 ≤ r) (hs : s ∈ Set.Ioo r 1) :
    HasDerivWithinAt K₂ (K₂' s) (Set.Ioi s) s := by
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ioi s] s :=
    nhdsWithin_le_nhds (Icc_mem_nhds (hr.trans_lt hs.1) hs.2)
  exact (hK₂.hasDerivWithinAt s ⟨hr.trans hs.1.le, hs.2.le⟩).mono_of_mem_nhdsWithin hmem

private lemma continuousOn_Icc_of_typeII {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ r : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn K₂ (Set.Icc r 1) := fun s hs ↦
  ((hK₂.hasDerivWithinAt s ⟨hr.1.trans hs.1, hs.2⟩).continuousWithinAt).mono
    (Set.Icc_subset_Icc_left hr.1)

/-- `K₂'` agrees with `deriv K₂` on `(0, 1)`, hence is automatically a.e. strongly measurable on
`[0, 1]` with respect to Lebesgue measure. -/
theorem IsTypeIISpaceKernel.aestronglyMeasurable_deriv {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂) :
    AEStronglyMeasurable K₂' (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hae : deriv K₂ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] K₂' := by
    have hIoo : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_iff.mpr (show volume {s : ℝ | ¬ s ≠ 0} = 0 by simp),
        ae_iff.mpr (show volume {s : ℝ | ¬ s ≠ 1} = 0 by simp)] with s hs0 hs1 hs
      exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
    filter_upwards [hIoo] with s hs
    exact ((hK₂.hasDerivWithinAt s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).deriv
  exact (aemeasurable_deriv K₂ (volume.restrict (Set.Icc (0 : ℝ) 1))).aestronglyMeasurable.congr hae

/-- `K₂'` is bounded and a.e. strongly measurable on `[0, 1]`, hence interval-integrable on
`[0, 1]`. -/
theorem IsTypeIISpaceKernel.intervalIntegrable_deriv {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂) :
    IntervalIntegrable K₂' volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine (integrableOn_const (C := max |C₁'| |C₂'|) measure_Icc_lt_top.ne).mono'
    hK₂.aestronglyMeasurable_deriv ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_le]
  have hlo := hK₂.deriv_lower s hs
  have hhi := hK₂.deriv_upper s hs
  exact ⟨by linarith [neg_abs_le C₁', le_max_left |C₁'| |C₂'|],
    by linarith [le_abs_self C₂', le_max_right |C₁'| |C₂'|]⟩

/-- FTC representation for a Type-II kernel: `K₂ r = ∫ s in Set.Icc r 1, (-K₂' s)` for
`r ∈ [0, 1]`. -/
theorem IsTypeIISpaceKernel.eq_setIntegral_Icc_neg_deriv {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    K₂ r = ∫ s in Set.Icc r 1, (-K₂' s) := by
  have hint_01 : IntervalIntegrable K₂' volume 0 1 := hK₂.intervalIntegrable_deriv
  have hint_r1 : IntervalIntegrable K₂' volume r 1 :=
    hint_01.mono_set (by
      rw [Set.uIcc_of_le hr.2, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left hr.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.2
    (continuousOn_Icc_of_typeII hK₂ hr)
    (fun s hs ↦ hasDerivWithinAt_Ioi_of_mem_Ioo hK₂ hr.1 hs) hint_r1
  rw [hK₂.zero_at_one, zero_sub, intervalIntegral.integral_of_le hr.2,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hftc
  rw [integral_neg, hftc, neg_neg]

/-- Layer-cake small-ball identity for a Type-II kernel and any Borel probability law `P` on `ℋ`:
`∫ z, K₂ (dist x z / h) ∂P = ∫ s in Set.Icc (0 : ℝ) 1, (-K₂' s) * P.real {z | dist x z ≤ s * h}`. -/
theorem integral_scaledKernel_typeII_eq_neg_integral_deriv_mul_smallBall
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (P : Measure ℋ) [IsProbabilityMeasure P] (x : ℋ) {h : ℝ} (hh : 0 < h) :
    ∫ z : ℋ, scaledKernel K₂ h (dist x z) ∂P =
      ∫ s in Set.Icc (0 : ℝ) 1, (-K₂' s) * P.real {z : ℋ | dist x z ≤ s * h} := by
  let μs : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let Φ : ℋ → ℝ → ℝ := fun z s ↦ if dist x z ≤ s * h then -K₂' s else 0
  have hdist_meas' : Measurable (fun z : ℋ ↦ dist x z) :=
    (continuous_const.dist continuous_id).measurable
  have hset_meas : MeasurableSet {p : ℋ × ℝ | dist x p.1 ≤ p.2 * h} :=
    measurableSet_le (hdist_meas'.comp measurable_fst) (measurable_snd.mul_const h)
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (P.prod μs) := by
    have hK'_prod : AEStronglyMeasurable (fun p : ℋ × ℝ ↦ -K₂' p.2) (P.prod μs) :=
      hK₂.aestronglyMeasurable_deriv.neg.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact (hK'_prod.indicator hset_meas).congr (Eventually.of_forall fun p ↦ by
      simp [Φ, Function.uncurry, Set.indicator_apply])
  have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs]⟩
  have hbound : ∀ᵐ p ∂(P.prod μs), ‖Function.uncurry Φ p‖ ≤ max |C₁'| |C₂'| := by
    have hs_ae : ∀ᵐ s ∂μs, ∀ z : ℋ, ‖Φ z s‖ ≤ max |C₁'| |C₂'| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs z
      rw [Real.norm_eq_abs]; dsimp [Φ]
      split_ifs
      · rw [abs_neg, abs_le]
        exact ⟨by linarith [hK₂.deriv_lower s hs, neg_abs_le C₁', le_max_left |C₁'| |C₂'|],
          by linarith [hK₂.deriv_upper s hs, le_abs_self C₂', le_max_right |C₁'| |C₂'|]⟩
      · simp
    exact (Measure.quasiMeasurePreserving_snd (μ := P) (ν := μs)).ae hs_ae |>.mono
      fun p hp ↦ hp p.1
  have hΦ_int : Integrable (Function.uncurry Φ) (P.prod μs) :=
    (integrable_const (max |C₁'| |C₂'|)).mono' hΦ_meas hbound
  have hswap := MeasureTheory.integral_integral_swap hΦ_int
  have hLHS_eq : (∫ z : ℋ, ∫ s : ℝ, Φ z s ∂μs ∂P) =
      ∫ z : ℋ, scaledKernel K₂ h (dist x z) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change (∫ s in Set.Icc (0 : ℝ) 1, Φ z s) = scaledKernel K₂ h (dist x z)
    rw [scaledKernel_apply]
    by_cases hz : dist x z / h ≤ 1
    · have h0r : dist x z / h ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg hh.le, hz⟩
      rw [hK₂.eq_setIntegral_Icc_neg_deriv h0r]
      have hset : (Set.Icc (dist x z / h) 1) =
          Set.Icc (0 : ℝ) 1 ∩ {s : ℝ | dist x z ≤ s * h} := by
        ext s; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [div_le_iff₀ hh]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨nonneg_of_mul_nonneg_left (dist_nonneg.trans h1) hh, h2⟩, h1⟩,
          fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
      have hm_s : MeasurableSet {s : ℝ | dist x z ≤ s * h} :=
        measurableSet_le measurable_const (measurable_id.mul_const h)
      rw [hset, ← MeasureTheory.setIntegral_indicator hm_s]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp [Φ, Set.indicator_apply]
    · push Not at hz
      have hK0 : K₂ (dist x z / h) = 0 := hK₂.support_subset _ fun hm ↦ not_le_of_gt hz hm.2
      rw [hK0]
      refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
      have hnot : ¬ (dist x z ≤ s * h) := fun hle ↦
        not_lt_of_ge (((div_le_iff₀ hh).mpr hle).trans hs.2) hz
      simp [Φ, hnot]
  have hRHS_eq : (∫ s : ℝ, ∫ z : ℋ, Φ z s ∂P ∂μs) =
      ∫ s in Set.Icc (0 : ℝ) 1, (-K₂' s) * P.real {z : ℋ | dist x z ≤ s * h} := by
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hm : MeasurableSet {z : ℋ | dist x z ≤ s * h} :=
      measurableSet_le hdist_meas' measurable_const
    have hfun : (fun z : ℋ ↦ Φ z s) =
        {z : ℋ | dist x z ≤ s * h}.indicator (fun _ ↦ -K₂' s) := by
      ext z; simp [Φ, Set.indicator_apply]
    change (∫ z : ℋ, Φ z s ∂P) = (-K₂' s) * P.real {z : ℋ | dist x z ≤ s * h}
    rw [hfun, integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  rw [← hLHS_eq, hswap, hRHS_eq]

/-- Ferraty–Vieu small-ball lower bound for a Type-II spatial kernel:
`(-C₂') * C_low * c_φ * φ(h) * ψ(x) ≤ ∫ ω, K₂ (dist x (Xstat u T t ω) / h) ∂(μ T)`. -/
theorem integral_scaledKernel_typeII_ge
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hXstat_meas : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T), Measurable (Xstat u T t))
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max c_φ : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {x : ℋ} (hx : x ∈ S)
    {h : ℝ} (hh : h ∈ Set.Ioc 0 h₀) (T : ℕ) (t : Fin T) :
    (-C₂') * C_low * c_φ * φ h * ψ x ≤
      ∫ ω, scaledKernel K₂ h (dist x (Xstat u T t ω)) ∂(μ T) := by
  have hX := hXstat_meas u hu T t
  let P : Measure ℋ := Measure.map (Xstat u T t) (μ T)
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr
    inferInstance
  have hK₂_m : Measurable (fun z : ℋ ↦ scaledKernel K₂ h (dist x z)) :=
    hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.div_const h)
  have hmap_int : (∫ ω, scaledKernel K₂ h (dist x (Xstat u T t ω)) ∂(μ T)) =
      ∫ z : ℋ, scaledKernel K₂ h (dist x z) ∂P :=
    (integral_map hX.aemeasurable hK₂_m.aestronglyMeasurable).symm
  rw [hmap_int, integral_scaledKernel_typeII_eq_neg_integral_deriv_mul_smallBall
    hK₂ P x hh.1]
  have hP_ball : ∀ s : ℝ, P.real {z : ℋ | dist x z ≤ s * h} =
      (μ T).real {ω | dist x (Xstat u T t ω) ≤ s * h} := fun s ↦ by
    have hm : MeasurableSet {z : ℋ | dist x z ≤ s * h} :=
      measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
    simp only [P, Measure.real, Measure.map_apply hX hm]; rfl
  have hnegC₂'_pos : 0 < -C₂' := neg_pos.mpr hK₂.C₂'_neg
  have hψx_nn : 0 ≤ ψ x := (hsb.ψ_min_pos.trans_le (hsb.ψ_bounds x hx).1).le
  have hmono_int : ∫ s in Set.Icc (0 : ℝ) 1, ((-C₂') * C_low * ψ x) * φ (s * h) ≤
      ∫ s in Set.Icc (0 : ℝ) 1, (-K₂' s) * P.real {z : ℋ | dist x z ≤ s * h} := by
    have hL_int : IntegrableOn (fun s ↦ ((-C₂') * C_low * ψ x) * φ (s * h)) (Set.Icc 0 1) volume :=
      (hvol.integrableOn_φ_scale h hh).const_mul _
    have hR_int : IntegrableOn (fun s ↦ (-K₂' s) * P.real {z : ℋ | dist x z ≤ s * h})
        (Set.Icc 0 1) volume := by
      have hmeas_sb : AEStronglyMeasurable (fun s ↦ P.real {z : ℋ | dist x z ≤ s * h})
          (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        have hmono_fn : Monotone (fun s : ℝ ↦ P.real {z : ℋ | dist x z ≤ s * h}) :=
          fun a b hab ↦ measureReal_mono fun z hz ↦
            hz.trans (mul_le_mul_of_nonneg_right hab hh.1.le)
        exact hmono_fn.measurable.aestronglyMeasurable
      have hK'_neg_m :
          AEStronglyMeasurable (fun s ↦ -K₂' s) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        hK₂.aestronglyMeasurable_deriv.neg
      refine (integrableOn_const (C := max |C₁'| |C₂'|) measure_Icc_lt_top.ne).mono'
        (hK'_neg_m.mul hmeas_sb) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      have hKb : |K₂' s| ≤ max |C₁'| |C₂'| := abs_le.mpr
        ⟨by linarith [hK₂.deriv_lower s hs, neg_abs_le C₁', le_max_left |C₁'| |C₂'|],
         by linarith [hK₂.deriv_upper s hs, le_abs_self C₂', le_max_right |C₁'| |C₂'|]⟩
      have hPb : |P.real {z : ℋ | dist x z ≤ s * h}| ≤ 1 := by
        rw [abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      nlinarith [abs_nonneg (K₂' s), abs_nonneg (P.real {z : ℋ | dist x z ≤ s * h})]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc
        (f := fun s ↦ (-K₂' s) * P.real {z : ℋ | dist x z ≤ s * h})]
    refine setIntegral_mono_on (hL_int.mono_set Set.Ioc_subset_Icc_self)
      (hR_int.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
    have hsh_mem : s * h ∈ Set.Ioc 0 h₀ :=
      ⟨mul_pos hs.1 hh.1, (mul_le_of_le_one_left hh.1.le hs.2).trans hh.2⟩
    have hK'_lower : -C₂' ≤ -K₂' s := neg_le_neg (hK₂.deriv_upper s hs_mem)
    have hsb_low := (hsb.smallBall_lower u hu x hx (s * h) hsh_mem T t).trans_eq (hP_ball s).symm
    have hφ_pos : 0 < φ (s * h) := hsb.φ_pos (s * h) hsh_mem
    have hstep : (-C₂') * (C_low * φ (s * h) * ψ x) ≤
        (-K₂' s) * P.real {z : ℋ | dist x z ≤ s * h} :=
      mul_le_mul hK'_lower hsb_low
        (mul_nonneg (mul_nonneg hsb.C_low_pos.le hφ_pos.le) hψx_nn)
        (hnegC₂'_pos.le.trans hK'_lower)
    linarith
  have hcoef_pos : 0 < (-C₂') * C_low * ψ x :=
    mul_pos (mul_pos hnegC₂'_pos hsb.C_low_pos) (hsb.ψ_min_pos.trans_le (hsb.ψ_bounds x hx).1)
  calc (-C₂') * C_low * c_φ * φ h * ψ x
      = ((-C₂') * C_low * ψ x) * (c_φ * φ h) := by ring
    _ ≤ ((-C₂') * C_low * ψ x) * ∫ s in Set.Icc (0 : ℝ) 1, φ (s * h) :=
          mul_le_mul_of_nonneg_left (hvol.integral_φ_ge h hh) hcoef_pos.le
    _ = ∫ s in Set.Icc (0 : ℝ) 1, ((-C₂') * C_low * ψ x) * φ (s * h) :=
          (integral_const_mul _ _).symm
    _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, (-K₂' s) * P.real {z : ℋ | dist x z ≤ s * h} := hmono_int

end FerratyVieuSmallBall

/-! ### 3. Spatial Kernel Moments and Conditional Bias Bounds -/

section Proposition3

private lemma abs_scaledKernel_typeII_sub_le {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂) {h : ℝ} (hh : 0 < h) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |scaledKernel K₂ h a - scaledKernel K₂ h b| ≤ (L₂ / h) * |a - b| := by
  simp only [scaledKernel_apply]
  calc |K₂ (a / h) - K₂ (b / h)|
      ≤ L₂ * |a / h - b / h| := hK₂.abs_sub_le_on_Ici (div_nonneg ha hh.le) (div_nonneg hb hh.le)
    _ = (L₂ / h) * |a - b| := by rw [← sub_div, abs_div, abs_of_pos hh]; ring

/-- Local-stationarity perturbation bound for the spatial kernel expectation:
for `1 ≤ ρ` and `h > 0`,
`|∫ ω, (K_{h,2}(dist x (X_{a,T})) - K_{h,2}(dist x (X_a((a+1)/T)))) ∂(μ T)|`
is at most `(L₂ * C_U ^ (1 / ρ)) / (T * h)`. -/
theorem expected_kernel2_sub_le
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (x : ℋ) {h : ℝ} (hh : 0 < h) (T : ℕ) (a : Fin T) :
    |∫ ω, (scaledKernel K₂ h (dist x (X T a ω)) -
        scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))) ∂(μ T)| ≤
      (L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) := by
  have hL₂_nn : 0 ≤ L₂ := hK₂.L₂_nonneg
  have hX_meas : Measurable (fun ω ↦ scaledKernel K₂ h (dist x (X T a ω))) :=
    hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp
      (hls.measurable_X T a) |>.div_const h)
  have hXs_meas : Measurable (fun ω ↦
      scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))) :=
    hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp
      (hls.measurable_Xstat _ (rescaledTime_mem_Icc a) T a) |>.div_const h)
  have hae_le : ∀ᵐ ω ∂(μ T),
      |scaledKernel K₂ h (dist x (X T a ω)) -
        scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))| ≤
      (L₂ / ((T : ℝ) * h)) * U (rescaledTime T a) T a ω := by
    have hdiag := hls.dist_le_diag T a
    filter_upwards [hdiag, hls.U_nonneg _ (rescaledTime_mem_Icc a) T a] with ω hω_dist hω_U
    calc |scaledKernel K₂ h (dist x (X T a ω)) -
            scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))|
        ≤ (L₂ / h) * |dist x (X T a ω) - dist x (Xstat (rescaledTime T a) T a ω)| :=
            abs_scaledKernel_typeII_sub_le hK₂ hh _ _ dist_nonneg dist_nonneg
      _ ≤ (L₂ / h) * dist (X T a ω) (Xstat (rescaledTime T a) T a ω) := by
            gcongr
            simpa only [dist_comm] using
              abs_dist_sub_le (X T a ω) (Xstat (rescaledTime T a) T a ω) x
      _ ≤ (L₂ / h) * ((1 / (T : ℝ)) * U (rescaledTime T a) T a ω) := by gcongr
      _ = (L₂ / ((T : ℝ) * h)) * U (rescaledTime T a) T a ω := by ring
  have hint_diff : Integrable (fun ω ↦ scaledKernel K₂ h (dist x (X T a ω)) -
      scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))) (μ T) := by
    refine (integrable_const (2 * K₂ 0)).mono' (hX_meas.sub hXs_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, scaledKernel_apply]
    have h1 := hK₂.le_at_zero (dist x (X T a ω) / h)
    have h2 := hK₂.le_at_zero (dist x (Xstat (rescaledTime T a) T a ω) / h)
    have hn1 := hK₂.nonneg (dist x (X T a ω) / h)
    have hn2 := hK₂.nonneg (dist x (Xstat (rescaledTime T a) T a ω) / h)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hint_U := hls.integrable_U hρ (rescaledTime_mem_Icc a) T a
  calc |∫ ω, (scaledKernel K₂ h (dist x (X T a ω)) -
          scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))) ∂(μ T)|
      ≤ ∫ ω, |scaledKernel K₂ h (dist x (X T a ω)) -
          scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))| ∂(μ T) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω, (L₂ / ((T : ℝ) * h)) * U (rescaledTime T a) T a ω ∂(μ T) :=
          integral_mono_ae hint_diff.abs (hint_U.const_mul _) hae_le
    _ = (L₂ / ((T : ℝ) * h)) * ∫ ω, U (rescaledTime T a) T a ω ∂(μ T) := integral_const_mul _ _
    _ ≤ (L₂ / ((T : ℝ) * h)) * C_U ^ (1 / ρ) :=
          mul_le_mul_of_nonneg_left
            (hls.integral_U_le hρ (rescaledTime_mem_Icc a) T a) (by positivity)
    _ = (L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) := by ring

/-- Upper bound for `∫ ω, K_{h,2}(dist x (Xstat u T t ω)) ∂(μ T)` via `K₂ ≤ K₂ 0 * 1_{[0, 1]}`. -/
theorem expected_kernel2_stat_le
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hXstat_meas : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T), Measurable (Xstat u T t))
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {x : ℋ} (hx : x ∈ S)
    {h : ℝ} (hh : h ∈ Set.Ioc 0 h₀) (T : ℕ) (t : Fin T) :
    ∫ ω, scaledKernel K₂ h (dist x (Xstat u T t ω)) ∂(μ T) ≤ K₂ 0 * C_high * φ h * ψ x := by
  have hX := hXstat_meas u hu T t
  have hK₂_m : Measurable (fun ω ↦ scaledKernel K₂ h (dist x (Xstat u T t ω))) :=
    hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp hX |>.div_const h)
  have hball_m : MeasurableSet {ω | dist x (Xstat u T t ω) ≤ h} :=
    measurableSet_le ((continuous_const.dist continuous_id).measurable.comp hX) measurable_const
  have hint_ind : Integrable ({ω | dist x (Xstat u T t ω) ≤ h}.indicator fun _ ↦ K₂ 0) (μ T) :=
    (integrable_const (K₂ 0)).indicator hball_m
  have hint_lhs : Integrable (fun ω ↦ scaledKernel K₂ h (dist x (Xstat u T t ω))) (μ T) :=
    (integrable_const (K₂ 0)).mono' hK₂_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      simp only [scaledKernel_apply]
      rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)
  calc ∫ ω, scaledKernel K₂ h (dist x (Xstat u T t ω)) ∂(μ T)
      ≤ ∫ ω, {ω | dist x (Xstat u T t ω) ≤ h}.indicator (fun _ ↦ K₂ 0) ω ∂(μ T) := by
          refine integral_mono hint_lhs hint_ind fun ω ↦ ?_
          by_cases hω : dist x (Xstat u T t ω) ≤ h
          · rw [Set.indicator_of_mem hω, scaledKernel_apply]; exact hK₂.le_at_zero _
          · push Not at hω; rw [Set.indicator_of_notMem (not_le_of_gt hω), scaledKernel_apply,
              hK₂.support_subset _ fun hm ↦ not_le_of_gt ((lt_div_iff₀ hh.1).mpr
                (by simpa using hω)) hm.2]
    _ = K₂ 0 * (μ T).real {ω | dist x (Xstat u T t ω) ≤ h} := by
          rw [integral_indicator_const _ hball_m, smul_eq_mul, mul_comm]
    _ ≤ K₂ 0 * (C_high * φ h * ψ x) :=
          mul_le_mul_of_nonneg_left (hsb.smallBall_upper u hu x hx h hh T t) hK₂.pos_zero.le
    _ = K₂ 0 * C_high * φ h * ψ x := by ring

/-- Non-stationary spatial kernel expectation upper bound:
`∫ ω, K_{h,2}(dist x (X_{a,T}(ω))) ∂(μ T)` is bounded by
`(L₂ * C_U^(1/ρ)) / (T * h) + K₂(0) * C_high * φ(h) * ψ(x)`. -/
theorem expected_kernel2_le
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {x : ℋ} (hx : x ∈ S) {h : ℝ} (hh : h ∈ Set.Ioc 0 h₀) (T : ℕ) (a : Fin T) :
    ∫ ω, scaledKernel K₂ h (dist x (X T a ω)) ∂(μ T) ≤
      (L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x := by
  have hX_int : Integrable (fun ω ↦ scaledKernel K₂ h (dist x (X T a ω))) (μ T) :=
    (integrable_const (K₂ 0)).mono'
      (hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp
        (hls.measurable_X T a) |>.div_const h)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [scaledKernel_apply]
        rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)
  have hXs_int : Integrable
      (fun ω ↦ scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))) (μ T) :=
    (integrable_const (K₂ 0)).mono'
      (hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp
        (hls.measurable_Xstat _ (rescaledTime_mem_Icc a) T a) |>.div_const h)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [scaledKernel_apply]
        rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)
  have hdiff := (le_abs_self _).trans
    (expected_kernel2_sub_le hls hρ hK₂ x hh.1 T a)
  rw [integral_sub hX_int hXs_int] at hdiff
  have hstat := expected_kernel2_stat_le hK₂ hls.measurable_Xstat hsb
    (rescaledTime_mem_Icc a) hx hh T a
  linarith

/-- Spatio-temporal kernel-weighted conditional-CDF bias bound:
`|K_{h,1}((t-a)/T) * ∫ ω, K_{h,2}(dist x (X_{a,T})) * (1_{Y_{a,T} ≤ y} - F^\star_t(y | x)) ∂(μ T)|`
is bounded by
`(C₁ + 1) * L_F * K_{h,1}((t-a)/T) * (L₂ * C_U^(1/ρ) / T + K₂(0) * C_high * h * φ(h) * ψ(x))`. -/
theorem expected_kernel_mul_indicator_sub_cdf_le
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {Y : ∀ T : ℕ, Fin T → Ω T → ℝ}
    {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ} {L_F : ℝ}
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {x : ℋ} (hx : x ∈ S) {h : ℝ} (hh : h ∈ Set.Ioc 0 h₀) (T : ℕ) (t a : Fin T) (y : ℝ) :
    |scaledKernel K₁ h (rescaledTime T t - rescaledTime T a) *
        ∫ ω, scaledKernel K₂ h (dist x (X T a ω)) *
          ((if Y T a ω ≤ y then (1 : ℝ) else 0) - cdf (πStar T t x) y) ∂(μ T)| ≤
      (C₁ + 1) * L_F * scaledKernel K₁ h (rescaledTime T t - rescaledTime T a) *
        ((L₂ * C_U ^ (1 / ρ)) / (T : ℝ) + K₂ 0 * C_high * h * φ h * ψ x) := by
  have hK₁_nn : 0 ≤ scaledKernel K₁ h (rescaledTime T t - rescaledTime T a) := hK₁.nonneg _
  by_cases hK₁_zero : scaledKernel K₁ h (rescaledTime T t - rescaledTime T a) = 0
  · rw [hK₁_zero, zero_mul, abs_zero, mul_zero, zero_mul]
  · have htime_le : |rescaledTime T a - rescaledTime T t| ≤ C₁ * h := by
      rw [abs_sub_comm]
      by_contra hgt; push Not at hgt
      exact hK₁_zero (scaledKernel_eq_zero_of_abs_gt hK₁ hh.1 hgt)
    let g : ℋ → ℝ := fun z ↦ scaledKernel K₂ h (dist x z)
    have hg_meas : Measurable g := hK₂.measurable.comp
      ((continuous_const.dist continuous_id).measurable.div_const h)
    have hg_int : Integrable (fun ω ↦ g (X T a ω)) (μ T) :=
      (integrable_const (K₂ 0)).mono' (hg_meas.comp (hlaw.measurable_X T a)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          simp only [g, scaledKernel_apply]
          rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)
    have hsplit :
        (∫ ω, g (X T a ω) * ((if Y T a ω ≤ y then 1 else 0) - cdf (πStar T t x) y) ∂(μ T)) =
        (∫ ω, g (X T a ω) * (if Y T a ω ≤ y then 1 else 0) ∂(μ T)) -
        (∫ ω, g (X T a ω) * cdf (πStar T t x) y ∂(μ T)) := by
      have hind_meas : Measurable (fun ω : Ω T ↦ if Y T a ω ≤ y then (1 : ℝ) else 0) :=
        Measurable.ite ((hlaw.measurable_Y T a) measurableSet_Iic) measurable_const measurable_const
      have h1 : Integrable (fun ω ↦ g (X T a ω) * (if Y T a ω ≤ y then 1 else 0)) (μ T) :=
        (hg_int.norm).mono'
          ((hg_meas.comp (hlaw.measurable_X T a)).mul hind_meas).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            by_cases hY : Y T a ω ≤ y <;> simp [hY, Real.norm_eq_abs, abs_nonneg])
      have h2 : Integrable (fun ω ↦ g (X T a ω) * cdf (πStar T t x) y) (μ T) :=
        hg_int.mul_const _
      simpa only [mul_sub] using integral_sub h1 h2
    have hcond := hlaw.integral_mul_indicator_le_eq_cdf T a y hg_meas
    have hcdf_int : (∫ ω, g (X T a ω) * cdf (πStar T a (X T a ω)) y ∂(μ T)) -
        (∫ ω, g (X T a ω) * cdf (πStar T t x) y ∂(μ T)) =
        ∫ ω, g (X T a ω) * (cdf (πStar T a (X T a ω)) y - cdf (πStar T t x) y) ∂(μ T) := by
      have hc1 : Integrable (fun ω ↦ g (X T a ω) * cdf (πStar T a (X T a ω)) y) (μ T) := by
        refine (hg_int.norm).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
        · have hker : Measurable (fun z : ℋ ↦ cdf (πStar T a z) y) := by
            have heq : (fun z : ℋ ↦ cdf (πStar T a z) y) =
                ENNReal.toReal ∘ fun z : ℋ ↦ (πStar T a z) (Set.Iic y) := by
              ext z
              have : IsProbabilityMeasure (πStar T a z) :=
                @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T a) z
              simp [cdf_eq_real, Measure.real]
            rw [heq]
            exact ENNReal.measurable_toReal.comp
              (Kernel.measurable_coe (πStar T a) (measurableSet_Iic : MeasurableSet (Set.Iic y)))
          exact ((hg_meas.mul hker).comp (hlaw.measurable_X T a)).aestronglyMeasurable
        · have : IsProbabilityMeasure (πStar T a (X T a ω)) :=
            @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T a) (X T a ω)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [cdf_nonneg (πStar T a (X T a ω)) y], cdf_le_one _ _⟩)
      simpa only [mul_sub] using (integral_sub hc1 (hg_int.mul_const _)).symm
    have hpoint : ∀ ω : Ω T, |g (X T a ω) * (cdf (πStar T a (X T a ω)) y - cdf (πStar T t x) y)| ≤
        ((C₁ + 1) * L_F * h) * g (X T a ω) := fun ω ↦ by
      by_cases hdist : dist x (X T a ω) ≤ h
      · have hlip := hlaw.cdf_lipschitz T a t (X T a ω) x y
        rw [dist_comm] at hlip
        have hsum : dist x (X T a ω) + |rescaledTime T a - rescaledTime T t| ≤ (C₁ + 1) * h := by
          linarith
        have hcdf_le : |cdf (πStar T a (X T a ω)) y - cdf (πStar T t x) y| ≤ (C₁ + 1) * L_F * h :=
          hlip.trans (by calc L_F * (dist x (X T a ω) + |rescaledTime T a - rescaledTime T t|)
              ≤ L_F * ((C₁ + 1) * h) := mul_le_mul_of_nonneg_left hsum hlaw.L_F_nonneg
            _ = (C₁ + 1) * L_F * h := by ring)
        have hg_nn : 0 ≤ g (X T a ω) := hK₂.nonneg _
        rw [abs_mul, abs_of_nonneg hg_nn]
        calc g (X T a ω) * |cdf (πStar T a (X T a ω)) y - cdf (πStar T t x) y|
            ≤ g (X T a ω) * ((C₁ + 1) * L_F * h) :=
                mul_le_mul_of_nonneg_left hcdf_le hg_nn
          _ = ((C₁ + 1) * L_F * h) * g (X T a ω) := by ring
      · push Not at hdist
        have hg0 : g (X T a ω) = 0 := by
          simp only [g, scaledKernel_apply]
          exact hK₂.support_subset _ fun hm ↦ not_le_of_gt ((lt_div_iff₀ hh.1).mpr
            (by simpa using hdist)) hm.2
        simp [hg0]
    have habs_int :
        |∫ ω, g (X T a ω) * ((if Y T a ω ≤ y then 1 else 0) - cdf (πStar T t x) y) ∂(μ T)| ≤
        ((C₁ + 1) * L_F * h) * ∫ ω, g (X T a ω) ∂(μ T) := by
      rw [hsplit, hcond, hcdf_int]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hg_int.const_mul _) (Eventually.of_forall hpoint)).trans_eq (integral_const_mul _ _))
    have hEK₂ := expected_kernel2_le hls hρ hK₂ hsb hx hh T a
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr a.pos
    rw [abs_mul, abs_of_nonneg hK₁_nn]
    calc scaledKernel K₁ h (rescaledTime T t - rescaledTime T a) *
          |∫ ω, g (X T a ω) * ((if Y T a ω ≤ y then 1 else 0) - cdf (πStar T t x) y) ∂(μ T)|
        ≤ scaledKernel K₁ h (rescaledTime T t - rescaledTime T a) *
            (((C₁ + 1) * L_F * h) *
              ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x)) := by
            gcongr
            exact habs_int.trans (mul_le_mul_of_nonneg_left hEK₂
              (mul_nonneg (mul_nonneg (by linarith [hK₁.C₁_pos]) hlaw.L_F_nonneg) hh.1.le))
      _ = (C₁ + 1) * L_F * scaledKernel K₁ h (rescaledTime T t - rescaledTime T a) *
            ((L₂ * C_U ^ (1 / ρ)) / (T : ℝ) + K₂ 0 * C_high * h * φ h * ψ x) := by
            have hh_ne : h ≠ 0 := hh.1.ne'
            field_simp

end Proposition3

/-! ### 4. Denominator Positivity and `J_{t,T}(u, x)⁻¹ = O_P(1)` -/

section Proposition4

/-- Exact expectation decomposition `𝔼[J_{t,T}(u, x)] - 𝔼[J̃_{t,T}(u, x)]`:
`|𝔼[nwJ ... X u x] - 𝔼[J̃ ... Xstat u x]|` is bounded by
`((L₂ * C_U^(1/ρ)) / (T * h * φ(h))) * ((1 / (T * h)) * ∑ K₁)`. -/
theorem expected_nwJ_sub_stat_le
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {φ : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hφ : 0 < φ h) (T : ℕ) (u : ℝ) (x : ℋ) :
    |(∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ X T a ω) u x ∂(μ T)) -
        (∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ Xstat (rescaledTime T a) T a ω) u x ∂(μ T))| ≤
      ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h * φ h)) *
        ((1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [nwJ_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hterm_int : ∀ a : Fin T, Integrable (fun ω ↦ scaledKernel K₁ h (u - rescaledTime T a) *
      scaledKernel K₂ h (dist x (X T a ω))) (μ T) := fun a ↦
    ((integrable_const (K₂ 0)).mono'
      (hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp
        (hls.measurable_X T a) |>.div_const h)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        change ‖K₂ (dist x (X T a ω) / h)‖ ≤ K₂ 0
        rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)).const_mul _
  have hterm_stat_int : ∀ a : Fin T, Integrable (fun ω ↦ scaledKernel K₁ h (u - rescaledTime T a) *
      scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))) (μ T) := fun a ↦
    ((integrable_const (K₂ 0)).mono'
      (hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp
        (hls.measurable_Xstat _ (rescaledTime_mem_Icc a) T a) |>.div_const h)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        change ‖K₂ (dist x (Xstat (rescaledTime T a) T a ω) / h)‖ ≤ K₂ 0
        rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)).const_mul _
  have hJ_int : (∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ X T a ω) u x ∂(μ T)) =
      (1 / ((T : ℝ) * h * φ h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) *
        ∫ ω, scaledKernel K₂ h (dist x (X T a ω)) ∂(μ T) := by
    simp only [nwJ_def, nwDenomSum_def]
    rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun a _ ↦ hterm_int a)]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
  have hJs_int : (∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ Xstat (rescaledTime T a) T a ω) u x ∂(μ T)) =
      (1 / ((T : ℝ) * h * φ h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) *
        ∫ ω, scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω)) ∂(μ T) := by
    simp only [nwJ_def, nwDenomSum_def]
    rw [integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ (fun a _ ↦ hterm_stat_int a)]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
  rw [hJ_int, hJs_int, ← mul_sub, abs_mul, abs_of_pos (by positivity),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  have hsum_le : ∑ a : Fin T, |scaledKernel K₁ h (u - rescaledTime T a) *
        ∫ ω, scaledKernel K₂ h (dist x (X T a ω)) ∂(μ T) -
      scaledKernel K₁ h (u - rescaledTime T a) *
        ∫ ω, scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω)) ∂(μ T)| ≤
      ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h)) *
        ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
    have hK₁a : 0 ≤ scaledKernel K₁ h (u - rescaledTime T a) := hK₁.nonneg _
    rw [← mul_sub, abs_mul, abs_of_nonneg hK₁a, ← integral_sub ?_ ?_]
    · calc scaledKernel K₁ h (u - rescaledTime T a) * |∫ ω, (scaledKernel K₂ h (dist x (X T a ω)) -
            scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))) ∂(μ T)|
          ≤ scaledKernel K₁ h (u - rescaledTime T a) * ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h)) :=
              mul_le_mul_of_nonneg_left (expected_kernel2_sub_le hls hρ hK₂ x hh T a) hK₁a
        _ = ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h)) *
              scaledKernel K₁ h (u - rescaledTime T a) := by ring
    · exact (integrable_const (K₂ 0)).mono'
        (hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp
          (hls.measurable_X T a) |>.div_const h)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          change ‖K₂ (dist x (X T a ω) / h)‖ ≤ K₂ 0
          rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)
    · have hmXs := hls.measurable_Xstat _ (rescaledTime_mem_Icc a) T a
      exact (integrable_const (K₂ 0)).mono'
        (hK₂.measurable.comp
          ((continuous_const.dist continuous_id).measurable.comp hmXs |>.div_const h)
          ).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          change ‖K₂ (dist x (Xstat (rescaledTime T a) T a ω) / h)‖ ≤ K₂ 0
          rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  ring

/-- Uniform expectation lower bound for the stationary surrogate `J̃_{t,T}(u, x)` on
`u ∈ interiorTimeInterval C₁ h` and `x ∈ S`. -/
theorem expected_nwJ_stat_ge
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)]
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hXstat_meas : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T), Measurable (Xstat u T t))
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max c_φ : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh : h ∈ Set.Ioc 0 h₀)
    {u : ℝ} (hu : u ∈ interiorTimeInterval C₁ h) {x : ℋ} (hx : x ∈ S) :
    (1 - 2 * L₁ * (C₁ / ((T : ℝ) * h) + 1 / ((T : ℝ) ^ 2 * h ^ 2))) *
        ((-C₂') * C_low * c_φ * ψ_min) ≤
      ∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ Xstat (rescaledTime T a) T a ω) u x ∂(μ T) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hh_pos : 0 < h := hh.1
  have hφ_pos : 0 < φ h := hsb.φ_pos h hh
  have hterm_int : ∀ a : Fin T, Integrable (fun ω ↦ scaledKernel K₁ h (u - rescaledTime T a) *
      scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω))) (μ T) := fun a ↦
    ((integrable_const (K₂ 0)).mono'
      (hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.comp
        (hXstat_meas _ (rescaledTime_mem_Icc a) T a) |>.div_const h)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        change ‖K₂ (dist x (Xstat (rescaledTime T a) T a ω) / h)‖ ≤ K₂ 0
        rw [Real.norm_of_nonneg (hK₂.nonneg _)]; exact hK₂.le_at_zero _)).const_mul _
  have hJs_eq : (∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ Xstat (rescaledTime T a) T a ω) u x ∂(μ T)) =
      (1 / ((T : ℝ) * h * φ h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) *
        ∫ ω, scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω)) ∂(μ T) := by
    simp only [nwJ_def, nwDenomSum_def]
    rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun a _ ↦ hterm_int a)]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
  have hnegC₂'_pos : 0 < -C₂' := neg_pos.mpr hK₂.C₂'_neg
  have hψx : ψ_min ≤ ψ x := (hsb.ψ_bounds x hx).1
  have hcoef_pos : 0 < (-C₂') * C_low * c_φ * ψ_min :=
    mul_pos (mul_pos (mul_pos hnegC₂'_pos hsb.C_low_pos) hvol.c_φ_pos) hsb.ψ_min_pos
  have hlb_each : ∀ a : Fin T, (-C₂') * C_low * c_φ * φ h * ψ_min ≤
      ∫ ω, scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω)) ∂(μ T) := fun a ↦ by
    have hge := integral_scaledKernel_typeII_ge hK₂ hXstat_meas hsb hvol
      (rescaledTime_mem_Icc a) hx hh T a
    have hle : (-C₂') * C_low * c_φ * φ h * ψ_min ≤ (-C₂') * C_low * c_φ * φ h * ψ x := by
      have h0 : 0 ≤ (-C₂') * C_low * c_φ * φ h :=
        mul_nonneg (mul_nonneg (mul_nonneg hnegC₂'_pos.le hsb.C_low_pos.le) hvol.c_φ_pos.le)
          hφ_pos.le
      exact mul_le_mul_of_nonneg_left hψx h0
    exact hle.trans hge
  have hsum_ge : ((-C₂') * C_low * c_φ * φ h * ψ_min) *
        ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) ≤
      ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) *
        ∫ ω, scaledKernel K₂ h (dist x (Xstat (rescaledTime T a) T a ω)) ∂(μ T) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [mul_comm ((-C₂') * C_low * c_φ * φ h * ψ_min)]
    exact mul_le_mul_of_nonneg_left (hlb_each a) (hK₁.nonneg _)
  have hscaled : ((1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a)) *
        ((-C₂') * C_low * c_φ * ψ_min) ≤
      ∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ Xstat (rescaledTime T a) T a ω) u x ∂(μ T) := by
    rw [hJs_eq]
    calc ((1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a)) *
          ((-C₂') * C_low * c_φ * ψ_min)
        = (1 / ((T : ℝ) * h * φ h)) * (((-C₂') * C_low * c_φ * φ h * ψ_min) *
            ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a)) := by
            field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  exact (mul_le_mul_of_nonneg_right (timeKernel_riemann_sum_ge hK₁ hT hh.1 hu)
    hcoef_pos.le).trans hscaled

/-- Deterministic lower bound for the normalized Nadaraya–Watson denominator expectation:
uniformly for `1 ≤ T`, `h ∈ (0, h₀]`, `u ∈ interiorTimeInterval C₁ h`, and `x ∈ S`, whenever
the Riemann-sum discretization and local-stationarity errors satisfy the explicit thresholds,
`𝔼[J_{t,T}(u, x)] ≥ ((-C₂') * C_low * c_φ * ψ_min) / 4 > 0`. -/
theorem expected_nwJ_ge_of_errors
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max c_φ : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh : h ∈ Set.Ioc 0 h₀)
    {u : ℝ} (hu : u ∈ interiorTimeInterval C₁ h) {x : ℋ} (hx : x ∈ S)
    (herr_time : 2 * L₁ * (C₁ / ((T : ℝ) * h) + 1 / ((T : ℝ) ^ 2 * h ^ 2)) ≤ 1 / 2)
    (herr_ls : ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h * φ h)) * (3 / 2) ≤
      ((-C₂') * C_low * c_φ * ψ_min) / 4) :
    ((-C₂') * C_low * c_φ * ψ_min) / 4 ≤
      ∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ X T a ω) u x ∂(μ T) := by
  have hφ_pos : 0 < φ h := hsb.φ_pos h hh
  have hstat_ge := expected_nwJ_stat_ge hK₁ hK₂ hls.measurable_Xstat hsb hvol hT hh hu hx
  have hriem_le : (1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) ≤
      3 / 2 := (timeKernel_riemann_sum_le hK₁ hT hh.1 hu).trans (by linarith)
  have hdiff := expected_nwJ_sub_stat_le hls hρ hK₁ hK₂ hh.1 hφ_pos T u x
  have hL₂_nn : 0 ≤ L₂ := hK₂.L₂_nonneg
  have hCU_pos : 0 < C_U := hls.C_U_pos
  have hh_pos : 0 < h := hh.1
  have hdiff_le : |(∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ X T a ω) u x ∂(μ T)) -
        (∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ Xstat (rescaledTime T a) T a ω) u x ∂(μ T))| ≤
      ((-C₂') * C_low * c_φ * ψ_min) / 4 := by
    refine hdiff.trans ((mul_le_mul_of_nonneg_left hriem_le ?_).trans herr_ls)
    exact div_nonneg (mul_nonneg hL₂_nn (Real.rpow_nonneg hCU_pos.le _)) (by positivity)
  have hhalf : ((-C₂') * C_low * c_φ * ψ_min) / 2 ≤
      ∫ ω, nwJ K₁ K₂ h (φ h) (fun a ↦ Xstat (rescaledTime T a) T a ω) u x ∂(μ T) := by
    have hcoef_nn : 0 ≤ (-C₂') * C_low * c_φ * ψ_min :=
      mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hK₂.C₂'_neg.le) hsb.C_low_pos.le)
        hvol.c_φ_pos.le) hsb.ψ_min_pos.le
    calc ((-C₂') * C_low * c_φ * ψ_min) / 2
        ≤ (1 - 2 * L₁ * (C₁ / ((T : ℝ) * h) + 1 / ((T : ℝ) ^ 2 * h ^ 2))) *
            ((-C₂') * C_low * c_φ * ψ_min) := by
            have : (1 / 2 : ℝ) ≤
                1 - 2 * L₁ * (C₁ / ((T : ℝ) * h) + 1 / ((T : ℝ) ^ 2 * h ^ 2)) := by linarith
            nlinarith
      _ ≤ _ := hstat_ge
  linarith [(abs_sub_le_iff.mp hdiff_le).2]

/-- Tail bound for the reciprocal denominator `J⁻¹` on an event where `𝔼[J] ≥ c_J > 0` and
`|J - 𝔼[J]| ≤ c_J / 2`: `|(J ω)⁻¹| ≤ 2 / c_J` outside `{ω | c_J / 2 < |J ω - 𝔼[J]|}`. -/
theorem nwJ_inv_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {J : Ω → ℝ} {c_J M : ℝ} (hc_J : 0 < c_J) (hE_ge : c_J ≤ ∫ ω, J ω ∂μ)
    (hM : 2 / c_J ≤ M) :
    μ.real {ω | M < |(J ω)⁻¹|} ≤ μ.real {ω | c_J / 2 < |J ω - ∫ ω', J ω' ∂μ|} := by
  refine measureReal_mono fun ω hω ↦ ?_
  by_contra hle; simp only [Set.mem_ofPred_eq, not_lt] at hle
  have hJ_ge : c_J / 2 ≤ J ω := by linarith [(abs_sub_le_iff.mp hle).2]
  have hJ_pos : 0 < J ω := lt_of_lt_of_le (half_pos hc_J) hJ_ge
  have hinv_le : |(J ω)⁻¹| ≤ 2 / c_J := by
    rw [abs_inv, abs_of_pos hJ_pos, show (2 / c_J : ℝ) = (c_J / 2)⁻¹ by ring]
    exact inv_anti₀ (half_pos hc_J) hJ_ge
  exact not_lt_of_ge (hinv_le.trans hM) hω

/-- Under `IsLocallyStationaryArray`, `IsSymmetricTimeKernel`, `IsTypeIISpaceKernel`,
`IsSmallBallProcess`, `HasVolumetricSmallBall`, and `IsRegularBandwidth`, there exists `T₀ : ℕ` such
that for all `T ≥ T₀`, `u ∈ interiorTimeInterval C₁ (h T)`, and `x ∈ S`, `h T ∈ (0, h₀]` and
`((-C₂') * C_low * c_φ * ψ_min) / 4 ≤ 𝔼[nwJ K₁ K₂ (h T) (φ (h T)) (X T ·) u x]`. -/
theorem expected_nwJ_eventually_ge
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max c_φ : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    {h : ℕ → ℝ} (hb : IsRegularBandwidth h φ) :
    ∀ᶠ T in atTop, 1 ≤ T ∧ h T ∈ Set.Ioc 0 h₀ ∧
      ∀ u ∈ interiorTimeInterval C₁ (h T), ∀ x ∈ S,
        ((-C₂') * C_low * c_φ * ψ_min) / 4 ≤
          ∫ ω, nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) u x ∂(μ T) := by
  have hφ_zero : Tendsto (fun T : ℕ ↦ φ (h T)) atTop (𝓝 0) :=
    hsb.tendsto_φ_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hb.tendsto_zero, hb.eventually_pos⟩)
  have hThφ_top : Tendsto (fun T : ℕ ↦ (T : ℝ) * h T * φ (h T)) atTop atTop :=
    hb.tendsto_mul_atTop
  have hTh_top : Tendsto (fun T : ℕ ↦ (T : ℝ) * h T) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hThφ_top
    filter_upwards [eventually_ge_atTop 1, hb.eventually_mem_Ioc hsb.h₀_pos,
      hφ_zero.eventually (Iic_mem_nhds zero_lt_one)] with T hT1 hhT hφ1
    have hTh_pos : 0 < (T : ℝ) * h T := mul_pos (Nat.cast_pos.mpr hT1) hhT.1
    exact mul_le_of_le_one_right hTh_pos.le hφ1
  let c₀ : ℝ := (-C₂') * C_low * c_φ * ψ_min
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos (mul_pos (neg_pos.mpr hK₂.C₂'_neg) hsb.C_low_pos) hvol.c_φ_pos)
      hsb.ψ_min_pos
  let M₁ : ℝ := max 1 (4 * (L₁ + 1) * (C₁ + 1))
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL₁_nn : 0 ≤ L₁ := hK₁.L₁_nonneg
  have hC₁_pos : 0 < C₁ := hK₁.C₁_pos
  have hL₂_nn : 0 ≤ L₂ := hK₂.L₂_nonneg
  have hCU_pos : 0 < C_U := hls.C_U_pos
  let M₂ : ℝ := 6 * (L₂ * C_U ^ (1 / ρ) + 1) / c₀
  have hM₂_pos : 0 < M₂ := by positivity
  filter_upwards [eventually_ge_atTop 1, hb.eventually_mem_Ioc hsb.h₀_pos,
    hTh_top.eventually_ge_atTop M₁, hThφ_top.eventually_ge_atTop M₂]
    with T hT1 hhT hTh_ge hThφ_ge
  refine ⟨hT1, hhT, fun u hu x hx ↦ expected_nwJ_ge_of_errors hls hρ hK₁ hK₂ hsb hvol
    hT1 hhT hu hx ?_ ?_⟩
  · have hM₁_ge1 : (1 : ℝ) ≤ M₁ := le_max_left _ _
    have hM₁_ge4 : 4 * (L₁ + 1) * (C₁ + 1) ≤ M₁ := le_max_right _ _
    have hTh_ge1 : 1 ≤ (T : ℝ) * h T := hM₁_ge1.trans hTh_ge
    have hsq_ge : M₁ ≤ (T : ℝ) ^ 2 * (h T) ^ 2 := by
      have h1 : (T : ℝ) * h T ≤ ((T : ℝ) * h T) * ((T : ℝ) * h T) :=
        le_mul_of_one_le_right (by positivity) hTh_ge1
      exact hTh_ge.trans (by simpa [ (by ring : ((T : ℝ) * h T) * ((T : ℝ) * h T) =
        (T : ℝ) ^ 2 * (h T) ^ 2)] using h1)
    have hd1 : C₁ / ((T : ℝ) * h T) ≤ C₁ / M₁ :=
      div_le_div_of_nonneg_left hC₁_pos.le hM₁_pos hTh_ge
    have hd2 : 1 / ((T : ℝ) ^ 2 * (h T) ^ 2) ≤ 1 / M₁ :=
      div_le_div_of_nonneg_left zero_le_one hM₁_pos hsq_ge
    calc 2 * L₁ * (C₁ / ((T : ℝ) * h T) + 1 / ((T : ℝ) ^ 2 * (h T) ^ 2))
        ≤ 2 * L₁ * (C₁ / M₁ + 1 / M₁) :=
          mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (by positivity)
      _ = 2 * L₁ * (C₁ + 1) / M₁ := by ring
      _ ≤ 2 * (L₁ + 1) * (C₁ + 1) / M₁ := by gcongr; linarith
      _ ≤ M₁ / 2 / M₁ := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  · have hnum_nn : 0 ≤ L₂ * C_U ^ (1 / ρ) :=
      mul_nonneg hL₂_nn (Real.rpow_nonneg hCU_pos.le _)
    have hd : (L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h T * φ (h T)) ≤
        (L₂ * C_U ^ (1 / ρ) + 1) / M₂ := by
      calc (L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h T * φ (h T))
          ≤ (L₂ * C_U ^ (1 / ρ)) / M₂ :=
            div_le_div_of_nonneg_left hnum_nn hM₂_pos hThφ_ge
        _ ≤ (L₂ * C_U ^ (1 / ρ) + 1) / M₂ := by gcongr; linarith
    calc ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h T * φ (h T))) * (3 / 2)
        ≤ ((L₂ * C_U ^ (1 / ρ) + 1) / M₂) * (3 / 2) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ = c₀ / 4 := by
          have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
          have hnum_pos : 0 < L₂ * C_U ^ (1 / ρ) + 1 := by linarith
          simp only [M₂]; field_simp; ring

end Proposition4

end Papers.arxiv_2504_06453

end

