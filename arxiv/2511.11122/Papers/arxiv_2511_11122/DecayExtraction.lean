module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Papers.arxiv_2511_11122.Gronwall

/-!
# Mean-Value Subsequence and Hölder Pointwise Decay Extraction

Sliding-window integral subsequence extraction and Hölder pointwise exponential decay from
discounted tail-integral bounds (`arXiv:2511.11122`).

## Source correspondence
- `main.tex`, Section 3.

## Formalization notes
* Section 3 (`main.tex:898, 919`): multiplying
  `(1 - exp (-lam * δ))⁻¹ ≤ 1 + (lam * δ)⁻¹` by `lam` gives `lam + δ⁻¹` rather than
  `lam * (lam + δ⁻¹)`, so the constants here carry `(1 + lam) * C₀` and `A + 1 + lam`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_11122

/-! ### 3. Mean-Value Integral Subsequence and Hölder Pointwise Decay Extraction -/

section DecayExtraction

/-- Mean-value extraction on sliding windows `[t, t + h]`: for a function continuous on `[0, ∞)`
and `0 < h`, there exists `s : ℝ → ℝ` with `s t ∈ Icc t (t + h)`, `Tendsto s atTop atTop`, and
`g (s t) = (∫ r in t..(t + h), g r) / h` for all `t ≥ 0`. -/
theorem exists_seq_eq_intervalIntegral_div
    {g : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hg : ContinuousOn g (Ici 0)) :
    ∃ s : ℝ → ℝ,
      (∀ t ≥ 0, s t ∈ Icc t (t + h)) ∧
      Tendsto s atTop atTop ∧
      (∀ t ≥ 0, g (s t) = (∫ r in t..(t + h), g r) / h) := by
  classical
  have hex : ∀ t : ℝ, 0 ≤ t →
      ∃ c ∈ Icc t (t + h), g c = (∫ r in t..(t + h), g r) / h := by
    intro t ht
    have hsub : uIcc t (t + h) ⊆ Ici 0 := by
      rw [uIcc_of_le (by linarith)]
      exact fun r hr ↦ ht.trans hr.1
    obtain ⟨c, hc, hceq⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg (μ := volume)
      (f := g) (g := fun _ ↦ (1 : ℝ)) (hg.mono hsub) (intervalIntegrable_const (μ := volume))
      (fun _ _ ↦ zero_le_one)
    rw [uIcc_of_le (by linarith)] at hc
    simp only [mul_one, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hceq
    refine ⟨c, hc, ?_⟩
    rw [hceq, mul_div_cancel_right₀ _ hh.ne']
  have hex' : ∀ t : ℝ,
      ∃ c, (0 ≤ t → c ∈ Icc t (t + h) ∧ g c = (∫ r in t..(t + h), g r) / h) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨c, hc1, hc2⟩ := hex t ht
      exact ⟨c, fun _ ↦ ⟨hc1, hc2⟩⟩
    · exact ⟨t, fun h' ↦ absurd h' ht⟩
  let s : ℝ → ℝ := fun t ↦ (hex' t).choose
  have hs_mem : ∀ t ≥ 0, s t ∈ Icc t (t + h) := fun t ht ↦ ((hex' t).choose_spec ht).1
  have hs_eq : ∀ t ≥ 0, g (s t) = (∫ r in t..(t + h), g r) / h :=
    fun t ht ↦ ((hex' t).choose_spec ht).2
  have hs_tend : Tendsto s atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hs_mem t ht).1) tendsto_id
  exact ⟨s, hs_mem, hs_tend, hs_eq⟩

/-- Mean-value subsequence extraction under exponential integral decay on `[t, t + h]`:
if `g` is continuous and nonnegative on `[0, ∞)` and `∫ r in t..(t + h), g r ≤ A * exp (-ρ * t)`
for all `t ≥ 0` (`0 < h`), then there exists `s : ℝ → ℝ` with `s t ∈ Icc t (t + h)`,
`Tendsto s atTop atTop`, and `0 ≤ g (s t) ≤ (A / h) * Real.exp (-ρ * t)` for all `t ≥ 0`. -/
theorem exists_seq_le_of_intervalIntegral_le_exp
    {g : ℝ → ℝ} {h A ρ : ℝ} (hh : 0 < h)
    (hg : ContinuousOn g (Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hint : ∀ t ≥ 0, ∫ r in t..(t + h), g r ≤ A * Real.exp (-ρ * t)) :
    ∃ s : ℝ → ℝ,
      (∀ t ≥ 0, s t ∈ Icc t (t + h)) ∧
      Tendsto s atTop atTop ∧
      (∀ t ≥ 0, 0 ≤ g (s t) ∧ g (s t) ≤ (A / h) * Real.exp (-ρ * t)) := by
  obtain ⟨s, hs_mem, hs_tend, hs_eq⟩ := exists_seq_eq_intervalIntegral_div hh hg
  refine ⟨s, hs_mem, hs_tend, fun t ht ↦ ⟨hg0 (s t) (ht.trans (hs_mem t ht).1), ?_⟩⟩
  rw [hs_eq t ht]
  calc
    (∫ r in t..(t + h), g r) / h ≤ (A * Real.exp (-ρ * t)) / h :=
      div_le_div_of_nonneg_right (hint t ht) hh.le
    _ = (A / h) * Real.exp (-ρ * t) := by ring

/-- Mean-value subsequence extraction under `A * Real.exp (-ρ * t) + B` integral decay on
`[t, t + h]`. -/
theorem exists_seq_le_of_intervalIntegral_le_exp_add
    {g : ℝ → ℝ} {h A ρ B : ℝ} (hh : 0 < h)
    (hg : ContinuousOn g (Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hint : ∀ t ≥ 0, ∫ r in t..(t + h), g r ≤ A * Real.exp (-ρ * t) + B) :
    ∃ s : ℝ → ℝ,
      (∀ t ≥ 0, s t ∈ Icc t (t + h)) ∧
      Tendsto s atTop atTop ∧
      (∀ t ≥ 0, 0 ≤ g (s t) ∧ g (s t) ≤ (A / h) * Real.exp (-ρ * t) + B / h) := by
  obtain ⟨s, hs_mem, hs_tend, hs_eq⟩ := exists_seq_eq_intervalIntegral_div hh hg
  refine ⟨s, hs_mem, hs_tend, fun t ht ↦ ⟨hg0 (s t) (ht.trans (hs_mem t ht).1), ?_⟩⟩
  rw [hs_eq t ht]
  calc
    (∫ r in t..(t + h), g r) / h ≤ (A * Real.exp (-ρ * t) + B) / h :=
      div_le_div_of_nonneg_right (hint t ht) hh.le
    _ = (A / h) * Real.exp (-ρ * t) + B / h := by ring

/-- Sliding-window integral bound deduced from a discounted infinite-horizon tail integral bound. -/
theorem intervalIntegral_le_of_setIntegral_Ioi_mul_exp_neg
    {g : ℝ → ℝ} {h lam K C₀ D₀ : ℝ} (hh : 0 ≤ h) (hlam : 0 ≤ lam)
    (hg : ContinuousOn g (Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hInt : IntegrableOn (fun r ↦ g r * Real.exp (-lam * r)) (Ioi 0) volume)
    (hint : ∀ t ≥ 0,
      ∫ r in Ioi t, g r * Real.exp (-lam * r) ≤
        C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)) :
    ∀ t ≥ 0,
      ∫ r in t..(t + h), g r ≤
        C₀ * Real.exp (lam * h) * Real.exp (-(K - lam) * t) + D₀ * Real.exp (lam * h) := by
  intro t ht
  have hsub : Ioc t (t + h) ⊆ Ioi t := Ioc_subset_Ioi_self
  have hsub0 : Ioi t ⊆ Ioi 0 := Ioi_subset_Ioi ht
  have hg_int : IntervalIntegrable g volume t (t + h) :=
    (hg.mono (by rw [uIcc_of_le (by linarith)]; exact fun r hr ↦ ht.trans hr.1)).intervalIntegrable
  have hlower :
      Real.exp (-lam * (t + h)) * ∫ r in t..(t + h), g r ≤
        ∫ r in Ioi t, g r * Real.exp (-lam * r) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    have hpt : ∀ r ∈ Ioc t (t + h),
        Real.exp (-lam * (t + h)) * g r ≤ g r * Real.exp (-lam * r) := by
      intro r hr
      rw [mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hg0 r (ht.trans hr.1.le))
      nlinarith [hr.2, hlam]
    have h1 := setIntegral_mono_on (hg_int.1.const_mul _) ((hInt.mono_set hsub0).mono_set hsub)
      measurableSet_Ioc hpt
    have h2 : ∫ r in Ioc t (t + h), g r * Real.exp (-lam * r) ≤
        ∫ r in Ioi t, g r * Real.exp (-lam * r) := by
      refine setIntegral_mono_set (hInt.mono_set hsub0) ?_ hsub.eventuallySubset
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (hg0 r (ht.trans hr.le)) (Real.exp_pos _).le
    exact h1.trans h2
  have hbound := hlower.trans (hint t ht)
  have hmul : ∫ r in t..(t + h), g r ≤
      Real.exp (lam * (t + h)) * (C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)) := by
    have hexp_pos : 0 < Real.exp (-lam * (t + h)) := Real.exp_pos _
    have hdiv := (le_div_iff₀' hexp_pos).mpr hbound
    rwa [div_eq_inv_mul, ← Real.exp_neg, neg_mul, neg_neg] at hdiv
  refine hmul.trans_eq ?_
  have h1 : Real.exp (lam * (t + h)) * Real.exp (-K * t) =
      Real.exp (lam * h) * Real.exp (-(K - lam) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (lam * (t + h)) * Real.exp (-lam * t) = Real.exp (lam * h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (lam * (t + h)) * (C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)) =
        C₀ * (Real.exp (lam * (t + h)) * Real.exp (-K * t)) +
          D₀ * (Real.exp (lam * (t + h)) * Real.exp (-lam * t)) := by ring
    _ = C₀ * Real.exp (lam * h) * Real.exp (-(K - lam) * t) + D₀ * Real.exp (lam * h) := by
      rw [h1, h2]
      ring

private lemma integrableOn_mul_exp_neg_of_holder
    {g : ℝ → ℝ} {A θ lam : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam)
    (hg : ContinuousOn g (Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hhol : ∀ t ≥ 0, ∀ r ≥ t, |g r - g t| ≤ A * (r - t) ^ θ) :
    IntegrableOn (fun r ↦ g r * Real.exp (-lam * r)) (Ioi 0) volume := by
  have hloc : LocallyIntegrableOn g (Ici 0) := hg.locallyIntegrableOn measurableSet_Ici
  have hrpow : (fun r : ℝ ↦ r ^ θ) =O[atTop] fun r ↦ Real.exp ((lam / 2) * r) :=
    (isLittleO_rpow_exp_pos_mul_atTop θ (half_pos hlam)).isBigO
  have hgO : g =O[atTop] fun r ↦ Real.exp ((lam / 2) * r) := by
    rw [Asymptotics.isBigO_iff] at hrpow ⊢
    obtain ⟨c, hc⟩ := hrpow
    refine ⟨|g 0| + A * max c 0, ?_⟩
    filter_upwards [hc, eventually_ge_atTop (0 : ℝ)] with r hrc hr0
    have hgr : g r ≤ g 0 + A * r ^ θ := by
      have h := hhol 0 le_rfl r hr0
      rw [sub_zero] at h
      linarith [(abs_le.mp h).2]
    have h1 : (1 : ℝ) ≤ Real.exp ((lam / 2) * r) :=
      Real.one_le_exp (mul_nonneg (half_pos hlam).le hr0)
    have hr_norm : r ^ θ ≤ c * Real.exp ((lam / 2) * r) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0 θ),
        Real.norm_of_nonneg (Real.exp_pos _).le] at hrc
      exact hrc
    rw [Real.norm_of_nonneg (hg0 r hr0), Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      g r ≤ g 0 + A * r ^ θ := hgr
      _ ≤ |g 0| * Real.exp ((lam / 2) * r) + A * (max c 0 * Real.exp ((lam / 2) * r)) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hr_norm.trans ?_) hA)
        · calc
            g 0 ≤ |g 0| := le_abs_self _
            _ ≤ |g 0| * Real.exp ((lam / 2) * r) := le_mul_of_one_le_right (abs_nonneg _) h1
        · exact mul_le_mul_of_nonneg_right (le_max_left c 0) (Real.exp_pos _).le
      _ = (|g 0| + A * max c 0) * Real.exp ((lam / 2) * r) := by ring
  have hdec := integrableOn_exp_neg_mul_of_isBigO_exp hloc hgO (half_lt_self hlam)
  have hdec' : IntegrableOn (fun r ↦ g r * Real.exp (-lam * r)) (Ici 0) :=
    hdec.congr_fun (fun r _ ↦ mul_comm _ _) measurableSet_Ici
  exact hdec'.mono_set Ioi_subset_Ici_self

private lemma holder_delta_bound
    {g : ℝ → ℝ} {A θ lam K C₀ D₀ : ℝ}
    (hA : 0 ≤ A) (hθ : 0 < θ) (hlam : 0 < lam)
    (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hInt : IntegrableOn (fun r ↦ g r * Real.exp (-lam * r)) (Ioi 0) volume)
    (hhol : ∀ t ≥ 0, ∀ r ≥ t, |g r - g t| ≤ A * (r - t) ^ θ)
    (hint : ∀ t ≥ 0,
      ∫ r in Ioi t, g r * Real.exp (-lam * r) ≤
        C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t))
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    g t ≤ A * δ ^ θ + (lam + δ⁻¹) * (C₀ * Real.exp (-(K - lam) * t) + D₀) := by
  have hsub0 : Ioi t ⊆ Ioi 0 := Ioi_subset_Ioi ht
  have hsub_t : Ioc t (t + δ) ⊆ Ioi t := Ioc_subset_Ioi_self
  have hIoc_int : IntervalIntegrable (fun r ↦ Real.exp (-lam * r)) volume t (t + δ) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hlower :
      (g t - A * δ ^ θ) * ∫ r in t..(t + δ), Real.exp (-lam * r) ≤
        ∫ r in Ioi t, g r * Real.exp (-lam * r) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    have hpt : ∀ r ∈ Ioc t (t + δ),
        (g t - A * δ ^ θ) * Real.exp (-lam * r) ≤ g r * Real.exp (-lam * r) := by
      intro r hr
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hdiff := hhol t ht r hr.1.le
      have hrpow : (r - t) ^ θ ≤ δ ^ θ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hr.1.le) (by linarith [hr.2]) hθ.le
      linarith [(abs_le.mp hdiff).1, mul_le_mul_of_nonneg_left hrpow hA]
    have h1 := setIntegral_mono_on (hIoc_int.1.const_mul _) ((hInt.mono_set hsub0).mono_set hsub_t)
      measurableSet_Ioc hpt
    have h2 : ∫ r in Ioc t (t + δ), g r * Real.exp (-lam * r) ≤
        ∫ r in Ioi t, g r * Real.exp (-lam * r) := by
      refine setIntegral_mono_set (hInt.mono_set hsub0) ?_ hsub_t.eventuallySubset
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (hg0 r (ht.trans hr.le)) (Real.exp_pos _).le
    exact h1.trans h2
  have heval : ∫ r in t..(t + δ), Real.exp (-lam * r) =
      Real.exp (-lam * t) * (1 - Real.exp (-lam * δ)) / lam := by
    have hderiv : ∀ r ∈ uIcc t (t + δ),
        HasDerivAt (fun s ↦ -Real.exp (-lam * s) / lam) (Real.exp (-lam * r)) r := by
      intro r _
      have hinner : HasDerivAt (fun s ↦ -lam * s) (-lam) r := by
        simpa using (hasDerivAt_id r).const_mul (-lam)
      convert (hinner.exp.neg).div_const lam using 1
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hIoc_int]
    have hexp_split : Real.exp (-lam * (t + δ)) = Real.exp (-lam * t) * Real.exp (-lam * δ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    ring
  have h1sub_pos : 0 < 1 - Real.exp (-lam * δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hlam hδ)))
  have hden_pos : 0 < Real.exp (-lam * t) * (1 - Real.exp (-lam * δ)) / lam :=
    div_pos (mul_pos (Real.exp_pos _) h1sub_pos) hlam
  have hbound := hlower.trans (hint t ht)
  rw [heval] at hbound
  have hsub_le : g t - A * δ ^ θ ≤
      (C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)) /
        (Real.exp (-lam * t) * (1 - Real.exp (-lam * δ)) / lam) :=
    (le_div_iff₀ hden_pos).mpr hbound
  have hrhs_eq :
      (C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)) /
          (Real.exp (-lam * t) * (1 - Real.exp (-lam * δ)) / lam) =
        (1 - Real.exp (-lam * δ))⁻¹ * lam * (C₀ * Real.exp (-(K - lam) * t) + D₀) := by
    have hexp_ne : Real.exp (-lam * t) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_K : Real.exp (-K * t) = Real.exp (-lam * t) * Real.exp (-(K - lam) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_K]
    field_simp [hlam.ne', h1sub_pos.ne', hexp_ne]
  have hrhs_nonneg : 0 ≤ C₀ * Real.exp (-(K - lam) * t) + D₀ := by
    have hnonneg : 0 ≤ ∫ r in Ioi t, g r * Real.exp (-lam * r) := by
      refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
      exact mul_nonneg (hg0 r (ht.trans hr.le)) (Real.exp_pos _).le
    have h0 := hnonneg.trans (hint t ht)
    have hfact : C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t) =
        Real.exp (-lam * t) * (C₀ * Real.exp (-(K - lam) * t) + D₀) := by
      have hexp_K : Real.exp (-K * t) = Real.exp (-lam * t) * Real.exp (-(K - lam) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_K]
      ring
    rw [hfact] at h0
    exact nonneg_of_mul_nonneg_right h0 (Real.exp_pos _)
  have hinv_le : (1 - Real.exp (-lam * δ))⁻¹ * lam ≤ lam + δ⁻¹ := by
    have h := mul_le_mul_of_nonneg_right (inv_one_sub_exp_neg_le (mul_pos hlam hδ)) hlam.le
    rw [neg_mul]
    have halg : (1 + (lam * δ)⁻¹) * lam = lam + δ⁻¹ := by
      field_simp [hlam.ne', hδ.ne']
    rwa [halg] at h
  rw [hrhs_eq] at hsub_le
  linarith [mul_le_mul_of_nonneg_right hinv_le hrhs_nonneg]

/-- **Hölder pointwise exponential decay extraction from discounted tail-integral decay**:
if `g` is continuous and nonnegative on `[0, ∞)`, satisfies `|g r - g t| ≤ A * (r - t) ^ θ` for
all `0 ≤ t ≤ r` (`A ≥ 0`, `θ > 0`), and `∫ r in Ioi t, g r * Real.exp (-lam * r) ≤
C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)` (`0 < lam < K`, `0 ≤ C₀, D₀`), then for all
`t ≥ 0`,
`g t ≤ (A + (1 + lam) * C₀) * Real.exp (-(θ / (1 + θ)) * (K - lam) * t) +
  (A + 1 + lam) * max D₀ (D₀ ^ (θ / (1 + θ)))`. -/
theorem holder_pointwise_exp_decay_of_integral_bound
    {g : ℝ → ℝ} {A θ lam K C₀ D₀ : ℝ}
    (hA : 0 ≤ A) (hθ : 0 < θ) (hlam : 0 < lam) (hlamK : lam < K)
    (hC₀ : 0 ≤ C₀) (hD₀ : 0 ≤ D₀)
    (hg : ContinuousOn g (Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hhol : ∀ t ≥ 0, ∀ r ≥ t, |g r - g t| ≤ A * (r - t) ^ θ)
    (hint : ∀ t ≥ 0,
      ∫ r in Ioi t, g r * Real.exp (-lam * r) ≤
        C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)) :
    ∀ t ≥ 0,
      g t ≤ (A + (1 + lam) * C₀) * Real.exp (-(θ / (1 + θ)) * (K - lam) * t) +
        (A + 1 + lam) * max D₀ (D₀ ^ (θ / (1 + θ))) := by
  intro t ht
  have hInt := integrableOn_mul_exp_neg_of_holder hA hlam hg hg0 hhol
  set q : ℝ := θ / (1 + θ)
  set p : ℝ := (K - lam) / (1 + θ)
  set δ : ℝ := max (Real.exp (-p * t)) (D₀ ^ (1 / (1 + θ)))
  have h1θ_pos : 0 < 1 + θ := by linarith
  have hKlam_pos : 0 < K - lam := sub_pos.mpr hlamK
  have hδ_pos : 0 < δ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hmain := holder_delta_bound hA hθ hlam hg0 hInt hhol hint ht hδ_pos
  have hpθ : p * θ = q * (K - lam) := by
    dsimp [p, q]
    ring
  have hKlam_sub_p : K - lam - p = q * (K - lam) := by
    dsimp [p, q]
    field_simp [h1θ_pos.ne']
    ring
  have hq_le_one : q ≤ 1 := (div_le_one h1θ_pos).mpr (by linarith)
  have hδ_rpow : δ ^ θ ≤ Real.exp (-q * (K - lam) * t) + D₀ ^ q := by
    rcases le_total (Real.exp (-p * t)) (D₀ ^ (1 / (1 + θ))) with hle | hle
    · have hδeq : δ = D₀ ^ (1 / (1 + θ)) := max_eq_right hle
      rw [hδeq, ← Real.rpow_mul hD₀]
      have h1 : 1 / (1 + θ) * θ = q := by
        dsimp [q]
        ring
      rw [h1]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · have hδeq : δ = Real.exp (-p * t) := max_eq_left hle
      rw [hδeq, ← Real.exp_mul]
      have hexp : (-p * t) * θ = -q * (K - lam) * t := by
        calc
          (-p * t) * θ = -(p * θ) * t := by ring
          _ = -q * (K - lam) * t := by rw [hpθ]; ring
      rw [hexp]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hD₀ q)
  have hδinv_exp : δ⁻¹ * (C₀ * Real.exp (-(K - lam) * t)) ≤ C₀ * Real.exp (-q * (K - lam) * t) := by
    have hδ_ge : Real.exp (-p * t) ≤ δ := le_max_left _ _
    have hinv_le : δ⁻¹ ≤ Real.exp (p * t) := by
      calc
        δ⁻¹ ≤ (Real.exp (-p * t))⁻¹ := inv_anti₀ (Real.exp_pos _) hδ_ge
        _ = Real.exp (p * t) := by rw [← Real.exp_neg, neg_mul, neg_neg]
    calc
      δ⁻¹ * (C₀ * Real.exp (-(K - lam) * t)) ≤
          Real.exp (p * t) * (C₀ * Real.exp (-(K - lam) * t)) :=
        mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hC₀ (Real.exp_pos _).le)
      _ = C₀ * (Real.exp (p * t) * Real.exp (-(K - lam) * t)) := by ring
      _ = C₀ * Real.exp (-q * (K - lam) * t) := by
        rw [← Real.exp_add]
        congr 2
        calc
          p * t + -(K - lam) * t = -(K - lam - p) * t := by ring
          _ = -q * (K - lam) * t := by rw [hKlam_sub_p]; ring
  have hlam_exp :
      lam * (C₀ * Real.exp (-(K - lam) * t)) ≤ lam * C₀ * Real.exp (-q * (K - lam) * t) := by
    have hexp_le : Real.exp (-(K - lam) * t) ≤ Real.exp (-q * (K - lam) * t) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hq_le_one (mul_nonneg hKlam_pos.le ht)
      linarith
    calc
      lam * (C₀ * Real.exp (-(K - lam) * t)) = lam * C₀ * Real.exp (-(K - lam) * t) := by ring
      _ ≤ lam * C₀ * Real.exp (-q * (K - lam) * t) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hlam.le hC₀)
  have hδinv_D₀ : δ⁻¹ * D₀ ≤ D₀ ^ q := by
    rcases hD₀.eq_or_lt with rfl | hD₀_pos
    · simpa using Real.rpow_nonneg le_rfl q
    · have hδ_ge : D₀ ^ (1 / (1 + θ)) ≤ δ := le_max_right _ _
      have hinv_le : δ⁻¹ ≤ D₀ ^ (-(1 / (1 + θ))) := by
        calc
          δ⁻¹ ≤ (D₀ ^ (1 / (1 + θ)))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hD₀_pos _) hδ_ge
          _ = D₀ ^ (-(1 / (1 + θ))) := (Real.rpow_neg hD₀ _).symm
      calc
        δ⁻¹ * D₀ ≤ D₀ ^ (-(1 / (1 + θ))) * D₀ := mul_le_mul_of_nonneg_right hinv_le hD₀
        _ = D₀ ^ (-(1 / (1 + θ))) * D₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = D₀ ^ (-(1 / (1 + θ)) + 1) := (Real.rpow_add hD₀_pos _ _).symm
        _ = D₀ ^ q := by
          congr 1
          dsimp [q]
          field_simp [h1θ_pos.ne']
          ring
  have hD₀_le : D₀ ≤ max D₀ (D₀ ^ q) := le_max_left _ _
  have hD₀q_le : D₀ ^ q ≤ max D₀ (D₀ ^ q) := le_max_right _ _
  calc
    g t ≤ A * δ ^ θ + (lam + δ⁻¹) * (C₀ * Real.exp (-(K - lam) * t) + D₀) := hmain
    _ ≤ A * (Real.exp (-q * (K - lam) * t) + D₀ ^ q) +
          (lam * (C₀ * Real.exp (-(K - lam) * t)) +
            δ⁻¹ * (C₀ * Real.exp (-(K - lam) * t)) + lam * D₀ + δ⁻¹ * D₀) := by
      have hA_le := mul_le_mul_of_nonneg_left hδ_rpow hA
      linarith
    _ ≤ (A * Real.exp (-q * (K - lam) * t) + A * max D₀ (D₀ ^ q)) +
          (lam * C₀ * Real.exp (-q * (K - lam) * t) +
            C₀ * Real.exp (-q * (K - lam) * t) +
            lam * max D₀ (D₀ ^ q) + max D₀ (D₀ ^ q)) := by
      have h1 := mul_le_mul_of_nonneg_left hD₀q_le hA
      have h2 := mul_le_mul_of_nonneg_left hD₀_le hlam.le
      have h3 := hδinv_D₀.trans hD₀q_le
      linarith
    _ = (A + (1 + lam) * C₀) * Real.exp (-(θ / (1 + θ)) * (K - lam) * t) +
          (A + 1 + lam) * max D₀ (D₀ ^ (θ / (1 + θ))) := by
      dsimp [q]
      ring

/-- General epsilon-error specialization of `holder_pointwise_exp_decay_of_integral_bound` when
`D₀ ≤ M_D * ε` with `1 ≤ M_D`. -/
theorem holder_pointwise_exp_decay_of_integral_bound_mul_eps
    {g : ℝ → ℝ} {A θ lam K C₀ D₀ M_D ε : ℝ}
    (hA : 0 ≤ A) (hθ : 0 < θ) (hlam : 0 < lam) (hlamK : lam < K)
    (hC₀ : 0 ≤ C₀) (hD₀ : 0 ≤ D₀) (hM_D : 1 ≤ M_D) (hε : 0 ≤ ε)
    (hD₀_le : D₀ ≤ M_D * ε)
    (hg : ContinuousOn g (Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hhol : ∀ t ≥ 0, ∀ r ≥ t, |g r - g t| ≤ A * (r - t) ^ θ)
    (hint : ∀ t ≥ 0,
      ∫ r in Ioi t, g r * Real.exp (-lam * r) ≤
        C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)) :
    ∀ t ≥ 0,
      g t ≤ (A + (1 + lam) * C₀) * Real.exp (-(θ / (1 + θ)) * (K - lam) * t) +
        (A + 1 + lam) * M_D * max ε (ε ^ (θ / (1 + θ))) := by
  intro t ht
  have hbase := holder_pointwise_exp_decay_of_integral_bound hA hθ hlam hlamK hC₀ hD₀
    hg hg0 hhol hint t ht
  set q : ℝ := θ / (1 + θ)
  have hq_nonneg : 0 ≤ q := div_nonneg hθ.le (by linarith)
  have hq_le_one : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1 : D₀ ≤ M_D * max ε (ε ^ q) :=
    hD₀_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
  have h2 : D₀ ^ q ≤ M_D * max ε (ε ^ q) := by
    calc
      D₀ ^ q ≤ (M_D * ε) ^ q := Real.rpow_le_rpow hD₀ hD₀_le hq_nonneg
      _ = M_D ^ q * ε ^ q := Real.mul_rpow (by linarith) hε
      _ ≤ M_D ^ (1 : ℝ) * ε ^ q :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM_D hq_le_one)
          (Real.rpow_nonneg hε q)
      _ = M_D * ε ^ q := by rw [Real.rpow_one]
      _ ≤ M_D * max ε (ε ^ q) := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have hmax : max D₀ (D₀ ^ q) ≤ M_D * max ε (ε ^ q) := max_le h1 h2
  have hcoeff : 0 ≤ A + 1 + lam := by linarith
  calc
    g t ≤ (A + (1 + lam) * C₀) * Real.exp (-q * (K - lam) * t) +
        (A + 1 + lam) * max D₀ (D₀ ^ q) := hbase
    _ ≤ (A + (1 + lam) * C₀) * Real.exp (-q * (K - lam) * t) +
        (A + 1 + lam) * (M_D * max ε (ε ^ q)) := by gcongr
    _ = (A + (1 + lam) * C₀) * Real.exp (-(θ / (1 + θ)) * (K - lam) * t) +
        (A + 1 + lam) * M_D * max ε (ε ^ (θ / (1 + θ))) := by
      dsimp [q]
      ring

/-- Epsilon-error specialization of `holder_pointwise_exp_decay_of_integral_bound` when
`D₀ ≤ (1 + (K - lam)⁻¹) * ε`. -/
theorem holder_pointwise_exp_decay_of_integral_bound_eps
    {g : ℝ → ℝ} {A θ lam K C₀ D₀ ε : ℝ}
    (hA : 0 ≤ A) (hθ : 0 < θ) (hlam : 0 < lam) (hlamK : lam < K)
    (hC₀ : 0 ≤ C₀) (hD₀ : 0 ≤ D₀) (hε : 0 ≤ ε)
    (hD₀_le : D₀ ≤ (1 + (K - lam)⁻¹) * ε)
    (hg : ContinuousOn g (Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hhol : ∀ t ≥ 0, ∀ r ≥ t, |g r - g t| ≤ A * (r - t) ^ θ)
    (hint : ∀ t ≥ 0,
      ∫ r in Ioi t, g r * Real.exp (-lam * r) ≤
        C₀ * Real.exp (-K * t) + D₀ * Real.exp (-lam * t)) :
    ∀ t ≥ 0,
      g t ≤ (A + (1 + lam) * C₀) * Real.exp (-(θ / (1 + θ)) * (K - lam) * t) +
        (A + 1 + lam) * (1 + (K - lam)⁻¹) * max ε (ε ^ (θ / (1 + θ))) :=
  holder_pointwise_exp_decay_of_integral_bound_mul_eps hA hθ hlam hlamK hC₀ hD₀
    (le_add_of_nonneg_right (inv_nonneg.mpr (sub_pos.mpr hlamK).le)) hε hD₀_le hg hg0 hhol hint

/-- Zero-error specialization of `holder_pointwise_exp_decay_of_integral_bound` (`D₀ = 0`). -/
theorem holder_pointwise_exp_decay_of_integral_bound_zero
    {g : ℝ → ℝ} {A θ lam K C₀ : ℝ}
    (hA : 0 ≤ A) (hθ : 0 < θ) (hlam : 0 < lam) (hlamK : lam < K) (hC₀ : 0 ≤ C₀)
    (hg : ContinuousOn g (Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t)
    (hhol : ∀ t ≥ 0, ∀ r ≥ t, |g r - g t| ≤ A * (r - t) ^ θ)
    (hint : ∀ t ≥ 0, ∫ r in Ioi t, g r * Real.exp (-lam * r) ≤ C₀ * Real.exp (-K * t)) :
    ∀ t ≥ 0, g t ≤ (A + (1 + lam) * C₀) * Real.exp (-(θ / (1 + θ)) * (K - lam) * t) := by
  intro t ht
  have h := holder_pointwise_exp_decay_of_integral_bound (D₀ := 0) hA hθ hlam hlamK hC₀ le_rfl
    hg hg0 hhol (fun s hs ↦ by simpa using hint s hs) t ht
  have hq_pos : 0 < θ / (1 + θ) := div_pos hθ (by linarith)
  have h0 : (0 : ℝ) ^ (θ / (1 + θ)) = 0 := Real.zero_rpow hq_pos.ne'
  simpa [h0] using h

/-- Vanishing of `liminf g atTop` for a nonnegative function bounded by an exponentially decaying
sequence escaping to `+∞`. -/
theorem liminf_eq_zero_of_exists_seq_le_exp
    {g s : ℝ → ℝ} {C ρ : ℝ} (hρ : 0 < ρ)
    (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hs_tend : Tendsto s atTop atTop)
    (hbound : ∀ t ≥ 0, g (s t) ≤ C * Real.exp (-ρ * t)) :
    liminf g atTop = 0 := by
  have htend_rhs : Tendsto (fun t ↦ C * Real.exp (-ρ * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-ρ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ))
    simpa [mul_zero] using tendsto_const_nhds.mul hexp
  have hfreq : ∀ ε > 0, ∃ᶠ x in atTop, g x ≤ ε := by
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    have hev_s : ∀ᶠ t in atTop, N ≤ s t := hs_tend.eventually (eventually_ge_atTop N)
    have hev_b : ∀ᶠ t in atTop, C * Real.exp (-ρ * t) ≤ ε :=
      htend_rhs.eventually (ge_mem_nhds hε)
    obtain ⟨t, ht0, htN, htε⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (hev_s.and hev_b)).exists
    exact ⟨s t, htN, (hbound t ht0).trans htε⟩
  have hbound_below : atTop.IsBoundedUnder (· ≥ ·) g :=
    ⟨0, (eventually_ge_atTop (0 : ℝ)).mono hg0⟩
  have hcobound : atTop.IsCoboundedUnder (· ≥ ·) g := by
    refine ⟨1, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨x, hax, hx1⟩ := (ha.and_frequently (hfreq 1 zero_lt_one)).exists
    exact hax.trans hx1
  have hge0 : 0 ≤ liminf g atTop :=
    le_liminf_of_le hcobound ((eventually_ge_atTop (0 : ℝ)).mono hg0)
  have hle0 : liminf g atTop ≤ 0 := by
    by_contra! hpos
    have hlt := liminf_le_of_frequently_le (hfreq (liminf g atTop / 2) (half_pos hpos)) hbound_below
    linarith
  exact le_antisymm hle0 hge0

/-- Asymptotic upper bound `0 ≤ limsup u atTop ≤ M` from `0 ≤ u t ≤ C * Real.exp (-δ * t) + M`
for `t ≥ 0` with `0 < δ`. -/
theorem limsup_le_of_le_exp_add
    {u : ℝ → ℝ} {C δ M : ℝ} (hδ : 0 < δ)
    (hu0 : ∀ t ≥ 0, 0 ≤ u t) (hbound : ∀ t ≥ 0, u t ≤ C * Real.exp (-δ * t) + M) :
    0 ≤ limsup u atTop ∧ limsup u atTop ≤ M := by
  have htend_exp : Tendsto (fun t ↦ C * Real.exp (-δ * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    simpa [mul_zero] using tendsto_const_nhds.mul hexp
  have hbound_above : atTop.IsBoundedUnder (· ≤ ·) u := by
    refine ⟨max C 0 + M, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-δ * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [ht, hδ]
    calc
      u t ≤ C * Real.exp (-δ * t) + M := hbound t ht
      _ ≤ max C 0 * Real.exp (-δ * t) + M := by
        gcongr
        exact le_max_left C 0
      _ ≤ max C 0 * 1 + M := by gcongr
      _ = max C 0 + M := by ring
  have hcobound : atTop.IsCoboundedUnder (· ≤ ·) u := by
    refine ⟨0, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨t, ht0, hta⟩ := ((eventually_ge_atTop (0 : ℝ)).and ha).exists
    exact (hu0 t ht0).trans hta
  have h0 : 0 ≤ limsup u atTop :=
    le_limsup_of_frequently_le ((eventually_ge_atTop (0 : ℝ)).mono hu0).frequently hbound_above
  have hM : limsup u atTop ≤ M := by
    by_contra! hgt
    let ε := (limsup u atTop - M) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hgt)
    have hev : ∀ᶠ t in atTop, u t ≤ M + ε := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), htend_exp.eventually (ge_mem_nhds hε)] with t
        ht0 htε
      linarith [hbound t ht0]
    have hle := limsup_le_of_le hcobound hev
    dsimp only [ε] at hle
    linarith
  exact ⟨h0, hM⟩

end DecayExtraction

end Papers.arxiv_2511_11122
