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

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Papers.arxiv_2511_11122.Gronwall

/-!
# Infinite-Horizon Exponential Tail-Integral Differentiation

Definition, splitting identity, absolute continuity, and almost-everywhere differentiation of
`tailExpIntegral lam φ t = ∫ s in Ioi t, φ s * Real.exp (-lam * (s - t))` (`arXiv:2511.11122`).

## Source correspondence
- `main.tex`, Sections 3--4.

## Formalization notes
None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_11122

/-! ### 4. Infinite-Horizon Tail-Integral Differentiation -/

section TailExpIntegral

/-- Exponentially discounted infinite-horizon tail integral of `φ` starting at `t`:
`∫ s in Ioi t, φ s * Real.exp (-lam * (s - t))`. -/
noncomputable def tailExpIntegral (lam : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, φ s * Real.exp (-lam * (s - t))

/-- Definitional unfolding equation for `tailExpIntegral`. -/
theorem tailExpIntegral_def (lam : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    tailExpIntegral lam φ t = ∫ s in Ioi t, φ s * Real.exp (-lam * (s - t)) := by rfl

@[simp, grind =]
theorem tailExpIntegral_zero_fun (lam t : ℝ) :
    tailExpIntegral lam (fun _ ↦ 0) t = 0 := by
  simp [tailExpIntegral_def]

@[simp]
theorem tailExpIntegral_const_mul (lam c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    tailExpIntegral lam (fun s ↦ c * φ s) t = c * tailExpIntegral lam φ t := by
  simp only [tailExpIntegral_def, mul_assoc, integral_const_mul]

/-- Additivity of `tailExpIntegral` when both weighted integrands are integrable on `(t, ∞)`. -/
theorem tailExpIntegral_add {lam : ℝ} {φ₁ φ₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntegrableOn (fun s ↦ φ₁ s * Real.exp (-lam * (s - t))) (Ioi t) volume)
    (h₂ : IntegrableOn (fun s ↦ φ₂ s * Real.exp (-lam * (s - t))) (Ioi t) volume) :
    tailExpIntegral lam (fun s ↦ φ₁ s + φ₂ s) t =
      tailExpIntegral lam φ₁ t + tailExpIntegral lam φ₂ t := by
  simp only [tailExpIntegral_def, add_mul]
  exact integral_add h₁ h₂

/-- Nonnegativity of `tailExpIntegral` when `φ` is nonnegative on `(t, ∞)`. -/
theorem tailExpIntegral_nonneg (lam : ℝ) {φ : ℝ → ℝ} {t : ℝ} (hφ : ∀ s ∈ Ioi t, 0 ≤ φ s) :
    0 ≤ tailExpIntegral lam φ t := by
  rw [tailExpIntegral_def]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (hφ s hs) (Real.exp_pos _).le

/-- Monotonicity of `tailExpIntegral` under pointwise domination on `(t, ∞)`. -/
theorem tailExpIntegral_mono {lam : ℝ} {φ₁ φ₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntegrableOn (fun s ↦ φ₁ s * Real.exp (-lam * (s - t))) (Ioi t) volume)
    (h₂ : IntegrableOn (fun s ↦ φ₂ s * Real.exp (-lam * (s - t))) (Ioi t) volume)
    (hle : ∀ᵐ s ∂volume.restrict (Ioi t), φ₁ s ≤ φ₂ s) :
    tailExpIntegral lam φ₁ t ≤ tailExpIntegral lam φ₂ t := by
  simp only [tailExpIntegral_def]
  refine integral_mono_ae h₁ h₂ ?_
  filter_upwards [hle] with s hs
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

/-- Time-shift invariance relating `tailExpIntegral` at `t` to a shifted integrand at `0`. -/
theorem tailExpIntegral_shift (lam : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    tailExpIntegral lam (fun u ↦ φ (t + u)) 0 = tailExpIntegral lam φ t := by
  simp only [tailExpIntegral_def, sub_zero]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_left_eq_self (μ := volume) _ t]
  congr 1
  ext u
  by_cases hu : 0 < u
  · have htu : t < t + u := by linarith
    simp [hu, htu]
  · have htu : ¬ t < t + u := by linarith
    simp [hu, htu]

/-- Explicit value of `tailExpIntegral` for a constant integrand when `0 < lam`. -/
@[simp]
theorem tailExpIntegral_const {lam : ℝ} (hlam : 0 < lam) (c t : ℝ) :
    tailExpIntegral lam (fun _ ↦ c) t = c / lam := by
  rw [← tailExpIntegral_shift, tailExpIntegral_def]
  simp only [sub_zero, integral_const_mul]
  rw [setIntegral_Ioi_exp_neg_mul hlam 0]
  simp [div_eq_mul_inv]

/-- A measurable function bounded a.e. on `(0, ∞)` is integrable against `Real.exp (-lam * s)` on
`(0, ∞)` whenever `0 < lam`. -/
theorem integrableOn_mul_exp_neg_of_abs_le {lam B : ℝ} {φ : ℝ → ℝ} (hlam : 0 < lam)
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hφB : ∀ᵐ s ∂volume.restrict (Ioi 0), |φ s| ≤ B) :
    IntegrableOn (fun s ↦ φ s * Real.exp (-lam * s)) (Ioi 0) volume := by
  have hexp : IntegrableOn (fun s ↦ max B 0 * Real.exp (-lam * s)) (Ioi 0) volume :=
    (exp_neg_integrableOn_Ioi 0 hlam).const_mul (max B 0)
  have hmeas : AEStronglyMeasurable (fun s ↦ φ s * Real.exp (-lam * s))
      (volume.restrict (Ioi 0)) :=
    hφm.mul (Continuous.continuousOn (by fun_prop) |>.aestronglyMeasurable measurableSet_Ioi)
  refine hexp.mono' hmeas ?_
  filter_upwards [hφB] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hs.trans (le_max_left B 0)) (Real.exp_pos _).le

private lemma intervalIntegrable_mul_exp_neg_of_integrableOn_zero {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun s ↦ φ s * Real.exp (-lam * s)) (Ioi 0) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ φ s * Real.exp (-lam * s)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hφ.mono_set fun _ hs ↦ ha.trans_lt hs.1

/-- **Splitting identity for `tailExpIntegral`**: for `t ≥ 0`,
`tailExpIntegral lam φ t = Real.exp (lam * t) * (tailExpIntegral lam φ 0 -
  ∫ s in (0 : ℝ)..t, φ s * Real.exp (-lam * s))`. -/
theorem tailExpIntegral_eq_exp_mul_sub {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun s ↦ φ s * Real.exp (-lam * s)) (Ioi 0) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    tailExpIntegral lam φ t =
      Real.exp (lam * t) *
        (tailExpIntegral lam φ 0 - ∫ s in (0 : ℝ)..t, φ s * Real.exp (-lam * s)) := by
  let ψ : ℝ → ℝ := fun s ↦ φ s * Real.exp (-lam * s)
  have hdisj : Disjoint (Ioc 0 t) (Ioi t) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hunion : Ioc 0 t ∪ Ioi t = Ioi 0 := Ioc_union_Ioi_eq_Ioi ht
  have hIoc : IntegrableOn ψ (Ioc 0 t) volume :=
    hφ.mono_set Ioc_subset_Ioi_self
  have hIoi : IntegrableOn ψ (Ioi t) volume := hφ.mono_set (Ioi_subset_Ioi ht)
  have hsplit : ∫ s in Ioi 0, ψ s = (∫ s in Ioc 0 t, ψ s) + ∫ s in Ioi t, ψ s := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioi hIoc hIoi
  have h0_eq : tailExpIntegral lam φ 0 = ∫ s in Ioi 0, ψ s := by
    simp [tailExpIntegral_def, ψ]
  have hIt_eq : ∫ s in Ioi t, ψ s = tailExpIntegral lam φ 0 - ∫ s in (0 : ℝ)..t, ψ s := by
    rw [h0_eq, hsplit, intervalIntegral.integral_of_le ht]
    ring
  have hpull : tailExpIntegral lam φ t = Real.exp (lam * t) * ∫ s in Ioi t, ψ s := by
    rw [tailExpIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [ψ]
    rw [← mul_assoc, mul_comm (Real.exp (lam * t)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hpull, hIt_eq]

/-- **Absolute continuity of `tailExpIntegral` on `[0, T]`** for any `T ≥ 0`. -/
theorem tailExpIntegral_absolutelyContinuousOnInterval {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun s ↦ φ s * Real.exp (-lam * s)) (Ioi 0) volume)
    {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (tailExpIntegral lam φ) 0 T := by
  let ψ : ℝ → ℝ := fun s ↦ φ s * Real.exp (-lam * s)
  have hψ_int : IntervalIntegrable ψ volume 0 T :=
    intervalIntegrable_mul_exp_neg_of_integrableOn_zero hφ le_rfl hT
  have hI_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, ψ s) 0 T :=
    hψ_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ tailExpIntegral lam φ 0) 0 T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (lam * t)) 0 T :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hprod_ac := hexp_ac.mul (hconst_ac.sub hI_ac)
  refine hprod_ac.congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  exact (tailExpIntegral_eq_exp_mul_sub hφ ht.1).symm

/-- **Absolute continuity of `tailExpIntegral` on `[a, b]`** for any `0 ≤ a ≤ b`. -/
theorem tailExpIntegral_absolutelyContinuousOnInterval_Icc {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun s ↦ φ s * Real.exp (-lam * s)) (Ioi 0) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (tailExpIntegral lam φ) a b := by
  have hsub : uIcc a b ⊆ uIcc 0 b := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha
  exact (tailExpIntegral_absolutelyContinuousOnInterval hφ (ha.trans hab)).mono hsub

/-- **Continuity of `tailExpIntegral` on `[0, ∞)`**. -/
theorem tailExpIntegral_continuousOn {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun s ↦ φ s * Real.exp (-lam * s)) (Ioi 0) volume) :
    ContinuousOn (tailExpIntegral lam φ) (Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hac := tailExpIntegral_absolutelyContinuousOnInterval hφ hT
  have hcont : ContinuousOn (tailExpIntegral lam φ) (Icc 0 (t + 1)) := by
    simpa only [uIcc_of_le hT] using hac.continuousOn
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, ?_⟩
    rintro x ⟨hx_lt, hx_ge⟩
    exact ⟨hx_ge, hx_lt.le⟩
  exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- **Almost-everywhere differentiation of `tailExpIntegral`**: for a.e. `t ∈ Ioi 0`,
`HasDerivAt (tailExpIntegral lam φ) (lam * tailExpIntegral lam φ t - φ t) t`. -/
theorem tailExpIntegral_ae_hasDerivAt {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun s ↦ φ s * Real.exp (-lam * s)) (Ioi 0) volume) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      HasDerivAt (tailExpIntegral lam φ) (lam * tailExpIntegral lam φ t - φ t) t := by
  let ψ : ℝ → ℝ := fun s ↦ φ s * Real.exp (-lam * s)
  let F : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * (tailExpIntegral lam φ 0 - ∫ s in (0 : ℝ)..t, ψ s)
  have hstep : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo 0 ((n : ℝ) + 1)),
      HasDerivAt (tailExpIntegral lam φ) (lam * tailExpIntegral lam φ t - φ t) t := by
    intro n
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hψ_int : IntervalIntegrable ψ volume 0 ((n : ℝ) + 1) :=
      intervalIntegrable_mul_exp_neg_of_integrableOn_zero hφ le_rfl hn_pos
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hψ_int.ae_hasDerivAt_integral] with t hIt ht
    have ht_uIcc : t ∈ uIcc 0 ((n : ℝ) + 1) := by
      rw [uIcc_of_le hn_pos]
      exact Ioo_subset_Icc_self ht
    have hI_deriv : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, ψ s) (ψ t) t :=
      hIt ht_uIcc 0 left_mem_uIcc
    have hexp_deriv : HasDerivAt (fun x ↦ Real.exp (lam * x)) (lam * Real.exp (lam * t)) t := by
      have hm : HasDerivAt (fun x ↦ lam * x) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      convert hm.exp using 1
      ring
    have hF_deriv : HasDerivAt F
        (lam * Real.exp (lam * t) * (tailExpIntegral lam φ 0 - ∫ s in (0 : ℝ)..t, ψ s) +
          Real.exp (lam * t) * (-ψ t)) t :=
      hexp_deriv.mul ((hasDerivAt_const t (tailExpIntegral lam φ 0)).sub hI_deriv |>.congr_deriv
        (by simp))
    have hF_eq : tailExpIntegral lam φ =ᶠ[𝓝 t] F := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact tailExpIntegral_eq_exp_mul_sub hφ hx.1.le
    have hderiv_val :
        lam * Real.exp (lam * t) * (tailExpIntegral lam φ 0 - ∫ s in (0 : ℝ)..t, ψ s) +
            Real.exp (lam * t) * (-ψ t) =
          lam * tailExpIntegral lam φ t - φ t := by
      have htail_t := tailExpIntegral_eq_exp_mul_sub hφ ht.1.le
      have hsub_cancel : Real.exp (lam * t) * (-ψ t) = -φ t := by
        dsimp only [ψ]
        calc
          Real.exp (lam * t) * -(φ t * Real.exp (-lam * t)) =
              -(φ t * (Real.exp (lam * t) * Real.exp (-lam * t))) := by ring
          _ = -φ t := by
            rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, mul_one]
      rw [mul_assoc, ← htail_t, hsub_cancel, sub_eq_add_neg]
    rw [hderiv_val] at hF_deriv
    exact hF_deriv.congr_of_eventuallyEq hF_eq
  have hnull : ∀ n : ℕ,
      volume {t | t ∈ Ioo 0 ((n : ℝ) + 1) ∧
        ¬ HasDerivAt (tailExpIntegral lam φ) (lam * tailExpIntegral lam φ t - φ t) t} = 0 := by
    intro n
    have hn := hstep n
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hn
    simpa only [not_imp, and_comm] using hn
  have hunion_null :
      volume (⋃ n : ℕ, {t | t ∈ Ioo 0 ((n : ℝ) + 1) ∧
        ¬ HasDerivAt (tailExpIntegral lam φ) (lam * tailExpIntegral lam φ t - φ t) t}) = 0 :=
    measure_iUnion_null hnull
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  refine measure_mono_null (fun t ht_bad ↦ ?_) hunion_null
  rw [mem_ofPred_eq, not_imp] at ht_bad
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact mem_iUnion.mpr ⟨n, ⟨ht_bad.1, by linarith⟩, ht_bad.2⟩

/-- Almost-everywhere differentiation of `tailExpIntegral` restricted to `Ioc a b` for `0 ≤ a`. -/
theorem tailExpIntegral_ae_hasDerivAt_Ioc {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun s ↦ φ s * Real.exp (-lam * s)) (Ioi 0) volume)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      HasDerivAt (tailExpIntegral lam φ) (lam * tailExpIntegral lam φ t - φ t) t :=
  ae_mono (Measure.restrict_mono (show Ioc a b ⊆ Ioi 0 from fun _ hs ↦ ha.trans_lt hs.1) le_rfl)
    (tailExpIntegral_ae_hasDerivAt hφ)

/-- Splitting identity for `tailExpIntegral` under bounded measurable `φ`. -/
theorem tailExpIntegral_eq_exp_mul_sub_of_abs_le {lam B : ℝ} {φ : ℝ → ℝ} (hlam : 0 < lam)
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hφB : ∀ s ≥ 0, |φ s| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    tailExpIntegral lam φ t =
      Real.exp (lam * t) *
        (tailExpIntegral lam φ 0 - ∫ s in (0 : ℝ)..t, φ s * Real.exp (-lam * s)) := by
  have hInt := integrableOn_mul_exp_neg_of_abs_le hlam hφm
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ hφB s hs.le))
  exact tailExpIntegral_eq_exp_mul_sub hInt ht

/-- Absolute continuity of `tailExpIntegral` on `[0, T]` under bounded measurable `φ`. -/
theorem tailExpIntegral_absolutelyContinuousOnInterval_of_abs_le {lam B : ℝ} {φ : ℝ → ℝ}
    (hlam : 0 < lam) (hφm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hφB : ∀ s ≥ 0, |φ s| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (tailExpIntegral lam φ) 0 T := by
  have hInt := integrableOn_mul_exp_neg_of_abs_le hlam hφm
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ hφB s hs.le))
  exact tailExpIntegral_absolutelyContinuousOnInterval hInt hT

/-- Almost-everywhere differentiation of `tailExpIntegral` under bounded measurable `φ`. -/
theorem tailExpIntegral_ae_hasDerivAt_of_abs_le {lam B : ℝ} {φ : ℝ → ℝ} (hlam : 0 < lam)
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hφB : ∀ s ≥ 0, |φ s| ≤ B) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      HasDerivAt (tailExpIntegral lam φ) (lam * tailExpIntegral lam φ t - φ t) t := by
  have hInt := integrableOn_mul_exp_neg_of_abs_le hlam hφm
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ hφB s hs.le))
  exact tailExpIntegral_ae_hasDerivAt hInt

end TailExpIntegral


end Papers.arxiv_2511_11122
