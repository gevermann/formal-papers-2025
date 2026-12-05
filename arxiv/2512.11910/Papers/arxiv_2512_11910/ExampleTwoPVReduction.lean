module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2512_11910.ExampleTwoPVHelpers

/-!
# Shared Branch Principal-Value Reduction in `u`-Space

Proves `tendsto_branch_pv_uSpace`: for any strictly increasing diffeomorphism `x_fn : ℝ → S` onto
an open interval `S` with inverse `u_fn` having positive derivative at the zero `r = x_fn 0`, the
excised branch integral `∫ x in S \ Ioo (r - ε) (r + ε), x * Real.csch (u_fn x)` is eventually
Lebesgue-integrable and converges as `ε → 0⁺` to the symmetric branch-difference integral
`∫ u in Ioi 0, (x_fn u * deriv x_fn u - x_fn (-u) * deriv x_fn (-u)) * Real.csch u`.

## Main declarations

- `Papers.«arxiv-2512.11910».tendsto_branch_pv_uSpace`: general excised branch PV reduction.

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 1 and Section 3,
  Example 2 (`EIMT.tex:16, 33, 89–94`).
-/

namespace Papers.arxiv_2512_11910

open MeasureTheory Set Filter Topology Real

public section

private lemma setIntegral_Ioc_one_div {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    ∫ u in Ioc c d, (1 : ℝ) / u = Real.log (d / c) := by
  rw [← intervalIntegral.integral_of_le hcd]
  have hderiv : ∀ x ∈ uIcc c d, HasDerivAt Real.log (1 / x) x := fun x hx => by
    rw [uIcc_of_le hcd] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hc hx.1
    simpa only [one_div] using Real.hasDerivAt_log hx_pos.ne'
  have hint : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div continuousOn_id fun x hx => ?_
    rw [uIcc_of_le hcd] at hx
    exact (lt_of_lt_of_le hc hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div (lt_of_lt_of_le hc hcd).ne' hc.ne']

private lemma setIntegral_Iio_neg_eq (a : ℝ) (g : ℝ → ℝ) :
    ∫ u in Iio (-a), g u = ∫ v in Ioi a, g (-v) := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic, ← integral_comp_neg_Ioi a g]

private lemma integrableOn_Iio_neg_iff (a : ℝ) (g : ℝ → ℝ) :
    IntegrableOn g (Iio (-a)) ↔ IntegrableOn (fun v : ℝ => g (-v)) (Ioi a) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (-a) = Ioi a := by ext v; simp
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := g) (s := Iio (-a))
  change IntegrableOn (g ∘ Neg.neg) (Neg.neg ⁻¹' Iio (-a)) volume ↔
    IntegrableOn g (Iio (-a)) volume at h
  rw [hpre] at h
  simpa [Function.comp_def] using h.symm

private lemma abs_csch_mul_sub_pole_le {p : ℝ → ℝ} {p' δ₀ : ℝ}
    (hp_lip : ∀ u ∈ Ioc (0 : ℝ) δ₀,
      |p u - p 0| ≤ (|p'| + 1) * u ∧ |p (-u) - p 0| ≤ (|p'| + 1) * u)
    (hδ0_le : δ₀ ≤ 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) δ₀) :
    |p u * Real.csch u - p 0 * (1 / u)| ≤ (|p'| + 1) + 2 * |p 0| ∧
      |p (-u) * Real.csch u - p 0 * (1 / u)| ≤ (|p'| + 1) + 2 * |p 0| := by
  have hu0 : 0 < u := hu.1
  have hu1 : u ≤ 1 := le_trans hu.2 hδ0_le
  have hcsch := csch_le_inv_of_pos hu0
  have hsub := csch_sub_inv_abs_le hu0 hu1
  obtain ⟨hl1, hl2⟩ := hp_lip u hu
  refine ⟨?_, ?_⟩
  · have hid : p u * Real.csch u - p 0 * (1 / u) =
        (p u - p 0) * Real.csch u + p 0 * (Real.csch u - 1 / u) := by ring
    rw [hid]
    calc |(p u - p 0) * Real.csch u + p 0 * (Real.csch u - 1 / u)|
        ≤ |(p u - p 0) * Real.csch u| + |p 0 * (Real.csch u - 1 / u)| := abs_add_le _ _
      _ = |p u - p 0| * Real.csch u + |p 0| * |Real.csch u - 1 / u| := by
          rw [abs_mul, abs_mul, abs_of_pos hcsch.1]
      _ ≤ ((|p'| + 1) * u) * (1 / u) + |p 0| * 2 :=
          add_le_add (mul_le_mul hl1 hcsch.2 hcsch.1.le (by positivity))
            (mul_le_mul_of_nonneg_left hsub (abs_nonneg _))
      _ = (|p'| + 1) + 2 * |p 0| := by field_simp [hu0.ne']
  · have hid : p (-u) * Real.csch u - p 0 * (1 / u) =
        (p (-u) - p 0) * Real.csch u + p 0 * (Real.csch u - 1 / u) := by ring
    rw [hid]
    calc |(p (-u) - p 0) * Real.csch u + p 0 * (Real.csch u - 1 / u)|
        ≤ |(p (-u) - p 0) * Real.csch u| + |p 0 * (Real.csch u - 1 / u)| := abs_add_le _ _
      _ = |p (-u) - p 0| * Real.csch u + |p 0| * |Real.csch u - 1 / u| := by
          rw [abs_mul, abs_mul, abs_of_pos hcsch.1]
      _ ≤ ((|p'| + 1) * u) * (1 / u) + |p 0| * 2 :=
          add_le_add (mul_le_mul hl2 hcsch.2 hcsch.1.le (by positivity))
            (mul_le_mul_of_nonneg_left hsub (abs_nonneg _))
      _ = (|p'| + 1) + 2 * |p 0| := by field_simp [hu0.ne']

private lemma abs_integral_Ioc_sub_pole_le {q : ℝ → ℝ} {p₀ K c d : ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hq_int : IntegrableOn q (Ioc c d))
    (hq_bound : ∀ u ∈ Ioc c d, |q u - p₀ * (1 / u)| ≤ K) :
    |∫ u in Ioc c d, q u| ≤ |p₀| * |Real.log (d / c)| + K * (d - c) := by
  have hpole_int : IntegrableOn (fun u : ℝ => p₀ * (1 / u)) (Ioc c d) := by
    have hcont : ContinuousOn (fun u : ℝ => p₀ * (1 / u)) (Icc c d) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id fun u hu =>
        (lt_of_lt_of_le hc hu.1).ne')
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : ∫ u in Ioc c d, q u =
      (∫ u in Ioc c d, (q u - p₀ * (1 / u))) + ∫ u in Ioc c d, p₀ * (1 / u) := by
    have hsub := integral_sub hq_int hpole_int
    change ∫ u in Ioc c d, (q u - p₀ * (1 / u)) =
      (∫ u in Ioc c d, q u) - ∫ u in Ioc c d, p₀ * (1 / u) at hsub
    linarith
  have hrem_le : |∫ u in Ioc c d, (q u - p₀ * (1 / u))| ≤ K * (d - c) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc c d)
      (f := fun u => q u - p₀ * (1 / u)) measure_Ioc_lt_top (fun u hu => by
        rw [Real.norm_eq_abs]; exact hq_bound u hu)
    rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hcd] at h
    exact h
  have hpole_eq : ∫ u in Ioc c d, p₀ * (1 / u) = p₀ * Real.log (d / c) := by
    rw [integral_const_mul, setIntegral_Ioc_one_div hc hcd]
  rw [hsplit, hpole_eq]
  calc |(∫ u in Ioc c d, (q u - p₀ * (1 / u))) + p₀ * Real.log (d / c)|
      ≤ |∫ u in Ioc c d, (q u - p₀ * (1 / u))| + |p₀ * Real.log (d / c)| := abs_add_le _ _
    _ ≤ K * (d - c) + |p₀| * |Real.log (d / c)| := by rw [abs_mul]; linarith
    _ = |p₀| * |Real.log (d / c)| + K * (d - c) := by ring

/-- **Branch principal-value reduction in `u`-space**:
given an open set `S`, a strictly increasing branch `x_fn : ℝ → S` with inverse `u_fn`
differentiable with positive derivative at `r = x_fn 0`, and regularity/growth bounds on
`p(u) = x_fn(u) * x_fn'(u)`, the excised integral on `S \ Ioo (r - ε) (r + ε)` is eventually
integrable and converges as `ε → 0⁺` to `∫ u in Ioi 0, (p u - p (-u)) * Real.csch u`. -/
theorem tendsto_branch_pv_uSpace {S : Set ℝ} (hS_open : IsOpen S)
    {u_fn x_fn : ℝ → ℝ} (hx_mem : ∀ u : ℝ, x_fn u ∈ S)
    (hu_x : ∀ u : ℝ, u_fn (x_fn u) = u) (hx_u : ∀ x ∈ S, x_fn (u_fn x) = x)
    (hx_mono : StrictMono x_fn) (hx_diff : ∀ u : ℝ, DifferentiableAt ℝ x_fn u)
    (hu_deriv : ∃ u' > 0, HasDerivAt u_fn u' (x_fn 0))
    (hp_meas : Measurable (fun u : ℝ => x_fn u * deriv x_fn u))
    (hp_deriv : ∃ p', HasDerivAt (fun u : ℝ => x_fn u * deriv x_fn u) p' 0)
    (hp_bound : ∃ C : ℝ, ∀ u : ℝ, |x_fn u * deriv x_fn u| ≤ C * (|u| + 1)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun x : ℝ => x * Real.csch (u_fn x))
        (S \ Ioo (x_fn 0 - ε) (x_fn 0 + ε))) ∧
      Tendsto (fun ε : ℝ =>
        ∫ x in (S \ Ioo (x_fn 0 - ε) (x_fn 0 + ε)), x * Real.csch (u_fn x))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u : ℝ in Ioi 0,
          (x_fn u * deriv x_fn u - x_fn (-u) * deriv x_fn (-u)) * Real.csch u)) := by
  let r : ℝ := x_fn 0
  let p : ℝ → ℝ := fun u => x_fn u * deriv x_fn u
  obtain ⟨u', hu'_pos, hu_d⟩ := hu_deriv
  obtain ⟨p', hp_d⟩ := hp_deriv
  obtain ⟨C, hC_le⟩ := hp_bound
  let C₀ : ℝ := max C 0
  have hC₀_pos : ∀ u > 0, |p u| ≤ C₀ * (u + 1) := fun u hu => by
    have h := hC_le u
    rw [abs_of_pos hu] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hC₀_neg : ∀ u > 0, |p (-u)| ≤ C₀ * (u + 1) := fun u hu => by
    have h := hC_le (-u)
    rw [abs_neg, abs_of_pos hu] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hp_neg_meas : Measurable (fun u : ℝ => p (-u)) := hp_meas.comp measurable_neg
  have hpos_int : ∀ {δ : ℝ}, 0 < δ →
      IntegrableOn (fun u : ℝ => p u * Real.csch u) (Ioi δ) := fun hδ =>
    integrableOn_branch_tail_of_bdd hp_meas hδ hC₀_pos
  have hneg_int : ∀ {δ : ℝ}, 0 < δ →
      IntegrableOn (fun u : ℝ => p (-u) * Real.csch u) (Ioi δ) := fun hδ =>
    integrableOn_branch_tail_of_bdd hp_neg_meas hδ hC₀_neg
  have hdiff_int : IntegrableOn (fun u : ℝ => (p u - p (-u)) * Real.csch u) (Ioi 0) :=
    integrableOn_branch_diff_of_hasDerivAt hp_meas hp_d (C := 2 * C₀) fun u hu => by
      calc |p u - p (-u)| ≤ |p u| + |p (-u)| := abs_sub _ _
        _ ≤ C₀ * (u + 1) + C₀ * (u + 1) := add_le_add (hC₀_pos u hu) (hC₀_neg u hu)
        _ = (2 * C₀) * (u + 1) := by ring
  obtain ⟨δS, hδS_pos, hδS_sub⟩ := Metric.isOpen_iff.mp hS_open r (hx_mem 0)
  let a : ℝ → ℝ := fun ε => -u_fn (r - ε)
  let b : ℝ → ℝ := fun ε => u_fn (r + ε)
  have hab_setup : ∀ ε ∈ Ioo (0 : ℝ) δS,
      0 < a ε ∧ 0 < b ε ∧
        IntegrableOn (fun x : ℝ => x * Real.csch (u_fn x)) (S \ Ioo (r - ε) (r + ε)) ∧
        ∫ x in (S \ Ioo (r - ε) (r + ε)), x * Real.csch (u_fn x) =
          (∫ u in Ioi (b ε), p u * Real.csch u) - ∫ u in Ioi (a ε), p (-u) * Real.csch u := by
    intro ε hε
    have hr_sub : r - ε ∈ S := hδS_sub (by
      rw [Metric.mem_ball, Real.dist_eq]
      simpa [abs_of_pos hε.1] using hε.2)
    have hr_add : r + ε ∈ S := hδS_sub (by
      rw [Metric.mem_ball, Real.dist_eq]
      simpa [abs_of_pos hε.1] using hε.2)
    have ha_pos : 0 < a ε := by
      have hlt : x_fn (-a ε) < x_fn 0 := by
        dsimp [a]; rw [neg_neg, hx_u (r - ε) hr_sub]; exact sub_lt_self r hε.1
      have := hx_mono.lt_iff_lt.mp hlt
      linarith
    have hb_pos : 0 < b ε := by
      have hlt : x_fn 0 < x_fn (b ε) := by
        dsimp [b]; rw [hx_u (r + ε) hr_add]; exact lt_add_of_pos_right r hε.1
      exact hx_mono.lt_iff_lt.mp hlt
    let U : Set ℝ := Iic (-a ε) ∪ Ici (b ε)
    have hU_meas : MeasurableSet U := measurableSet_Iic.union measurableSet_Ici
    have himg : x_fn '' U = S \ Ioo (r - ε) (r + ε) := by
      ext x
      constructor
      · rintro ⟨u, huU, rfl⟩
        refine ⟨hx_mem u, ?_⟩
        rintro ⟨h1, h2⟩
        rcases huU with huL | huR
        · have hle : x_fn u ≤ x_fn (-a ε) := hx_mono.monotone huL
          dsimp [a] at hle; rw [neg_neg, hx_u (r - ε) hr_sub] at hle
          linarith
        · have hle : x_fn (b ε) ≤ x_fn u := hx_mono.monotone huR
          dsimp [b] at hle; rw [hx_u (r + ε) hr_add] at hle
          linarith
      · rintro ⟨hxS, hx_not⟩
        refine ⟨u_fn x, ?_, hx_u x hxS⟩
        simp only [mem_Ioo, not_and_or, not_lt] at hx_not
        rcases hx_not with h1 | h2
        · left; refine hx_mono.le_iff_le.mp ?_
          dsimp [a]; rw [neg_neg, hx_u x hxS, hx_u (r - ε) hr_sub]; exact h1
        · right; refine hx_mono.le_iff_le.mp ?_
          dsimp [b]; rw [hx_u x hxS, hx_u (r + ε) hr_add]; exact h2
    have hderiv_at : ∀ u ∈ U, HasDerivAt x_fn (deriv x_fn u) u := fun u _ =>
      (hx_diff u).hasDerivAt
    have hAE_U : (U : Set ℝ) =ᵐ[volume] Iio (-a ε) ∪ Ioi (b ε) :=
      Iio_ae_eq_Iic.symm.union Ioi_ae_eq_Ici.symm
    have hIio_int : IntegrableOn (fun u : ℝ => p u * Real.csch u) (Iio (-a ε)) := by
      rw [integrableOn_Iio_neg_iff]
      refine (hneg_int ha_pos).neg.congr_fun (fun v _ => ?_) measurableSet_Ioi
      dsimp only [Pi.neg_apply]
      rw [Real.csch_neg]
      ring
    have hIoi_int : IntegrableOn (fun u : ℝ => p u * Real.csch u) (Ioi (b ε)) :=
      hpos_int hb_pos
    have hU_int : IntegrableOn (fun u : ℝ => p u * Real.csch u) U := by
      rw [integrableOn_congr_set_ae hAE_U]
      exact hIio_int.union hIoi_int
    have hU_int' : IntegrableOn (fun u : ℝ => deriv x_fn u • (x_fn u * Real.csch (u_fn (x_fn u))))
        U := by
      refine hU_int.congr_fun (fun u _ => ?_) hU_meas
      rw [hu_x u, smul_eq_mul]
      dsimp [p]
      ring
    have hint_S : IntegrableOn (fun x : ℝ => x * Real.csch (u_fn x))
        (S \ Ioo (r - ε) (r + ε)) := by
      rw [← himg]
      exact (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hU_meas
        (fun u hu => (hderiv_at u hu).hasDerivWithinAt) (hx_mono.monotone.monotoneOn U) _).mpr
        hU_int'
    have hint_eq : ∫ x in (S \ Ioo (r - ε) (r + ε)), x * Real.csch (u_fn x) =
        (∫ u in Ioi (b ε), p u * Real.csch u) - ∫ u in Ioi (a ε), p (-u) * Real.csch u := by
      rw [← himg, integral_image_eq_integral_deriv_smul_of_monotoneOn hU_meas
        (fun u hu => (hderiv_at u hu).hasDerivWithinAt) (hx_mono.monotone.monotoneOn U) _]
      have hcongr1 : ∫ u in U, deriv x_fn u • (x_fn u * Real.csch (u_fn (x_fn u))) =
          ∫ u in U, p u * Real.csch u := by
        refine setIntegral_congr_fun hU_meas fun u _ => ?_
        rw [hu_x u, smul_eq_mul]; dsimp [p]; ring
      have hdisj : Disjoint (Iio (-a ε)) (Ioi (b ε)) :=
        Set.disjoint_left.mpr fun u h1 h2 => by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
      rw [hcongr1, setIntegral_congr_set hAE_U,
        setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int,
        setIntegral_Iio_neg_eq (a ε) (fun u => p u * Real.csch u)]
      have hneg_eq : ∫ v in Ioi (a ε), p (-v) * Real.csch (-v) =
          -∫ v in Ioi (a ε), p (-v) * Real.csch v := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        rw [Real.csch_neg]; ring
      rw [hneg_eq]
      ring
    exact ⟨ha_pos, hb_pos, hint_S, hint_eq⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hδS_pos] with ε hε
    exact (hab_setup ε hε).2.2.1
  · have hid_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ha_tend : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hu_r : u_fn r = 0 := hu_x 0
      have hsub_r : Tendsto (fun ε : ℝ => r - ε) (𝓝[>] 0) (𝓝 r) := by
        simpa using (tendsto_const_nhds (x := r)).sub hid_nhds
      have hlim := (hu_d.continuousAt.tendsto.comp hsub_r).neg
      change Tendsto a (𝓝[>] 0) (𝓝 (-u_fn r)) at hlim
      rwa [hu_r, neg_zero] at hlim
    have hb_tend : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hu_r : u_fn r = 0 := hu_x 0
      have hadd_r : Tendsto (fun ε : ℝ => r + ε) (𝓝[>] 0) (𝓝 r) := by
        simpa using (tendsto_const_nhds (x := r)).add hid_nhds
      have hlim := hu_d.continuousAt.tendsto.comp hadd_r
      change Tendsto b (𝓝[>] 0) (𝓝 (u_fn r)) at hlim
      rwa [hu_r] at hlim
    have hb_div : Tendsto (fun ε : ℝ => b ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 u') := by
      have hadd_within : Tendsto (fun ε : ℝ => r + ε) (𝓝[>] 0) (𝓝[≠] r) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_const_nhds (x := r)).add hid_nhds)
          (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [mem_Ioi.mp hε]))
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hu_d).comp hadd_within
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      change slope u_fn (x_fn 0) (x_fn 0 + ε) = u_fn (x_fn 0 + ε) / ε
      rw [slope_def_field, hu_x 0, sub_zero, add_sub_cancel_left]
    have ha_div : Tendsto (fun ε : ℝ => a ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 u') := by
      have hsub_within : Tendsto (fun ε : ℝ => r - ε) (𝓝[>] 0) (𝓝[≠] r) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_const_nhds (x := r)).sub hid_nhds)
          (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [mem_Ioi.mp hε]))
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hu_d).comp hsub_within
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      change slope u_fn (x_fn 0) (x_fn 0 - ε) = (-u_fn (x_fn 0 - ε)) / ε
      rw [slope_def_field, hu_x 0, sub_zero, sub_sub_cancel_left]
      ring
    have hratio : Tendsto (fun ε : ℝ => b ε / a ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hq := (hb_div.div ha_div hu'_pos.ne')
      rw [div_self hu'_pos.ne'] at hq
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_ne : ε ≠ 0 := (mem_Ioi.mp hε).ne'
      change (b ε / ε) / (a ε / ε) = b ε / a ε
      field_simp [hε_ne]
    have hlog_tend : Tendsto (fun ε : ℝ => Real.log (b ε / a ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    let d : ℝ → ℝ := fun ε => max (a ε) (b ε)
    have hd_tend : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ha_tend.max hb_tend
    let g : ℝ → ℝ := fun u => (p u - p (-u)) * Real.csch u
    have hmain_lim : Tendsto (fun ε : ℝ => ∫ u in Ioi (d ε), g u) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u in Ioi 0, g u)) := by
      have hdom : Tendsto (fun ε : ℝ => ∫ u in Ioi 0, (Ioi (d ε)).indicator g u) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ u in Ioi 0, g u)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖g u‖)
          ?_ ?_ hdiff_int.norm ?_
        · exact Eventually.of_forall fun ε =>
            hdiff_int.aestronglyMeasurable.indicator measurableSet_Ioi
        · exact Eventually.of_forall fun ε => ae_of_all _ fun u => by
            by_cases hu : u ∈ Ioi (d ε) <;> simp [hu]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hd_tend (Iio_mem_nhds (mem_Ioi.mp hu))] with ε hε
          simp [mem_Ioi.mp hε]
      refine hdom.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδS_pos] with ε hε
      have hd_pos : 0 < d ε := lt_max_of_lt_left (hab_setup ε hε).1
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hd_pos.le]
    obtain ⟨δ₀, hδ0_pos, hδ0_le, hδ0_lip⟩ := abs_sub_le_mul_of_hasDerivAt_zero hp_d
    let K : ℝ := (|p'| + 1) + 2 * |p 0|
    have hdiff_lim : Tendsto (fun ε : ℝ =>
        (∫ x in (S \ Ioo (r - ε) (r + ε)), x * Real.csch (u_fn x)) -
          ∫ u in Ioi (d ε), g u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hbound_tend : Tendsto (fun ε : ℝ =>
          |p 0| * |Real.log (b ε / a ε)| + K * |b ε - a ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 := (hlog_tend.abs).const_mul |p 0|
        have h2 := ((hb_tend.sub ha_tend).abs).const_mul K
        simpa using h1.add h2
      refine squeeze_zero_norm' ?_ hbound_tend
      filter_upwards [Ioo_mem_nhdsGT hδS_pos, hd_tend (Iic_mem_nhds hδ0_pos)] with ε hε hd_le
      obtain ⟨ha_pos, hb_pos, _, heq_I⟩ := hab_setup ε hε
      rw [heq_I, Real.norm_eq_abs]
      rcases le_total (a ε) (b ε) with hab | hba
      · have hd_eq : d ε = b ε := max_eq_right hab
        have hsplit : ∫ u in Ioi (a ε), p (-u) * Real.csch u =
            (∫ u in Ioc (a ε) (b ε), p (-u) * Real.csch u) +
              ∫ u in Ioi (b ε), p (-u) * Real.csch u := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi hab,
            setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            ((hneg_int ha_pos).mono_set fun _ hx => hx.1) (hneg_int hb_pos)]
        have hsub_eq : ∫ u in Ioi (b ε), g u =
            (∫ u in Ioi (b ε), p u * Real.csch u) - ∫ u in Ioi (b ε), p (-u) * Real.csch u := by
          rw [← integral_sub (hpos_int hb_pos) (hneg_int hb_pos)]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by dsimp [g]; ring
        have hid : ((∫ u in Ioi (b ε), p u * Real.csch u) -
              ∫ u in Ioi (a ε), p (-u) * Real.csch u) - ∫ u in Ioi (d ε), g u =
            -(∫ u in Ioc (a ε) (b ε), p (-u) * Real.csch u) := by
          rw [hd_eq, hsplit, hsub_eq]; ring
        rw [hid, abs_neg]
        have hIoc_int : IntegrableOn (fun u : ℝ => p (-u) * Real.csch u) (Ioc (a ε) (b ε)) :=
          (hneg_int ha_pos).mono_set Ioc_subset_Ioi_self
        have hIoc_bd : ∀ u ∈ Ioc (a ε) (b ε), |p (-u) * Real.csch u - p 0 * (1 / u)| ≤ K :=
          fun u hu => (abs_csch_mul_sub_pole_le hδ0_lip hδ0_le
            ⟨lt_trans ha_pos hu.1, le_trans hu.2 (hd_eq ▸ hd_le)⟩).2
        have hres := abs_integral_Ioc_sub_pole_le ha_pos hab hIoc_int hIoc_bd
        rwa [abs_of_nonneg (sub_nonneg.mpr hab)]
      · have hd_eq : d ε = a ε := max_eq_left hba
        have hsplit : ∫ u in Ioi (b ε), p u * Real.csch u =
            (∫ u in Ioc (b ε) (a ε), p u * Real.csch u) +
              ∫ u in Ioi (a ε), p u * Real.csch u := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi hba,
            setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            ((hpos_int hb_pos).mono_set fun _ hx => hx.1) (hpos_int ha_pos)]
        have hsub_eq : ∫ u in Ioi (a ε), g u =
            (∫ u in Ioi (a ε), p u * Real.csch u) - ∫ u in Ioi (a ε), p (-u) * Real.csch u := by
          rw [← integral_sub (hpos_int ha_pos) (hneg_int ha_pos)]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by dsimp [g]; ring
        have hid : ((∫ u in Ioi (b ε), p u * Real.csch u) -
              ∫ u in Ioi (a ε), p (-u) * Real.csch u) - ∫ u in Ioi (d ε), g u =
            ∫ u in Ioc (b ε) (a ε), p u * Real.csch u := by
          rw [hd_eq, hsplit, hsub_eq]; ring
        rw [hid]
        have hIoc_int : IntegrableOn (fun u : ℝ => p u * Real.csch u) (Ioc (b ε) (a ε)) :=
          (hpos_int hb_pos).mono_set Ioc_subset_Ioi_self
        have hIoc_bd : ∀ u ∈ Ioc (b ε) (a ε), |p u * Real.csch u - p 0 * (1 / u)| ≤ K :=
          fun u hu => (abs_csch_mul_sub_pole_le hδ0_lip hδ0_le
            ⟨lt_trans hb_pos hu.1, le_trans hu.2 (hd_eq ▸ hd_le)⟩).1
        have hres := abs_integral_Ioc_sub_pole_le hb_pos hba hIoc_int hIoc_bd
        have hlog_eq : |Real.log (a ε / b ε)| = |Real.log (b ε / a ε)| := by
          rw [← inv_div (b ε) (a ε), Real.log_inv, abs_neg]
        have habs_sub : a ε - b ε = |b ε - a ε| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
        rw [hlog_eq, habs_sub] at hres
        exact hres
    simpa only [sub_add_cancel, zero_add] using hdiff_lim.add hmain_lim

end

end Papers.arxiv_2512_11910
