module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Cumulative Rates, Right-Derivative Tools, and Non-Homogeneous Poisson Processes

Foundational utilities and canonical non-homogeneous Poisson process constructions for Cinque and
Orsingher (*Interacting point processes*, `arXiv:2510.12531`):
- cumulative rate integrals $\Lambda(s, t) = \int_s^t \lambda(r)\,dr$ (`cumulativeRate`);
- right-derivative constancy (`eq_const_of_hasDerivWithinAt_Ici_zero`,
  `eq_const_of_hasDerivWithinAt_Ici_zero_complex`) and right-derivative squeeze
  (`hasDerivWithinAt_Ici_of_squeeze`);
- independent-increment closure for products and finite families of independent processes
  (`hasIndepIncrements_prod_of_indepFun`, `hasIndepIncrements_pi_of_iIndepFun`);
- non-homogeneous Poisson processes (`IsNonhomogeneousPoissonProcess`), constructed explicitly via
  time-changing `ProbabilityTheory.unitPoissonProcess` along $\Lambda(0, t)$
  (`unitPoissonTimeChange`, `isNonhomogeneousPoissonProcess_unitPoissonTimeChange`,
  `isNonhomogeneousPoissonProcess_comp_eval`, `exists_isNonhomogeneousPoissonProcess`).

## Main declarations

- `cumulativeRate`, `cumulativeRate_nonneg_of_nonnegOn`, `cumulativeRate_monoOn`,
  `cumulativeRate_add`, `cumulativeRate_sub`, `integrableOn_Ioc_of_continuousOn_Ici`,
  `continuousOn_cumulativeRate`, `hasDerivWithinAt_cumulativeRate`,
  `hasDerivWithinAt_cumulativeRate_add`, `hasDerivAt_cumulativeRate`
- `eq_const_of_hasDerivWithinAt_Ici_zero`, `eq_const_of_hasDerivWithinAt_Ici_zero_complex`,
  `hasDerivWithinAt_Ici_of_squeeze`
- `hasIndepIncrements_prod_of_indepFun`, `hasIndepIncrements_pi_of_iIndepFun`
- `IsNonhomogeneousPoissonProcess`, `unitPoissonLaw`, `unitPoissonTimeChange`,
  `isProbabilityMeasure_unitPoissonLaw`, `isNonhomogeneousPoissonProcess_unitPoissonTimeChange`,
  `isNonhomogeneousPoissonProcess_comp_eval`, `exists_isNonhomogeneousPoissonProcess`

## Source correspondence

- Non-homogeneous Poisson building blocks for Sections 1–2 (`arXiv:2510.12531`), lines 155–452.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Cumulative rates and right-derivative tools -/

/-- Cumulative rate integral $\Lambda(s, t) = \int_s^t \lambda(r)\,dr$ on $(s, t]$, used for
non-homogeneous Poisson and Skellam processes. -/
def cumulativeRate (lam : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ r in Ioc s t, lam r

/-- Definitional unfolding of `cumulativeRate`. -/
lemma cumulativeRate_def (lam : ℝ → ℝ) (s t : ℝ) :
    cumulativeRate lam s t = ∫ r in Ioc s t, lam r := by rfl

/-- Nonnegativity of `cumulativeRate` when `lam ≥ 0` on `[0, ∞)` and `0 ≤ s`. -/
theorem cumulativeRate_nonneg_of_nonnegOn {lam : ℝ → ℝ} (hlam : ∀ r ≥ 0, 0 ≤ lam r)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 0 ≤ cumulativeRate lam s t :=
  setIntegral_nonneg measurableSet_Ioc fun r hr ↦ hlam r (hs.trans hr.1.le)

/-- `cumulativeRate lam t t = 0`. -/
@[simp]
theorem cumulativeRate_self (lam : ℝ → ℝ) (t : ℝ) :
    cumulativeRate lam t t = 0 := by
  simp [cumulativeRate_def]

/-- Monotonicity of `t ↦ cumulativeRate lam 0 t` when `lam ≥ 0` and locally integrable on `[0, ∞)`.
-/
theorem cumulativeRate_monoOn {lam : ℝ → ℝ} (hlam : ∀ r ≥ 0, 0 ≤ lam r)
    (hint : ∀ t ≥ 0, IntegrableOn lam (Ioc 0 t)) :
    MonotoneOn (fun t : ℝ ↦ cumulativeRate lam 0 t) (Ici 0) := by
  intro a _ b hb hab
  change cumulativeRate lam 0 a ≤ cumulativeRate lam 0 b
  rw [cumulativeRate_def, cumulativeRate_def]
  exact setIntegral_mono_set (hint b hb)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hlam r hr.1.le)
    (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right hab hx)

/-- Additivity of `cumulativeRate` on contiguous intervals when integrable. -/
theorem cumulativeRate_add {lam : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hint : IntegrableOn lam (Ioc a c)) :
    cumulativeRate lam a b + cumulativeRate lam b c = cumulativeRate lam a c := by
  rw [cumulativeRate_def, cumulativeRate_def, cumulativeRate_def]
  have hdisj : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
  rw [← setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right hbc))
      (hint.mono_set (Ioc_subset_Ioc_left hab)),
    Ioc_union_Ioc_eq_Ioc hab hbc]

/-- Subtraction formula `Λ(0, t) - Λ(0, s) = Λ(s, t)` for `0 ≤ s ≤ t`. -/
theorem cumulativeRate_sub {lam : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hint : IntegrableOn lam (Ioc 0 t)) :
    cumulativeRate lam 0 t - cumulativeRate lam 0 s = cumulativeRate lam s t := by
  linarith [cumulativeRate_add hs hst hint]

/-- Local integrability on `(0, t]` from continuity on `[0, ∞)`. -/
theorem integrableOn_Ioc_of_continuousOn_Ici {lam : ℝ → ℝ}
    (hcont : ContinuousOn lam (Ici 0)) (t : ℝ) :
    IntegrableOn lam (Ioc 0 t) :=
  ((hcont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- Continuity of `t ↦ cumulativeRate lam 0 t` on `[0, ∞)` when `lam` is locally integrable on
`[0, ∞)`. -/
theorem continuousOn_cumulativeRate {lam : ℝ → ℝ}
    (hint : ∀ t ≥ 0, IntegrableOn lam (Ioc 0 t)) :
    ContinuousOn (fun t : ℝ ↦ cumulativeRate lam 0 t) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  have hI : IntegrableOn lam (uIcc 0 (t + 1)) := by
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1), integrableOn_Icc_iff_integrableOn_Ioc]
    exact hint (t + 1) (by linarith)
  have hcont : ContinuousOn (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, lam r) (Icc 0 (t + 1)) := by
    simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] using
      intervalIntegral.continuousOn_primitive_interval hI
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one t))]
      with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hcw : ContinuousWithinAt (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, lam r) (Ici 0) t :=
    (hcont.continuousWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem
  refine hcw.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
    rw [cumulativeRate_def, intervalIntegral.integral_of_le hx]
  · rw [cumulativeRate_def, intervalIntegral.integral_of_le ht]

/-- Right-derivative of `t ↦ cumulativeRate lam 0 t` when `lam` is continuous on `[0, ∞)`. -/
theorem hasDerivWithinAt_cumulativeRate {lam : ℝ → ℝ}
    (hcont : ContinuousOn lam (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ : ℝ ↦ cumulativeRate lam 0 τ) (lam t) (Ici t) t := by
  have hI : IntervalIntegrable lam volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (integrableOn_Ioc_of_continuousOn_Ici hcont t)
  have hmeas : StronglyMeasurableAtFilter lam (𝓝[Ioi t] t) :=
    (hcont.mono (Ioi_subset_Ici ht)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t
  have hcw : ContinuousWithinAt lam (Ioi t) t :=
    (hcont.continuousWithinAt (mem_Ici.mpr ht)).mono (Ioi_subset_Ici ht)
  have hd : HasDerivWithinAt (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, lam r) (lam t) (Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t) hI hmeas hcw
  refine hd.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : t ≤ τ)
  rw [cumulativeRate_def, intervalIntegral.integral_of_le (ht.trans hτ)]

/-- Right-derivative of `δ ↦ cumulativeRate lam t (t + δ)` at `0` within `[0, ∞)`. -/
theorem hasDerivWithinAt_cumulativeRate_add {lam : ℝ → ℝ}
    (hcont : ContinuousOn lam (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun δ : ℝ ↦ cumulativeRate lam t (t + δ)) (lam t) (Ici 0) 0 := by
  have hshift : HasDerivWithinAt (fun δ : ℝ ↦ t + δ) 1 (Ici 0) 0 := by
    have h1 := (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_add t
    exact h1
  have hmaps : MapsTo (fun δ : ℝ ↦ t + δ) (Ici 0) (Ici t) := fun δ hδ ↦ by
    simp only [mem_Ici] at hδ ⊢; linarith
  have h0 : HasDerivWithinAt (fun τ : ℝ ↦ cumulativeRate lam 0 τ) (lam t) (Ici t) (t + 0) := by
    rw [add_zero]
    exact hasDerivWithinAt_cumulativeRate hcont ht
  have hcomp : HasDerivWithinAt (fun δ : ℝ ↦ cumulativeRate lam 0 (t + δ)) (lam t) (Ici 0) 0 :=
    (h0.comp (0 : ℝ) hshift hmaps).congr_deriv (mul_one _)
  have hsub := hcomp.sub_const (cumulativeRate lam 0 t)
  refine hsub.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 ≤ δ)
  exact (cumulativeRate_sub ht (by linarith)
    (integrableOn_Ioc_of_continuousOn_Ici hcont (t + δ))).symm

/-- Two-sided derivative of `t ↦ cumulativeRate lam 0 t` on `(0, ∞)` when `lam` is continuous
on `[0, ∞)`. -/
theorem hasDerivAt_cumulativeRate {lam : ℝ → ℝ}
    (hcont : ContinuousOn lam (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ cumulativeRate lam 0 τ) (lam t) t := by
  have hI : IntervalIntegrable lam volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (integrableOn_Ioc_of_continuousOn_Ici hcont t)
  have hmeas : StronglyMeasurableAtFilter lam (𝓝 t) :=
    (hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hca : ContinuousAt lam t :=
    (hcont.continuousWithinAt (mem_Ici.mpr ht.le)).continuousAt (Ici_mem_nhds ht)
  have hd := intervalIntegral.integral_hasDerivAt_right hI hmeas hca
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ (hτ : 0 < τ)
  rw [cumulativeRate_def, intervalIntegral.integral_of_le hτ.le]

private lemma le_add_mul_of_hasDerivWithinAt_Ici_zero {f : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hε : 0 < ε) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt f 0 (Ici t) t) :
    f b ≤ f a + ε * (b - a) := by
  let g : ℝ → ℝ := fun t ↦ f t - f a - ε * (t - a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hcont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_a : g a = 0 := by simp [g]
  have hg_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt g (-ε) (Ici t) t := fun t ht ↦ by
    have hsub : HasDerivWithinAt (fun x : ℝ ↦ f x - f a) 0 (Ici t) t := (hderiv t ht).sub_const _
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ ε * (x - a)) ε (Ici t) t :=
      (((hasDerivWithinAt_id t (Ici t)).sub_const a).const_mul ε).congr_deriv (mul_one _)
    exact (hsub.sub hlin).congr_deriv (zero_sub ε)
  suffices hle : g b ≤ 0 by linarith [show g b = f b - f a - ε * (b - a) from rfl]
  by_contra hgt
  push Not at hgt
  let S : Set ℝ := {t ∈ Icc a b | 0 < g t}
  have hS_ne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hgt⟩
  have hS_bdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
  let s := sInf S
  have hs_ge : a ≤ s := le_csInf hS_ne fun t ht ↦ ht.1.1
  have hs_le : s ≤ b := csInf_le hS_bdd ⟨⟨hab, le_rfl⟩, hgt⟩
  have hs_mem : s ∈ Icc a b := ⟨hs_ge, hs_le⟩
  have hgs_nonpos : g s ≤ 0 := by
    by_cases hsa : s = a
    · rw [hsa, hg_a]
    · have hsa_lt : a < s := lt_of_le_of_ne hs_ge (Ne.symm hsa)
      have hlt_le : ∀ t ∈ Ico a s, g t ≤ 0 := fun t ht ↦ by
        by_contra hpos
        push Not at hpos
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hs_le⟩, hpos⟩) ht.2
      have hcl : s ∈ closure (Ico a s) := by
        rw [closure_Ico hsa_lt.ne]
        exact ⟨hsa_lt.le, le_rfl⟩
      have hlim : Tendsto g (𝓝[Ico a s] s) (𝓝 (g s)) :=
        (hg_cont.continuousWithinAt hs_mem).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hs_le⟩
      have : (𝓝[Ico a s] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hlt_le)
  have hs_lt_b : s < b := lt_of_le_of_ne hs_le fun hsb ↦ by linarith [hsb ▸ hgs_nonpos]
  have hderiv_s := hg_deriv s ⟨hs_ge, hs_lt_b⟩
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv_s
  have hev : ∀ᶠ t in 𝓝[Ioi s] s, slope g s t < 0 := by
    have hmem : Iio (0 : ℝ) ∈ 𝓝 (-ε) := Iio_mem_nhds (neg_lt_zero.mpr hε)
    have hIoi : Ioi s = Ici s \ {s} := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [← hIoi] at hderiv_s
    exact hderiv_s.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hlt_s : ∀ t ∈ Ioo s (s + δ), g t ≤ 0 := fun t ht ↦ by
    have hsl : slope g s t < 0 := hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]) ht.1
    rw [slope_def_field] at hsl
    have hsub : g t - g s < 0 := (div_neg_iff.mp hsl).elim
      (fun h ↦ absurd (sub_pos.mpr ht.1) (not_lt.mpr h.2.le)) (fun h ↦ h.1)
    linarith
  have hsb_pos : 0 < min δ (b - s) := lt_min hδ_pos (sub_pos.mpr hs_lt_b)
  obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right s hsb_pos)
  have ht_ge : s ≤ t := csInf_le hS_bdd htS
  rcases eq_or_lt_of_le ht_ge with rfl | hst
  · linarith [htS.2]
  · have ht_mem : t ∈ Ioo s (s + δ) :=
      ⟨hst, lt_of_lt_of_le ht_lt (by linarith [min_le_left δ (b - s)])⟩
    linarith [hlt_s t ht_mem, htS.2]

/-- A real function continuous on `[a, b]` with right-derivative `0` on `[a, b)` is constant. -/
theorem eq_const_of_hasDerivWithinAt_Ici_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt f 0 (Ici t) t) : f b = f a := by
  have hle : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) →
      (∀ t ∈ Ico a b, HasDerivWithinAt g 0 (Ici t) t) → g b ≤ g a := by
    intro g hgc hgd
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hba : 0 < b - a := sub_pos.mpr hlt
      have h := le_add_mul_of_hasDerivWithinAt_Ici_zero hab (div_pos hε hba) hgc hgd
      rwa [div_mul_cancel₀ ε hba.ne'] at h
  have h1 : f b ≤ f a := hle hcont hderiv
  have h2 : -f b ≤ -f a := hle hcont.neg fun t ht ↦ (hderiv t ht).neg.congr_deriv neg_zero
  linarith

/-- A complex function continuous on `[a, b]` with right-derivative `0` on `[a, b)` is constant. -/
theorem eq_const_of_hasDerivWithinAt_Ici_zero_complex {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt f 0 (Ici t) t) : f b = f a := by
  apply Complex.ext
  · refine eq_const_of_hasDerivWithinAt_Ici_zero hab
      (Complex.continuous_re.comp_continuousOn hcont) fun t ht ↦ ?_
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)).congr_deriv
      (map_zero Complex.reCLM)
  · refine eq_const_of_hasDerivWithinAt_Ici_zero hab
      (Complex.continuous_im.comp_continuousOn hcont) fun t ht ↦ ?_
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)).congr_deriv
      (map_zero Complex.imCLM)

/-- Squeeze theorem for right-derivatives at `0` within `[0, ∞)`: if `g ≤ f ≤ h` on `[0, ∞)` with
matching values at `0` and matching right-derivatives `d`, then `f` has right-derivative `d`. -/
theorem hasDerivWithinAt_Ici_of_squeeze {g f h : ℝ → ℝ} {d : ℝ}
    (hg0 : g 0 = f 0) (hh0 : h 0 = f 0)
    (hgf : ∀ x ≥ 0, g x ≤ f x) (hfh : ∀ x ≥ 0, f x ≤ h x)
    (hg : HasDerivWithinAt g d (Ici 0) 0) (hh : HasDerivWithinAt h d (Ici 0) 0) :
    HasDerivWithinAt f d (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hg hh ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
    rw [slope_def_field, slope_def_field, hg0]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hgf x hx.1) _) (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
    rw [slope_def_field, slope_def_field, hh0]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hfh x hx.1) _) (by linarith)

/-! ### 2. Independent-increment closure for independent processes -/

/-- The joint vector process `(X, Y)` of two independent processes with independent increments
has independent increments. -/
theorem hasIndepIncrements_prod_of_indepFun {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] [AddGroup E] [AddGroup F]
    [MeasurableSub₂ E] [MeasurableSub₂ F] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → E} {Y : ℝ → Ω → F}
    (hmX : ∀ t ≥ 0, Measurable (X t)) (hmY : ∀ t ≥ 0, Measurable (Y t))
    (hX : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hY : HasIndepIncrements (fun t : ℝ≥0 ↦ Y t) P)
    (hind : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (X t ω, Y t ω)) P := by
  intro n t ht
  let ΔX : Ω → Fin n → E := fun ω i ↦ X (t i.succ : ℝ) ω - X (t i.castSucc : ℝ) ω
  let ΔY : Ω → Fin n → F := fun ω i ↦ Y (t i.succ : ℝ) ω - Y (t i.castSucc : ℝ) ω
  have hmΔX_i : ∀ i : Fin n, Measurable (fun ω ↦ ΔX ω i) := fun i ↦
    (hmX _ (t i.succ).2).sub (hmX _ (t i.castSucc).2)
  have hmΔY_i : ∀ i : Fin n, Measurable (fun ω ↦ ΔY ω i) := fun i ↦
    (hmY _ (t i.succ).2).sub (hmY _ (t i.castSucc).2)
  have hmΔX : Measurable ΔX := measurable_pi_iff.mpr hmΔX_i
  have hmΔY : Measurable ΔY := measurable_pi_iff.mpr hmΔY_i
  have hpair : IndepFun ΔX ΔY P := by
    have hm₁ : Measurable (fun (f : ℝ≥0 → E) (i : Fin n) ↦ f (t i.succ) - f (t i.castSucc)) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (t i.succ)).sub (measurable_pi_apply (t i.castSucc))
    have hm₂ : Measurable (fun (f : ℝ≥0 → F) (i : Fin n) ↦ f (t i.succ) - f (t i.castSucc)) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (t i.succ)).sub (measurable_pi_apply (t i.castSucc))
    exact hind.comp hm₁ hm₂
  have hpair_i : ∀ i : Fin n, IndepFun (fun ω ↦ ΔX ω i) (fun ω ↦ ΔY ω i) P := fun i ↦
    hpair.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have hmap_prod : P.map (fun ω ↦ (ΔX ω, ΔY ω)) = (P.map ΔX).prod (P.map ΔY) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmΔX.aemeasurable hmΔY.aemeasurable).mp hpair
  have hmapX : P.map ΔX = Measure.pi (fun i : Fin n ↦ P.map (fun ω ↦ ΔX ω i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmΔX_i i).aemeasurable).mp (hX n t ht)
  have hmapY : P.map ΔY = Measure.pi (fun i : Fin n ↦ P.map (fun ω ↦ ΔY ω i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmΔY_i i).aemeasurable).mp (hY n t ht)
  have : ∀ i : Fin n, IsProbabilityMeasure (P.map (fun ω ↦ ΔX ω i)) := fun i ↦
    ⟨by rw [Measure.map_apply (hmΔX_i i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : ∀ i : Fin n, IsProbabilityMeasure (P.map (fun ω ↦ ΔY ω i)) := fun i ↦
    ⟨by rw [Measure.map_apply (hmΔY_i i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let e := (MeasurableEquiv.arrowProdEquivProdArrow E F (Fin n)).symm
  have he : MeasurePreserving e
      ((Measure.pi fun i : Fin n ↦ P.map (fun ω ↦ ΔX ω i)).prod
        (Measure.pi fun i : Fin n ↦ P.map (fun ω ↦ ΔY ω i)))
      (Measure.pi fun i : Fin n ↦
        (P.map (fun ω ↦ ΔX ω i)).prod (P.map (fun ω ↦ ΔY ω i))) :=
    (measurePreserving_arrowProdEquivProdArrow E F (Fin n)
      (fun i ↦ P.map (fun ω ↦ ΔX ω i)) (fun i ↦ P.map (fun ω ↦ ΔY ω i))).symm
  have hmap_joint : P.map (fun ω (i : Fin n) ↦ (ΔX ω i, ΔY ω i)) =
      Measure.pi (fun i : Fin n ↦ P.map (fun ω ↦ (ΔX ω i, ΔY ω i))) := by
    have hlhs : P.map (fun ω (i : Fin n) ↦ (ΔX ω i, ΔY ω i)) =
        (P.map (fun ω ↦ (ΔX ω, ΔY ω))).map e := by
      rw [Measure.map_map e.measurable (hmΔX.prodMk hmΔY)]
      rfl
    rw [hlhs, hmap_prod, hmapX, hmapY, he.map_eq]
    congr 1
    funext i
    exact ((indepFun_iff_map_prod_eq_prod_map_map (hmΔX_i i).aemeasurable
      (hmΔY_i i).aemeasurable).mp (hpair_i i)).symm
  exact (iIndepFun_iff_map_fun_eq_pi_map fun i ↦
    ((hmΔX_i i).prodMk (hmΔY_i i)).aemeasurable).mpr hmap_joint

private lemma hasIndepIncrements_fin_of_iIndepFun {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [AddGroup E] [MeasurableSub₂ E] {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ {m : ℕ} {X : Fin m → ℝ → Ω → E},
      (∀ k t, 0 ≤ t → Measurable (X k t)) →
      (∀ k, HasIndepIncrements (fun t : ℝ≥0 ↦ X k t) P) →
      iIndepFun (fun k ω (t : ℝ≥0) ↦ X k t ω) P →
      HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω (k : Fin m) ↦ X k t ω) P
  | 0, X, _, _, _ => by
    intro n t _
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hne : ∀ i ∈ S, (0 : Fin 0 → E) ∈ sets i
    · have huniv : ∀ i ∈ S,
          (fun ω ↦ (fun k : Fin 0 ↦ X k (t i.succ : ℝ) ω) -
            (fun k : Fin 0 ↦ X k (t i.castSucc : ℝ) ω)) ⁻¹' sets i = Set.univ := fun i hi ↦ by
        ext ω
        simp only [mem_preimage, mem_univ, iff_true]
        convert hne i hi
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [huniv i hi, measure_univ]]
      have hinter : (⋂ i ∈ S,
          (fun ω ↦ (fun k : Fin 0 ↦ X k (t i.succ : ℝ) ω) -
            (fun k : Fin 0 ↦ X k (t i.castSucc : ℝ) ω)) ⁻¹' sets i) = Set.univ := by
        ext ω; simp only [mem_iInter, mem_univ, iff_true]; intro i hi
        rw [huniv i hi]; trivial
      rw [hinter, measure_univ, Finset.prod_const_one]
    · push Not at hne
      obtain ⟨i₀, hi₀, hnot⟩ := hne
      have hempty : (fun ω ↦ (fun k : Fin 0 ↦ X k (t i₀.succ : ℝ) ω) -
          (fun k : Fin 0 ↦ X k (t i₀.castSucc : ℝ) ω)) ⁻¹' sets i₀ = ∅ := by
        ext ω
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hmem
        apply hnot
        convert hmem
      have hzero_lhs : P (⋂ i ∈ S,
          (fun ω ↦ (fun k : Fin 0 ↦ X k (t i.succ : ℝ) ω) -
            (fun k : Fin 0 ↦ X k (t i.castSucc : ℝ) ω)) ⁻¹' sets i) = 0 :=
        measure_mono_null (Set.biInter_subset_of_mem hi₀) (by rw [hempty, measure_empty])
      rw [hzero_lhs, Finset.prod_eq_zero hi₀ (by rw [hempty, measure_empty])]
  | m + 1, X, hmX, hX, hind => by
    have htail_ind : iIndepFun (fun (k : Fin m) ω (t : ℝ≥0) ↦ X k.succ t ω) P :=
      hind.precomp (Fin.succ_injective m)
    have htail : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω (k : Fin m) ↦ X k.succ t ω) P :=
      hasIndepIncrements_fin_of_iIndepFun
        (fun k t ht ↦ hmX k.succ t ht) (fun k ↦ hX k.succ) htail_ind
    have hhead_tail : IndepFun (fun ω (t : ℝ≥0) ↦ X 0 t ω)
        (fun ω (t : ℝ≥0) (k : Fin m) ↦ X k.succ t ω) P := by
      have hm_proc : ∀ k : Fin (m + 1), Measurable (fun ω (t : ℝ≥0) ↦ X k t ω) := fun k ↦
        measurable_pi_iff.mpr fun t ↦ hmX k t t.2
      let S₀ : Finset (Fin (m + 1)) := {0}
      let S₁ : Finset (Fin (m + 1)) := Finset.univ.image Fin.succ
      have hdisj : Disjoint S₀ S₁ := by simp [S₀, S₁, Finset.disjoint_singleton_left]
      have hind_sub := hind.indepFun_finset S₀ S₁ hdisj fun k ↦ hm_proc k
      let zeroMem : S₀ := ⟨0, Finset.mem_singleton_self 0⟩
      let succMem : Fin m → S₁ := fun k ↦ ⟨k.succ, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      have hm₁ : Measurable (fun (f : S₀ → ℝ≥0 → E) (t : ℝ≥0) ↦ f zeroMem t) :=
        measurable_pi_iff.mpr fun t ↦
          (measurable_pi_apply t).comp (measurable_pi_apply zeroMem)
      have hm₂ : Measurable (fun (f : S₁ → ℝ≥0 → E) (t : ℝ≥0) (k : Fin m) ↦ f (succMem k) t) :=
        measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun k ↦
          (measurable_pi_apply t).comp (measurable_pi_apply (succMem k))
      exact hind_sub.comp hm₁ hm₂
    have hprod := hasIndepIncrements_prod_of_indepFun
      (fun t ht ↦ hmX 0 t ht)
      (fun t ht ↦ measurable_pi_iff.mpr fun k : Fin m ↦ hmX k.succ t ht)
      (hX 0) htail hhead_tail
    let φ : (E × (Fin m → E)) →+ (Fin (m + 1) → E) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        map_zero' := by ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
        map_add' := fun p q ↦ by ext k; refine Fin.cases rfl (fun _ ↦ rfl) k }
    have hmφ : Measurable φ :=
      measurable_pi_iff.mpr fun k ↦ Fin.cases measurable_fst
        (fun j ↦ (measurable_pi_apply j).comp measurable_snd) k
    have hmapped := hprod.map' hmφ
    convert hmapped using 2
    ext ω k
    refine Fin.cases rfl (fun _ ↦ rfl) k

/-- Any finite family of mutually independent processes with independent increments forms a
vector process with independent increments. -/
theorem hasIndepIncrements_pi_of_iIndepFun {Ω κ E : Type*} [MeasurableSpace Ω] [Finite κ]
    [MeasurableSpace E] [AddGroup E] [MeasurableSub₂ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → ℝ → Ω → E}
    (hmX : ∀ k t, 0 ≤ t → Measurable (X k t))
    (hX : ∀ k, HasIndepIncrements (fun t : ℝ≥0 ↦ X k t) P)
    (hind : iIndepFun (fun k ω (t : ℝ≥0) ↦ X k t ω) P) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω (k : κ) ↦ X k t ω) P := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hfin := hasIndepIncrements_fin_of_iIndepFun (X := fun j ↦ X (e.symm j))
    (fun j t ht ↦ hmX (e.symm j) t ht) (fun j ↦ hX (e.symm j))
    (hind.precomp e.symm.injective)
  let φ : (Fin (Fintype.card κ) → E) →+ (κ → E) :=
    { toFun := fun f k ↦ f (e k)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hmφ : Measurable φ := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k)
  simpa [φ, e.symm_apply_apply] using hfin.map' hmφ

/-! ### 3. Non-homogeneous Poisson processes -/

/-- A **non-homogeneous Poisson process** with rate function $\lambda : \mathbb{R} \to \mathbb{R}$
is an a.s. non-decreasing $\mathbb{N}$-valued stochastic process $(N(t))_{t \ge 0}$ with
$N(0) = 0$ a.s., independent increments, and $\mathrm{Poisson}(\int_s^t \lambda(r)\,dr)$
increment laws for $0 \le s \le t$. -/
def IsNonhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ → Ω → ℕ) (lam : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) ∧
    (∀ᵐ ω ∂P, N 0 ω = 0) ∧
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω) ∧
    HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P ∧
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω)
        (poissonMeasure (cumulativeRate lam s t).toNNReal) P

/-- Characterization lemma for `IsNonhomogeneousPoissonProcess`. -/
theorem isNonhomogeneousPoissonProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ → Ω → ℕ) (lam : ℝ → ℝ) :
    IsNonhomogeneousPoissonProcess P N lam ↔
      IsProbabilityMeasure P ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) ∧
        (∀ᵐ ω ∂P, N 0 ω = 0) ∧
        (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω) ∧
        HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P ∧
        ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
          HasLaw (fun ω ↦ N t ω - N s ω)
            (poissonMeasure (cumulativeRate lam s t).toNNReal) P := by rfl

theorem IsNonhomogeneousPoissonProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam : ℝ → ℝ}
    (h : IsNonhomogeneousPoissonProcess P N lam) : IsProbabilityMeasure P := h.1

theorem IsNonhomogeneousPoissonProcess.measurable_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam : ℝ → ℝ}
    (h : IsNonhomogeneousPoissonProcess P N lam) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (N t) := h.2.1 ht

theorem IsNonhomogeneousPoissonProcess.ae_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam : ℝ → ℝ}
    (h : IsNonhomogeneousPoissonProcess P N lam) : ∀ᵐ ω ∂P, N 0 ω = 0 := h.2.2.1

theorem IsNonhomogeneousPoissonProcess.ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam : ℝ → ℝ}
    (h : IsNonhomogeneousPoissonProcess P N lam) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, N s ω ≤ N t ω := h.2.2.2.1 hs hst

theorem IsNonhomogeneousPoissonProcess.hasIndepIncrements {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam : ℝ → ℝ}
    (h : IsNonhomogeneousPoissonProcess P N lam) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P := h.2.2.2.2.1

theorem IsNonhomogeneousPoissonProcess.hasLaw_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam : ℝ → ℝ}
    (h : IsNonhomogeneousPoissonProcess P N lam) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ N t ω - N s ω)
      (poissonMeasure (cumulativeRate lam s t).toNNReal) P := h.2.2.2.2.2 hs hst

/-- Marginal law `HasLaw (N t) (poissonMeasure (cumulativeRate lam 0 t).toNNReal) P` for `t ≥ 0`. -/
theorem IsNonhomogeneousPoissonProcess.hasLaw_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam : ℝ → ℝ}
    (h : IsNonhomogeneousPoissonProcess P N lam) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (N t) (poissonMeasure (cumulativeRate lam 0 t).toNNReal) P := by
  refine (h.hasLaw_sub le_rfl ht).congr ?_
  filter_upwards [h.ae_zero] with ω hω
  simp [hω]

/-- Integer-valued increment law `HasLaw (fun ω ↦ (N t ω : ℤ) - (N s ω : ℤ))` for `0 ≤ s ≤ t`. -/
theorem IsNonhomogeneousPoissonProcess.hasLaw_int_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam : ℝ → ℝ}
    (h : IsNonhomogeneousPoissonProcess P N lam) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ (N t ω : ℤ) - (N s ω : ℤ))
      ((poissonMeasure (cumulativeRate lam s t).toNNReal).map (Nat.cast : ℕ → ℤ)) P := by
  have h1 := (hasLaw_map (P := poissonMeasure (cumulativeRate lam s t).toNNReal)
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).aemeasurable).comp
    (h.hasLaw_sub hs hst)
  refine h1.congr ?_
  filter_upwards [h.ae_le hs hst] with ω hω
  simp [Int.ofNat_sub hω]

/-- Canonical Poisson random measure on `ℝ × ℝ` driving `ProbabilityTheory.unitPoissonProcess`. -/
def unitPoissonLaw : Measure (Measure (ℝ × ℝ)) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw

lemma unitPoissonLaw_def :
    unitPoissonLaw = ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw := by
  rfl

/-- Canonical time-changed Poisson process
$N_\lambda(t) = \lfloor N_{\mathrm{unit}}(\Lambda(0, t)) \rfloor$. -/
def unitPoissonTimeChange (lam : ℝ → ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℕ :=
  Nat.floor (unitPoissonProcess (cumulativeRate lam 0 t) ω)

lemma unitPoissonTimeChange_def (lam : ℝ → ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    unitPoissonTimeChange lam t ω = Nat.floor (unitPoissonProcess (cumulativeRate lam 0 t) ω) := by
  rfl

private lemma unitPoissonSub : IsSubordinator unitPoissonLaw unitPoissonProcess :=
  isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one

/-- `unitPoissonLaw` is a probability measure. -/
theorem isProbabilityMeasure_unitPoissonLaw : IsProbabilityMeasure unitPoissonLaw :=
  unitPoissonSub.isLevyProcess.isProbabilityMeasure

private lemma ae_unitPoissonProcess_mem_natCast {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂unitPoissonLaw, ∃ k : ℕ, unitPoissonProcess x ω = k := by
  have hl := hasLaw_unitPoissonProcess hx
  have hrange_meas : MeasurableSet (Set.range (Nat.cast : ℕ → ℝ)) :=
    (Set.countable_range (Nat.cast : ℕ → ℝ)).measurableSet
  have hm : ((poissonMeasure x.toNNReal).map (Nat.cast : ℕ → ℝ))
      (Set.range (Nat.cast : ℕ → ℝ))ᶜ = 0 := by
    rw [Measure.map_apply Measurable.of_discrete hrange_meas.compl]
    have hempty : ((Nat.cast : ℕ → ℝ) ⁻¹' (Set.range (Nat.cast : ℕ → ℝ))ᶜ) = ∅ := by
      ext k; simp
    rw [hempty, measure_empty]
  have hmem : ∀ᵐ y ∂((poissonMeasure x.toNNReal).map (Nat.cast : ℕ → ℝ)),
      y ∈ Set.range (Nat.cast : ℕ → ℝ) := mem_ae_iff.mpr hm
  have hpre := (ae_map_iff hl.aemeasurable hrange_meas).mp (hl.map_eq ▸ hmem)
  filter_upwards [hpre] with ω ⟨k, hk⟩
  exact ⟨k, hk.symm⟩

private lemma hasLaw_natFloor_unitPoissonProcess_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    HasLaw (fun ω ↦ ⌊unitPoissonProcess y ω⌋₊ - ⌊unitPoissonProcess x ω⌋₊)
      (poissonMeasure (y - x).toNNReal) unitPoissonLaw := by
  have hsub_law : HasLaw (fun ω ↦ unitPoissonProcess y ω - unitPoissonProcess x ω)
      ((poissonMeasure (y - x).toNNReal).map (Nat.cast : ℕ → ℝ)) unitPoissonLaw := by
    have hid := unitPoissonSub.isLevyProcess.identDistrib_sub hx hxy
    have hlaw_diff := hasLaw_unitPoissonProcess (sub_nonneg.mpr hxy)
    exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hlaw_diff.map_eq⟩
  have hfloor : HasLaw (fun ω ↦ ⌊unitPoissonProcess y ω - unitPoissonProcess x ω⌋₊)
      (((poissonMeasure (y - x).toNNReal).map (Nat.cast : ℕ → ℝ)).map Nat.floor)
      unitPoissonLaw :=
    (hasLaw_map (P := (poissonMeasure (y - x).toNNReal).map (Nat.cast : ℕ → ℝ))
      Nat.measurable_floor.aemeasurable).comp hsub_law
  have hmap_id : ((poissonMeasure (y - x).toNNReal).map (Nat.cast : ℕ → ℝ)).map Nat.floor =
      poissonMeasure (y - x).toNNReal := by
    rw [Measure.map_map Nat.measurable_floor Measurable.of_discrete]
    have hcomp : (Nat.floor ∘ (Nat.cast : ℕ → ℝ)) = id := by ext n; simp
    rw [hcomp, Measure.map_id]
  rw [hmap_id] at hfloor
  refine hfloor.congr ?_
  filter_upwards [ae_unitPoissonProcess_mem_natCast hx,
    ae_unitPoissonProcess_mem_natCast (hx.trans hxy)] with ω ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
  have hle : k₁ ≤ k₂ := by
    have hmono : unitPoissonProcess x ω ≤ unitPoissonProcess y ω :=
      unitPoissonSub.monotoneOn ω hx (hx.trans hxy) hxy
    rw [hk₁, hk₂] at hmono
    exact_mod_cast hmono
  rw [hk₁, hk₂, Nat.floor_natCast, Nat.floor_natCast, ← Nat.cast_sub hle, Nat.floor_natCast]

/-- Time-changing `unitPoissonProcess` along $\Lambda(0, t)$ produces a genuine non-homogeneous
Poisson process whenever $\lambda \ge 0$ is locally integrable on $[0, \infty)$. -/
theorem isNonhomogeneousPoissonProcess_unitPoissonTimeChange {lam : ℝ → ℝ}
    (hlam : ∀ r ≥ 0, 0 ≤ lam r) (hint : ∀ t ≥ 0, IntegrableOn lam (Ioc 0 t)) :
    IsNonhomogeneousPoissonProcess unitPoissonLaw (unitPoissonTimeChange lam) lam := by
  have := isProbabilityMeasure_unitPoissonLaw
  have hnn : ∀ t ≥ 0, 0 ≤ cumulativeRate lam 0 t := fun t _ ↦
    cumulativeRate_nonneg_of_nonnegOn hlam le_rfl t
  have hmono : MonotoneOn (fun t ↦ cumulativeRate lam 0 t) (Ici 0) :=
    cumulativeRate_monoOn hlam hint
  refine ⟨isProbabilityMeasure_unitPoissonLaw, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact Nat.measurable_floor.comp (unitPoissonSub.isLevyProcess.measurable_eval (hnn t ht))
  · exact Eventually.of_forall fun ω ↦ by
      simp [unitPoissonTimeChange_def, unitPoissonSub.isLevyProcess.zero_apply ω]
  · intro s t hs hst
    exact Eventually.of_forall fun ω ↦
      Nat.floor_mono (unitPoissonSub.monotoneOn ω (hnn s hs) (hnn t (hs.trans hst))
        (hmono hs (hs.trans hst) hst))
  · intro n t ht
    let s : Fin (n + 1) → ℝ≥0 := fun i ↦ ⟨cumulativeRate lam 0 (t i : ℝ), hnn (t i : ℝ) (t i).2⟩
    have hs : Monotone s := fun i j hij ↦ hmono (t i).2 (t j).2 (ht hij)
    have hind := unitPoissonSub.isLevyProcess.hasIndepIncrements n s hs
    have hind_int := hind.comp (fun _ ↦ Int.floor) (fun _ ↦ Int.measurable_floor)
    refine hind_int.congr fun i ↦ ?_
    filter_upwards [ae_unitPoissonProcess_mem_natCast (s i.castSucc).2,
      ae_unitPoissonProcess_mem_natCast (s i.succ).2] with ω ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have h1 : unitPoissonProcess (s i.castSucc : ℝ) ω = k₁ := hk₁
    have h2 : unitPoissonProcess (s i.succ : ℝ) ω = k₂ := hk₂
    change Int.floor (unitPoissonProcess (s i.succ : ℝ) ω -
        unitPoissonProcess (s i.castSucc : ℝ) ω) =
      (unitPoissonTimeChange lam (t i.succ : ℝ) ω : ℤ) -
        (unitPoissonTimeChange lam (t i.castSucc : ℝ) ω : ℤ)
    rw [unitPoissonTimeChange_def, unitPoissonTimeChange_def]
    change Int.floor (unitPoissonProcess (s i.succ : ℝ) ω -
        unitPoissonProcess (s i.castSucc : ℝ) ω) =
      (⌊unitPoissonProcess (s i.succ : ℝ) ω⌋₊ : ℤ) -
        (⌊unitPoissonProcess (s i.castSucc : ℝ) ω⌋₊ : ℤ)
    rw [h1, h2, Nat.floor_natCast, Nat.floor_natCast]
    have hcast : ((k₂ : ℝ) - (k₁ : ℝ)) = (((k₂ : ℤ) - (k₁ : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, Int.floor_intCast]
  · intro s t hs hst
    have hlaw := hasLaw_natFloor_unitPoissonProcess_sub (hnn s hs) (hmono hs (hs.trans hst) hst)
    rwa [cumulativeRate_sub hs hst (hint t (hs.trans hst))] at hlaw

/-- Pulling back a non-homogeneous Poisson process along a measure-preserving coordinate projection
yields a non-homogeneous Poisson process on the product space. -/
theorem isNonhomogeneousPoissonProcess_comp_eval {κ : Type*} [Fintype κ]
    {lam : κ → ℝ → ℝ} (hlam : ∀ j, ∀ r ≥ 0, 0 ≤ lam j r)
    (hint : ∀ j, ∀ t ≥ 0, IntegrableOn (lam j) (Ioc 0 t)) (j : κ) :
    IsNonhomogeneousPoissonProcess (Measure.pi fun _ : κ ↦ unitPoissonLaw)
      (fun t ω ↦ unitPoissonTimeChange (lam j) t (ω j)) (lam j) := by
  have := isProbabilityMeasure_unitPoissonLaw
  have hbase := isNonhomogeneousPoissonProcess_unitPoissonTimeChange (hlam j) (hint j)
  have hmp : MeasurePreserving (fun ω : κ → Measure (ℝ × ℝ) ↦ ω j)
      (Measure.pi fun _ : κ ↦ unitPoissonLaw) unitPoissonLaw :=
    measurePreserving_eval (fun _ : κ ↦ unitPoissonLaw) j
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (hbase.measurable_eval ht).comp (measurable_pi_apply j)
  · exact hmp.quasiMeasurePreserving.ae hbase.ae_zero
  · intro s t hs hst
    exact hmp.quasiMeasurePreserving.ae (hbase.ae_le hs hst)
  · intro n t ht
    have hcomp := hbase.hasIndepIncrements n t ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hcomp ⊢
    intro S sets hsets
    let g : Fin n → Measure (ℝ × ℝ) → ℤ := fun i ω ↦
      (unitPoissonTimeChange (lam j) (t i.succ : ℝ) ω : ℤ) -
        (unitPoissonTimeChange (lam j) (t i.castSucc : ℝ) ω : ℤ)
    have hmg : ∀ i, Measurable (g i) := fun i ↦
      (Measurable.of_discrete.comp (hbase.measurable_eval (t i.succ).2)).sub
        (Measurable.of_discrete.comp (hbase.measurable_eval (t i.castSucc).2))
    have hpre_all : (⋂ i ∈ S, (fun ω : κ → Measure (ℝ × ℝ) ↦ g i (ω j)) ⁻¹' sets i) =
        (fun ω : κ → Measure (ℝ × ℝ) ↦ ω j) ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) := by
      ext ω; simp
    have hpre_one : ∀ i, (fun ω : κ → Measure (ℝ × ℝ) ↦ g i (ω j)) ⁻¹' sets i =
        (fun ω : κ → Measure (ℝ × ℝ) ↦ ω j) ⁻¹' (g i ⁻¹' sets i) := fun _ ↦ rfl
    change (Measure.pi fun _ : κ ↦ unitPoissonLaw)
        (⋂ i ∈ S, (fun ω : κ → Measure (ℝ × ℝ) ↦ g i (ω j)) ⁻¹' sets i) =
      ∏ i ∈ S, (Measure.pi fun _ : κ ↦ unitPoissonLaw)
        ((fun ω : κ → Measure (ℝ × ℝ) ↦ g i (ω j)) ⁻¹' sets i)
    rw [hpre_all, hmp.measure_preimage
      (Finset.measurableSet_biInter S fun i hi ↦ (hmg i) (hsets i hi)).nullMeasurableSet]
    have hcomp' : unitPoissonLaw (⋂ i ∈ S, g i ⁻¹' sets i) =
        ∏ i ∈ S, unitPoissonLaw (g i ⁻¹' sets i) := hcomp S hsets
    rw [hcomp']
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hpre_one i, hmp.measure_preimage ((hmg i) (hsets i hi)).nullMeasurableSet]
  · intro s t hs hst
    have hlaw := hbase.hasLaw_sub hs hst
    let f : Measure (ℝ × ℝ) → ℕ := fun ω ↦
      unitPoissonTimeChange (lam j) t ω - unitPoissonTimeChange (lam j) s ω
    have hmf : Measurable f :=
      (hbase.measurable_eval (hs.trans hst)).sub (hbase.measurable_eval hs)
    refine ⟨(hmf.comp (measurable_pi_apply j)).aemeasurable, ?_⟩
    change Measure.map (f ∘ fun ω : κ → Measure (ℝ × ℝ) ↦ ω j)
      (Measure.pi fun _ : κ ↦ unitPoissonLaw) = _
    rw [← Measure.map_map hmf (measurable_pi_apply j), hmp.map_eq, hlaw.map_eq]

/-- Every nonnegative locally integrable rate function admits a non-homogeneous Poisson process. -/
theorem exists_isNonhomogeneousPoissonProcess {lam : ℝ → ℝ}
    (hlam : ∀ r ≥ 0, 0 ≤ lam r) (hint : ∀ t ≥ 0, IntegrableOn lam (Ioc 0 t)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ → Ω → ℕ),
      IsNonhomogeneousPoissonProcess P N lam :=
  ⟨Measure (ℝ × ℝ), inferInstance, unitPoissonLaw, unitPoissonTimeChange lam,
    isNonhomogeneousPoissonProcess_unitPoissonTimeChange hlam hint⟩

end Papers.arxiv_2510_12531
