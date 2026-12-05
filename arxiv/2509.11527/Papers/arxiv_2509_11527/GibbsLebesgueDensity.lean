module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Johannes Jaerisch,
   "Equality of Hölder exponents for distribution functions of Gibbs measures",
   arXiv:2509.11527 (v1), https://arxiv.org/abs/2509.11527. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ConformalIFS.GibbsPushforward
public import PaperLib.Dynamics.ConformalIFS.IntervalDichotomy
public import PaperLib.Dynamics.ConformalIFS.OneDimCIFS
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Bounded Lebesgue Density of Gibbs Pushforwards on Full-Interval Attractors

Formalizes the bounded Radon–Nikodym density predicate on compact intervals `[a, b]`,
cylinder-to-Borel measure comparability on full-interval attractors `h.limitSet = Icc a b`,
and bounded Lebesgue density of zero-pressure Gibbs pushforwards for the geometric potential
(`arXiv:2509.11527v1`, Proposition 3.3 preparation):

1. **Bounded Lebesgue density on `[a, b]`**: `HasBoundedLebesgueDensityOnIcc ν a b`, requiring
   `ν ≪ volume.restrict (Icc a b)` with Radon–Nikodym derivative bounded almost everywhere between
   two positive constants `0 < c₁ ≤ c₂`, together with its equivalence to uniform two-sided
   Borel measure bounds against `volume.real (s ∩ Icc a b)`.
2. **Cylinder-to-Borel measure comparability**: on a full-interval attractor `h.limitSet = Icc a b`,
   any two finite atomless Borel measures supported on `Icc a b` whose values are comparable across
   all cylinder intervals `wordMap Φ w '' Icc a b` are comparable on all Borel sets via first-hit
   open cylinder decompositions and outer regularity.
3. **Full-interval Gibbs pushforwards**: whenever `h.limitSet = Icc a b`, every zero-pressure
   Gibbs measure for `oneDimGeometricPotential h` pushes forward to a measure with bounded
   Lebesgue density on `[a, b]`.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.11527».HasBoundedLebesgueDensityOnIcc`: bounded Radon–Nikodym density
  predicate on `Icc a b`.
- `Papers.«arxiv-2509.11527».hasBoundedLebesgueDensityOnIcc_iff_measureReal_bounds`: equivalence
  with two-sided Borel measure comparability.
- `Papers.«arxiv-2509.11527».measure_le_mul_of_cylinder_le`: Borel measure comparability from
  cylinder comparability on full-interval attractors.
- `Papers.«arxiv-2509.11527».
  isOneSidedGibbsMeasure_oneDimGeometricPotential_hasBoundedLebesgueDensityOnIcc`,
  `Papers.«arxiv-2509.11527».exists_oneSidedGibbsMeasure_map_codingMap_hasBoundedLebesgueDensity`:
  zero-pressure Gibbs measure pushforward density bounds on full-interval attractors.

## Source correspondence

Corresponds to `Equality-of-Holder-exponents-revised.tex`:
- Preparation for Proposition 3.3 (bounded Radon–Nikodym density of Gibbs pushforwards when `Λ`
  is an interval).

## Formalization Notes

None.
-/

public section

open Dynamics Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_11527

/-! ### Private Helpers -/

private lemma norm_fderiv_real_eq_abs_deriv (f : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ f x‖ = |deriv f x| := by
  have hL : ∀ L : ℝ →L[ℝ] ℝ, ‖L‖ = |L 1| := fun L ↦
    le_antisymm (ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) fun v ↦ by
      rw [show L v = v * L 1 by
        simpa [smul_eq_mul] using (L.map_smul v (1 : ℝ)).trans (by simp),
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm])
      (by simpa [Real.norm_eq_abs] using L.le_opNorm (1 : ℝ))
  exact (hL (fderiv ℝ f x)).trans rfl

private lemma seqRestrict_eq_list_ofFn {ι : Type*} (f : ℕ → ι) (n : ℕ) :
    seqRestrict f n = List.ofFn (fun j : Fin n ↦ f j.1) := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih => rw [seqRestrict_succ, List.ofFn_succ]; congr 1; exact ih (fun m ↦ f (m + 1))

private lemma seqAppendWord_apply_of_lt {ι : Type*} (w : Word ι) (ω : ℕ → ι)
    {k : ℕ} (hk : k < w.length) : seqAppendWord w ω k = w[k]'hk := by
  induction w generalizing k with
  | nil => simp at hk
  | cons _ _ ih =>
    cases k with
    | zero => rfl
    | succ _ =>
      rw [seqAppendWord_cons, seqPrepend_succ]; exact ih (Nat.lt_of_succ_lt_succ hk)

private lemma seqAppendWord_apply_of_ge {ι : Type*} (w : Word ι) (ω : ℕ → ι)
    {k : ℕ} (hk : w.length ≤ k) : seqAppendWord w ω k = ω (k - w.length) := by
  induction w generalizing k with
  | nil => simp
  | cons _ _ ih =>
    cases k with
    | zero => simp at hk
    | succ _ =>
      rw [seqAppendWord_cons, seqPrepend_succ, List.length_cons, Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ hk)

private lemma seqAppendWord_shift_eq_self {ι : Type*} (w : Word ι)
    {ω : OneSidedMarkovSpace (FullRel ι)}
    (hω_cyl : ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w)) :
    seqAppendWord w ((oneSidedMarkovShift (FullRel ι))^[w.length] ω).1 = ω.1 := by
  ext k; by_cases hk : k < w.length
  · rw [seqAppendWord_apply_of_lt _ _ hk]
    simpa [wordToFin_apply] using (hω_cyl ⟨k, hk⟩).symm
  · rw [seqAppendWord_apply_of_ge _ _ (Nat.not_lt.mp hk), oneSidedMarkovShift_iterate_val_apply]
    exact congrArg ω.1 (by omega)

private lemma isFiniteMeasure_volume_restrict_Icc (a b : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma nullSingleton_volume_restrict_Icc (a b : ℝ) :
    NullSingletonClass ((volume : Measure ℝ).restrict (Icc a b)) :=
  ⟨fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x)⟩

private lemma measure_compl_eq_zero_iff_eq_univ {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ sᶜ = 0 ↔ μ s = μ univ := by
  have h := measure_add_measure_compl (μ := μ) hs
  exact ⟨fun hc ↦ by rwa [hc, add_zero] at h,
    fun heq ↦ (ENNReal.add_right_inj (measure_ne_top μ univ)).mp
      ((heq ▸ h).trans (add_zero _).symm)⟩

private lemma measure_Ioo_eq_one_of_compl_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a b : ℝ} (hno : NullSingletonClass ν) (hsupp : ν (Icc a b)ᶜ = 0) :
    ν (Ioo a b) = 1 := by
  have hIcc : ν (Icc a b) = 1 := by
    rw [← measure_univ (μ := ν)]
    exact (measure_compl_eq_zero_iff_eq_univ measurableSet_Icc).mp hsupp
  have hsub : Icc a b ⊆ Ioo a b ∪ ({a} ∪ {b}) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | h1
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hy.2 with rfl | h2
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h1, h2⟩
  have hnull : ν ({a} ∪ {b}) = 0 :=
    measure_union_null (hno.measure_singleton a) (hno.measure_singleton b)
  refine le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
  calc (1 : ℝ≥0∞) = ν (Icc a b) := hIcc.symm
    _ ≤ ν (Ioo a b ∪ ({a} ∪ {b})) := measure_mono hsub
    _ ≤ ν (Ioo a b) + ν ({a} ∪ {b}) := measure_union_le _ _
    _ = ν (Ioo a b) := by rw [hnull, add_zero]

private lemma setIntegral_gt_of_ae_lt_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α}
    (hs_pos : 0 < μ s) {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hlt : ∀ᵐ x ∂(μ.restrict s), f x < g x) :
    ∫ x in s, f x ∂μ < ∫ x in s, g x ∂μ := by
  have hle : ∀ᵐ x ∂(μ.restrict s), f x ≤ g x := hlt.mono fun _ hx ↦ hx.le
  refine lt_of_le_of_ne (setIntegral_mono_ae_restrict hf hg hle) fun heq ↦ ?_
  have hae_false : ∀ᵐ x ∂(μ.restrict s), False :=
    (hlt.and ((integral_eq_iff_of_ae_le hf hg hle).mp heq)).mono fun _ ⟨h1, h2⟩ ↦ h1.ne h2
  have h0 : μ.restrict s univ = 0 := by simpa [ae_iff, Measure.restrict_apply_univ] using hae_false
  rw [Measure.restrict_apply_univ] at h0; exact hs_pos.ne' h0

private lemma ae_le_of_forall_add_one_div_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (M : ℝ)
    (hnull : ∀ k : ℕ, μ {x | M + 1 / ((k : ℝ) + 1) ≤ f x} = 0) :
    ∀ᵐ x ∂μ, f x ≤ M := by
  have hsub : {x | ¬ f x ≤ M} ⊆ ⋃ k : ℕ, {x | M + 1 / ((k : ℝ) + 1) ≤ f x} := by
    intro x hx; simp only [mem_ofPred_eq, not_le, mem_iUnion] at hx ⊢
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    exact ⟨k, by linarith⟩
  exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull))

/-! ### Section 1: Bounded Lebesgue Density on Compact Intervals -/

section BoundedLebesgueDensity

/-- A Borel measure `ν` on `ℝ` has bounded Lebesgue density on `[a, b]` if `ν` is absolutely
continuous with respect to `volume.restrict (Icc a b)` with Radon–Nikodym derivative bounded
almost everywhere between two positive constants `0 < c₁` and `0 < c₂`. -/
@[expose] def HasBoundedLebesgueDensityOnIcc (ν : Measure ℝ) (a b : ℝ) : Prop :=
  ν ≪ (volume : Measure ℝ).restrict (Icc a b) ∧
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc a b)),
        ENNReal.ofReal c₁ ≤ ν.rnDeriv ((volume : Measure ℝ).restrict (Icc a b)) x ∧
        ν.rnDeriv ((volume : Measure ℝ).restrict (Icc a b)) x ≤ ENNReal.ofReal c₂

lemma hasBoundedLebesgueDensityOnIcc_def (ν : Measure ℝ) (a b : ℝ) :
    HasBoundedLebesgueDensityOnIcc ν a b =
      (ν ≪ (volume : Measure ℝ).restrict (Icc a b) ∧
        ∃ c₁ > 0, ∃ c₂ > 0,
          ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc a b)),
            ENNReal.ofReal c₁ ≤ ν.rnDeriv ((volume : Measure ℝ).restrict (Icc a b)) x ∧
            ν.rnDeriv ((volume : Measure ℝ).restrict (Icc a b)) x ≤ ENNReal.ofReal c₂) := rfl

@[simp, grind =] lemma hasBoundedLebesgueDensityOnIcc_iff {ν : Measure ℝ} {a b : ℝ} :
    HasBoundedLebesgueDensityOnIcc ν a b ↔
      ν ≪ (volume : Measure ℝ).restrict (Icc a b) ∧
        ∃ c₁ > 0, ∃ c₂ > 0,
          ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc a b)),
            ENNReal.ofReal c₁ ≤ ν.rnDeriv ((volume : Measure ℝ).restrict (Icc a b)) x ∧
            ν.rnDeriv ((volume : Measure ℝ).restrict (Icc a b)) x ≤ ENNReal.ofReal c₂ :=
  Iff.rfl

lemma HasBoundedLebesgueDensityOnIcc.absolutelyContinuous {ν : Measure ℝ} {a b : ℝ}
    (h : HasBoundedLebesgueDensityOnIcc ν a b) :
    ν ≪ (volume : Measure ℝ).restrict (Icc a b) := h.1

lemma HasBoundedLebesgueDensityOnIcc.exists_rnDeriv_bounds {ν : Measure ℝ} {a b : ℝ}
    (h : HasBoundedLebesgueDensityOnIcc ν a b) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ᵐ x ∂((volume : Measure ℝ).restrict (Icc a b)),
        ENNReal.ofReal c₁ ≤ ν.rnDeriv ((volume : Measure ℝ).restrict (Icc a b)) x ∧
        ν.rnDeriv ((volume : Measure ℝ).restrict (Icc a b)) x ≤ ENNReal.ofReal c₂ := h.2

/-- Equivalence between `HasBoundedLebesgueDensityOnIcc ν a b` and uniform two-sided Borel
measure bounds against `volume.real (s ∩ Icc a b)` for any finite Borel measure `ν`. -/
theorem hasBoundedLebesgueDensityOnIcc_iff_measureReal_bounds {ν : Measure ℝ}
    [IsFiniteMeasure ν] {a b : ℝ} :
    HasBoundedLebesgueDensityOnIcc ν a b ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ s : Set ℝ, MeasurableSet s →
        c₁ * volume.real (s ∩ Icc a b) ≤ ν.real s ∧
        ν.real s ≤ c₂ * volume.real (s ∩ Icc a b) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc a b)
  have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_volume_restrict_Icc a b
  constructor
  · rintro ⟨h_ac, c₁, hc₁, c₂, hc₂, hae⟩
    refine ⟨c₁, hc₁, c₂, hc₂, fun s hs ↦ ?_⟩
    have hwd : μ₀.withDensity (ν.rnDeriv μ₀) = ν := Measure.withDensity_rnDeriv_eq ν μ₀ h_ac
    have hνs : ν s = ∫⁻ x in s, ν.rnDeriv μ₀ x ∂μ₀ := by
      conv_lhs => rw [← hwd, withDensity_apply _ hs]
    have hae_s : ∀ᵐ x ∂(μ₀.restrict s),
        ENNReal.ofReal c₁ ≤ ν.rnDeriv μ₀ x ∧ ν.rnDeriv μ₀ x ≤ ENNReal.ofReal c₂ :=
      ae_restrict_of_ae hae
    have hlo_e : ENNReal.ofReal c₁ * μ₀ s ≤ ν s := by
      rw [hνs, ← setLIntegral_const]
      exact lintegral_mono_ae (hae_s.mono fun _ hx ↦ hx.1)
    have hhi_e : ν s ≤ ENNReal.ofReal c₂ * μ₀ s := by
      rw [hνs, ← setLIntegral_const]
      exact lintegral_mono_ae (hae_s.mono fun _ hx ↦ hx.2)
    have hμs_eq : μ₀.real s = volume.real (s ∩ Icc a b) := by
      simp [μ₀, Measure.real_def, Measure.restrict_apply hs]
    have hlo_r := ENNReal.toReal_mono (measure_ne_top ν s) hlo_e
    have hhi_r := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₀ s)) hhi_e
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₁.le] at hlo_r
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₂.le] at hhi_r
    exact ⟨hμs_eq ▸ hlo_r, hμs_eq ▸ hhi_r⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hbds⟩
    have h_ac : ν ≪ μ₀ := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
      have h0 : volume.real (s ∩ Icc a b) = 0 := by
        have h1 : μ₀.real s = 0 := by rw [Measure.real_def, hμs, ENNReal.toReal_zero]
        have h2 : μ₀.real s = volume.real (s ∩ Icc a b) := by
          simp [μ₀, Measure.real_def, Measure.restrict_apply hs]
        exact h2.symm.trans h1
      have hle : ν.real s ≤ 0 := by
        simpa [h0] using (hbds s hs).2
      have hreal0 : ν.real s = 0 := le_antisymm hle measureReal_nonneg
      exact (measureReal_eq_zero_iff (measure_ne_top ν s)).mp hreal0
    refine ⟨h_ac, c₁, hc₁, c₂, hc₂, ?_⟩
    set f : ℝ → ℝ≥0∞ := ν.rnDeriv μ₀
    have hf_meas : Measurable f := Measure.measurable_rnDeriv ν μ₀
    have hwd : μ₀.withDensity f = ν := Measure.withDensity_rnDeriv_eq ν μ₀ h_ac
    have h_low_null : μ₀ {x | f x < ENNReal.ofReal c₁} = 0 := by
      have hsub : {x | f x < ENNReal.ofReal c₁} ⊆
          ⋃ k : ℕ, {x | f x ≤ ENNReal.ofReal (c₁ - c₁ / (k + 2 : ℝ))} := by
        intro x hx
        simp only [mem_ofPred_eq, mem_iUnion] at hx ⊢
        have hlt_r : (f x).toReal < c₁ := by
          have hne_top : f x ≠ ⊤ := (lt_of_lt_of_le hx le_top).ne
          have h1 := (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top).mpr hx
          rwa [ENNReal.toReal_ofReal hc₁.le] at h1
        obtain ⟨k, hk⟩ := exists_nat_gt (c₁ / (c₁ - (f x).toReal))
        refine ⟨k, ?_⟩
        have hpos_d : 0 < c₁ - (f x).toReal := sub_pos.mpr hlt_r
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hdiv : c₁ / ((k : ℝ) + 2) < c₁ - (f x).toReal := by
          rw [div_lt_iff₀ hk2]
          have h1 : c₁ < (k : ℝ) * (c₁ - (f x).toReal) := (div_lt_iff₀ hpos_d).mp hk
          nlinarith
        have hle_r : (f x).toReal ≤ c₁ - c₁ / ((k : ℝ) + 2) := by linarith
        have hne_top : f x ≠ ⊤ := (hx.trans_le le_top).ne
        rw [← ENNReal.ofReal_toReal hne_top]
        exact ENNReal.ofReal_le_ofReal hle_r
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
      let sk : Set ℝ := {x | f x ≤ ENNReal.ofReal (c₁ - c₁ / ((k : ℝ) + 2))}
      have hsk_meas : MeasurableSet sk := hf_meas measurableSet_Iic
      have hνsk : ν sk ≤ ENNReal.ofReal (c₁ - c₁ / ((k : ℝ) + 2)) * μ₀ sk := by
        rw [← hwd, withDensity_apply _ hsk_meas, ← setLIntegral_const]
        exact setLIntegral_mono' hsk_meas fun x hx ↦ hx
      have hνsk_r := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₀ sk)) hνsk
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hsub_nonneg : 0 ≤ c₁ - c₁ / ((k : ℝ) + 2) := by
        have hle1 : c₁ / ((k : ℝ) + 2) ≤ c₁ := div_le_self hc₁.le (by linarith)
        linarith
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hsub_nonneg] at hνsk_r
      have hμsk_eq : μ₀.real sk = volume.real (sk ∩ Icc a b) := by
        simp [μ₀, Measure.real_def, Measure.restrict_apply hsk_meas]
      have hlo_r : c₁ * μ₀.real sk ≤ ν.real sk := hμsk_eq ▸ (hbds sk hsk_meas).1
      have hpos_eps : 0 < c₁ / ((k : ℝ) + 2) := div_pos hc₁ hk2
      have hμ_zero : μ₀.real sk = 0 := by
        by_contra hne
        have hpos_m : 0 < μ₀.real sk := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        have hmul_lt : (c₁ - c₁ / ((k : ℝ) + 2)) * μ₀.real sk < c₁ * μ₀.real sk := by
          nlinarith
        change ν.real sk ≤ (c₁ - c₁ / ((k : ℝ) + 2)) * μ₀.real sk at hνsk_r
        linarith
      exact (measureReal_eq_zero_iff (measure_ne_top μ₀ sk)).mp hμ_zero
    have h_high_null : μ₀ {x | ENNReal.ofReal c₂ < f x} = 0 := by
      have hsub : {x | ENNReal.ofReal c₂ < f x} ⊆
          ⋃ k : ℕ, {x | ENNReal.ofReal (c₂ + 1 / ((k : ℝ) + 1)) ≤ f x} := by
        intro x hx
        simp only [mem_ofPred_eq, mem_iUnion] at hx ⊢
        rcases eq_or_ne (f x) ⊤ with htop | hne_top
        · exact ⟨0, htop ▸ le_top⟩
        · have hgt_r : c₂ < (f x).toReal := by
            have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hne_top).mpr hx
            rwa [ENNReal.toReal_ofReal hc₂.le] at this
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((f x).toReal - c₂))
          refine ⟨k, ?_⟩
          have hpos_d : 0 < (f x).toReal - c₂ := sub_pos.mpr hgt_r
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hdiv : 1 / ((k : ℝ) + 1) < (f x).toReal - c₂ := by
            rw [div_lt_iff₀ hk1]
            have h1 : 1 < (k : ℝ) * ((f x).toReal - c₂) := (div_lt_iff₀ hpos_d).mp hk
            nlinarith
          have hle_r : c₂ + 1 / ((k : ℝ) + 1) ≤ (f x).toReal := by linarith
          rw [← ENNReal.ofReal_toReal hne_top]
          exact ENNReal.ofReal_le_ofReal hle_r
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
      let tk : Set ℝ := {x | ENNReal.ofReal (c₂ + 1 / ((k : ℝ) + 1)) ≤ f x}
      have htk_meas : MeasurableSet tk := hf_meas measurableSet_Ici
      have hνtk : ENNReal.ofReal (c₂ + 1 / ((k : ℝ) + 1)) * μ₀ tk ≤ ν tk := by
        rw [← hwd, withDensity_apply _ htk_meas, ← setLIntegral_const]
        exact setLIntegral_mono' htk_meas fun x hx ↦ hx
      have hνtk_r := ENNReal.toReal_mono (measure_ne_top ν tk) hνtk
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hadd_nonneg : 0 ≤ c₂ + 1 / ((k : ℝ) + 1) := by positivity
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hadd_nonneg] at hνtk_r
      have hμtk_eq : μ₀.real tk = volume.real (tk ∩ Icc a b) := by
        simp [μ₀, Measure.real_def, Measure.restrict_apply htk_meas]
      have hhi_r : ν.real tk ≤ c₂ * μ₀.real tk := hμtk_eq ▸ (hbds tk htk_meas).2
      have hpos_eps : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hk1
      have hμ_zero : μ₀.real tk = 0 := by
        by_contra hne
        have hpos_m : 0 < μ₀.real tk := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        have hmul_lt : c₂ * μ₀.real tk < (c₂ + 1 / ((k : ℝ) + 1)) * μ₀.real tk := by
          nlinarith
        change (c₂ + 1 / ((k : ℝ) + 1)) * μ₀.real tk ≤ ν.real tk at hνtk_r
        linarith
      exact (measureReal_eq_zero_iff (measure_ne_top μ₀ tk)).mp hμ_zero
    filter_upwards [compl_mem_ae_iff.mpr h_low_null, compl_mem_ae_iff.mpr h_high_null]
      with x hx1 hx2
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hx1 hx2
    exact ⟨hx1, hx2⟩

lemma hasBoundedLebesgueDensityOnIcc_smul_volume_restrict {a b : ℝ} (hab : a < b) :
    HasBoundedLebesgueDensityOnIcc
      ((ENNReal.ofReal (b - a))⁻¹ • (volume : Measure ℝ).restrict (Icc a b)) a b := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc a b)
  have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_volume_restrict_Icc a b
  have hba : 0 < b - a := sub_pos.mpr hab
  have hinv_lt_top : (ENNReal.ofReal (b - a))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hba)
  have _ : IsFiniteMeasure ((ENNReal.ofReal (b - a))⁻¹ • μ₀) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hinv_lt_top (measure_lt_top μ₀ _)⟩
  rw [hasBoundedLebesgueDensityOnIcc_iff_measureReal_bounds]
  refine ⟨(b - a)⁻¹, inv_pos.mpr hba, (b - a)⁻¹, inv_pos.mpr hba, fun s hs ↦ ?_⟩
  have hreal : ((ENNReal.ofReal (b - a))⁻¹ • μ₀).real s =
      (b - a)⁻¹ * volume.real (s ∩ Icc a b) := by
    rw [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le]
    simp [μ₀, Measure.real_def, Measure.restrict_apply hs]
  rw [hreal]
  exact ⟨le_rfl, le_rfl⟩

end BoundedLebesgueDensity

/-! ### Section 2: Cylinder-to-Borel Measure Comparability on Full-Interval Attractors -/

section CylinderComparability

private def IsFirstHitCylinder {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (_h : IsConformalIFS Φ (Icc a b) V) (U : Set ℝ) (n : ℕ) (w : Fin n → ι) : Prop :=
  (wordMap Φ (List.ofFn w) '' Icc a b ⊆ U) ∧
    ∀ k < n, ¬ (wordMap Φ ((List.ofFn w).take k) '' Icc a b ⊆ U)

private lemma exists_firstHit_cylinder_mem {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b)
    {U : Set ℝ} (hU : IsOpen U) (hU_sub : U ⊆ Ioo a b) {x : ℝ} (hxU : x ∈ U) :
    ∃ (n : ℕ) (w : Fin n → ι),
      IsFirstHitCylinder h U n w ∧ x ∈ wordMap Φ (List.ofFn w) '' Icc a b := by
  classical
  have hx_lim : x ∈ h.limitSet := by rw [hlim]; exact Ioo_subset_Icc_self (hU_sub hxU)
  obtain ⟨ω, rfl⟩ := hx_lim
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU (h.codingMap ω) hxU
  obtain ⟨C, _, ξ, hξ, hdiam⟩ := h.exists_diam_wordMap_le_pow
  have hC0 : Tendsto (fun n : ℕ ↦ C * ξ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
  obtain ⟨n₁, hn₁⟩ := (hC0.eventually (gt_mem_nhds hr_pos)).exists
  have hex : ∃ k : ℕ, wordMap Φ (seqRestrict ω k) '' Icc a b ⊆ U := by
    refine ⟨n₁, fun y hy ↦ hr_sub ?_⟩
    rw [mem_ball]
    have hle : diam (wordMap Φ (seqRestrict ω n₁) '' Icc a b) ≤ C * ξ ^ n₁ := by
      simpa [length_seqRestrict] using hdiam (seqRestrict ω n₁)
    exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded hy
      (h.codingMap_mem_wordMap_image ω n₁)).trans_lt (hle.trans_lt hn₁)
  let n₀ : ℕ := Nat.find hex
  let w₀ : Fin n₀ → ι := fun j ↦ ω j.1
  have hlist_eq : List.ofFn w₀ = seqRestrict ω n₀ := (seqRestrict_eq_list_ofFn ω n₀).symm
  refine ⟨n₀, w₀, ⟨?_, ?_⟩, ?_⟩
  · rw [hlist_eq]; exact Nat.find_spec hex
  · intro k hk hsub
    have htake : (List.ofFn w₀).take k = seqRestrict ω k := by
      rw [seqRestrict_eq_list_ofFn]
      refine List.ext_getElem (by simp [hk.le]) fun i hi _ ↦ by simp [w₀]
    rw [htake] at hsub; exact Nat.find_min hex hk hsub
  · rw [hlist_eq]; exact h.codingMap_mem_wordMap_image ω n₀

private lemma disjoint_firstHit_wordMap_Ioo {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {U : Set ℝ}
    {n₁ n₂ : ℕ} {w₁ : Fin n₁ → ι} {w₂ : Fin n₂ → ι}
    (hf₁ : IsFirstHitCylinder h U n₁ w₁) (hf₂ : IsFirstHitCylinder h U n₂ w₂)
    (hne : (⟨n₁, w₁⟩ : Σ n : ℕ, Fin n → ι) ≠ ⟨n₂, w₂⟩) :
    Disjoint (wordMap Φ (List.ofFn w₁) '' Ioo a b) (wordMap Φ (List.ofFn w₂) '' Ioo a b) := by
  rw [← interior_Icc]
  apply h.wordMap_osc_pairwise
  have hnot_pref : ∀ {m₁ m₂ : ℕ} {u₁ : Fin m₁ → ι} {u₂ : Fin m₂ → ι},
      IsFirstHitCylinder h U m₁ u₁ → IsFirstHitCylinder h U m₂ u₂ →
      (⟨m₁, u₁⟩ : Σ n : ℕ, Fin n → ι) ≠ ⟨m₂, u₂⟩ →
      ¬ (List.ofFn u₁ <+: List.ofFn u₂) := by
    intro m₁ m₂ u₁ u₂ hu₁ hu₂ hne' hpref
    have hlen_le : m₁ ≤ m₂ := by simpa using hpref.length_le
    rcases eq_or_lt_of_le hlen_le with rfl | hlt
    · have heq_l : List.ofFn u₁ = List.ofFn u₂ := hpref.eq_of_length (by simp)
      exact hne' (Sigma.ext rfl (heq_of_eq (List.ofFn_injective heq_l)))
    · have htake : (List.ofFn u₂).take m₁ = List.ofFn u₁ := by
        obtain ⟨t, ht⟩ := hpref; rw [← ht, List.take_left' (by simp)]
      apply hu₂.2 m₁ hlt; rw [htake]; exact hu₁.1
  exact ⟨hnot_pref hf₁ hf₂ hne, hnot_pref hf₂ hf₁ hne.symm⟩

/-- For an atomless Borel measure `ν`, open and closed cylinder intervals have equal measure. -/
lemma measure_wordMap_Ioo_eq_Icc_of_nullSingleton {ι : Type*} {Φ : ι → ℝ → ℝ}
    {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ν : Measure ℝ} (hno : NullSingletonClass ν) (w : Word ι) :
    ν (wordMap Φ w '' Ioo a b) = ν (wordMap Φ w '' Icc a b) := by
  let s := min (wordMap Φ w a) (wordMap Φ w b)
  let t := max (wordMap Φ w a) (wordMap Φ w b)
  rw [h.wordMap_image_Ioo_eq_Ioo w, h.wordMap_image_Icc_eq_Icc w]
  refine le_antisymm (measure_mono Ioo_subset_Icc_self) ?_
  have hsub : Icc s t ⊆ Ioo s t ∪ ({s} ∪ {t}) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | h1
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hy.2 with rfl | h2
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h1, h2⟩
  have hnull : ν ({s} ∪ {t}) = 0 :=
    measure_union_null (hno.measure_singleton s) (hno.measure_singleton t)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

/-- If two finite atomless Borel measures `ν₁, ν₂` supported on `Icc a b` satisfy
`ν₁ (wordMap Φ w '' Icc a b) ≤ ENNReal.ofReal C * ν₂ (wordMap Φ w '' Icc a b)` for every word `w`
of a full-interval conformal IFS (`h.limitSet = Icc a b`), then `ν₁ s ≤ ENNReal.ofReal C * ν₂ s`
for every measurable set `s : Set ℝ`. -/
theorem measure_le_mul_of_cylinder_le {ι : Type*} [Finite ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b)
    {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₂]
    (hno₁ : NullSingletonClass ν₁) (hno₂ : NullSingletonClass ν₂)
    (hsupp₁ : ν₁ (Icc a b)ᶜ = 0) (hsupp₂ : ν₂ (Icc a b)ᶜ = 0)
    {C : ℝ} (_hC : 0 ≤ C)
    (hcyl : ∀ w : Word ι,
      ν₁ (wordMap Φ w '' Icc a b) ≤ ENNReal.ofReal C * ν₂ (wordMap Φ w '' Icc a b))
    {s : Set ℝ} (_hs : MeasurableSet s) :
    ν₁ s ≤ ENNReal.ofReal C * ν₂ s := by
  have hopen : ∀ {U : Set ℝ}, IsOpen U → U ⊆ Ioo a b → ν₁ U ≤ ENNReal.ofReal C * ν₂ U := by
    intro U hU hU_sub
    let Idx := Σ n : ℕ, {w : Fin n → ι // IsFirstHitCylinder h U n w}
    have _ : Countable Idx := inferInstance
    have hU_cov : U ⊆ ⋃ p : Idx, wordMap Φ (List.ofFn p.2.1) '' Icc a b := by
      intro x hxU
      obtain ⟨n, w, hfh, hmem⟩ := exists_firstHit_cylinder_mem h hlim hU hU_sub hxU
      exact mem_iUnion.mpr ⟨⟨n, ⟨w, hfh⟩⟩, hmem⟩
    have hsum_le : ∑' p : Idx, ν₂ (wordMap Φ (List.ofFn p.2.1) '' Icc a b) ≤ ν₂ U := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun S ↦ ?_
      have hdisj : (S : Set Idx).PairwiseDisjoint
          fun p : Idx ↦ wordMap Φ (List.ofFn p.2.1) '' Ioo a b := by
        intro p₁ _ p₂ _ hpne
        refine disjoint_firstHit_wordMap_Ioo h p₁.2.2 p₂.2.2 fun heq ↦ hpne ?_
        rcases p₁ with ⟨n₁, ⟨w₁, hw₁⟩⟩; rcases p₂ with ⟨n₂, ⟨w₂, hw₂⟩⟩
        simp only [Sigma.mk.inj_iff] at heq
        obtain ⟨rfl, hw⟩ := heq
        have hweq : w₁ = w₂ := eq_of_heq hw
        subst hweq; rfl
      have hmeas_p : ∀ p : Idx, MeasurableSet (wordMap Φ (List.ofFn p.2.1) '' Ioo a b) := fun p ↦ by
        rw [h.wordMap_image_Ioo_eq_Ioo]; exact measurableSet_Ioo
      have hsub_U : (⋃ p ∈ S, wordMap Φ (List.ofFn p.2.1) '' Ioo a b) ⊆ U :=
        iUnion₂_subset fun p _ ↦ (image_mono Ioo_subset_Icc_self).trans p.2.2.1
      calc ∑ p ∈ S, ν₂ (wordMap Φ (List.ofFn p.2.1) '' Icc a b)
          = ∑ p ∈ S, ν₂ (wordMap Φ (List.ofFn p.2.1) '' Ioo a b) :=
            Finset.sum_congr rfl fun p _ ↦
              (measure_wordMap_Ioo_eq_Icc_of_nullSingleton h hno₂ _).symm
        _ = ν₂ (⋃ p ∈ S, wordMap Φ (List.ofFn p.2.1) '' Ioo a b) :=
            (measure_biUnion_finset hdisj fun p _ ↦ hmeas_p p).symm
        _ ≤ ν₂ U := measure_mono hsub_U
    calc ν₁ U
        ≤ ν₁ (⋃ p : Idx, wordMap Φ (List.ofFn p.2.1) '' Icc a b) := measure_mono hU_cov
      _ ≤ ∑' p : Idx, ν₁ (wordMap Φ (List.ofFn p.2.1) '' Icc a b) := measure_iUnion_le _
      _ ≤ ∑' p : Idx, ENNReal.ofReal C * ν₂ (wordMap Φ (List.ofFn p.2.1) '' Icc a b) :=
          tsum_le_tsum fun p ↦ hcyl (List.ofFn p.2.1)
      _ = ENNReal.ofReal C * ∑' p : Idx, ν₂ (wordMap Φ (List.ofFn p.2.1) '' Icc a b) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C * ν₂ U := mul_le_mul_right hsum_le _
  let s' : Set ℝ := s ∩ Ioo a b
  have hs_eq_Ioo : ∀ {ν : Measure ℝ}, NullSingletonClass ν → ν (Icc a b)ᶜ = 0 → ν s = ν s' := by
    intro ν hno hsupp
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    have hsub : s ⊆ s' ∪ ((Icc a b)ᶜ ∪ ({a} ∪ {b})) := fun x hx ↦ by
      by_cases hx_ab : x ∈ Icc a b
      · rcases eq_or_lt_of_le hx_ab.1 with rfl | h1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases eq_or_lt_of_le hx_ab.2 with rfl | h2
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl ⟨hx, h1, h2⟩
      · exact Or.inr (Or.inl hx_ab)
    have hnull : ν ((Icc a b)ᶜ ∪ ({a} ∪ {b})) = 0 := measure_union_null hsupp
      (measure_union_null (hno.measure_singleton a) (hno.measure_singleton b))
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  rw [hs_eq_Ioo hno₁ hsupp₁, hs_eq_Ioo hno₂ hsupp₂]
  have h_eps : ∀ k : ℕ,
      ν₁ s' ≤ ENNReal.ofReal C * (ν₂ s' + ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
    intro k
    have hpos : 0 < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨W, hs'W, hW_open, hW_lt⟩ := Set.exists_isOpen_lt_add s' (measure_ne_top ν₂ s') hpos.ne'
    let U : Set ℝ := W ∩ Ioo a b
    have hU_open : IsOpen U := hW_open.inter isOpen_Ioo
    have hs'U : s' ⊆ U := fun x hx ↦ ⟨hs'W hx, hx.2⟩
    have hU_le : ν₂ U ≤ ν₂ s' + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      (measure_mono inter_subset_left).trans hW_lt.le
    calc ν₁ s' ≤ ν₁ U := measure_mono hs'U
      _ ≤ ENNReal.ofReal C * ν₂ U := hopen hU_open inter_subset_right
      _ ≤ ENNReal.ofReal C * (ν₂ s' + ENNReal.ofReal (1 / ((k : ℝ) + 1))) :=
          mul_le_mul_right hU_le _
  have htend : Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal C * (ν₂ s' + ENNReal.ofReal (1 / ((k : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal C * ν₂ s')) := by
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [add_zero] using
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0) (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend h_eps

end CylinderComparability

/-! ### Section 3: Gibbs Pushforwards and Conformal Eigenmeasure on Full-Interval Attractors -/

section FullIntervalGibbs

/-- Any coding pushforward of a measure on `OneSidedMarkovSpace (FullRel ι)` vanishes outside
`Icc a b`. -/
lemma map_codingMap_compl_Icc_eq_zero {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (μ : Measure (OneSidedMarkovSpace (FullRel ι))) :
    (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) (Icc a b)ᶜ = 0 := by
  have hmeas : Measurable (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) :=
    measurable_codingMap_oneSided h
  rw [Measure.map_apply hmeas measurableSet_Icc.compl]
  have hemp : (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) ⁻¹' (Icc a b)ᶜ = ∅ := by
    ext ω; simp [h.codingMap_mem_X ω.1]
  rw [hemp, measure_empty]

private lemma exists_cylinder_volume_comparability {ι : Type*}
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν_pos : 0 < ν.real (Icc a b))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcyl : ∀ (w : Word ι) (hw : 0 < w.length),
      c₁ * Real.exp
          (birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
            w.length (periodicOneSidedSeq hw)) ≤
        ν.real (wordMap Φ w '' Icc a b) ∧
      ν.real (wordMap Φ w '' Icc a b) ≤
        c₂ * Real.exp
          (birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
            w.length (periodicOneSidedSeq hw))) :
    ∃ K₁ > 0, ∃ K₂ > 0, ∀ w : Word ι,
      ENNReal.ofReal K₁ * ((volume : Measure ℝ).restrict (Icc a b)) (wordMap Φ w '' Icc a b) ≤
        ν (wordMap Φ w '' Icc a b) ∧
      ν (wordMap Φ w '' Icc a b) ≤
        ENNReal.ofReal K₂ * ((volume : Measure ℝ).restrict (Icc a b)) (wordMap Φ w '' Icc a b) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc a b)
  obtain ⟨Cd, hCd, hd⟩ := exists_diam_wordMap_Icc_periodic_birkhoffSum_bounds h
  have hCd_pos : 0 < Cd := zero_lt_one.trans_le hCd
  have hab : a < b := h.lt_of_Icc
  have hba : 0 < b - a := sub_pos.mpr hab
  let r₀ : ℝ := ν.real (Icc a b) * (b - a)⁻¹
  have hr₀ : 0 < r₀ := mul_pos hν_pos (inv_pos.mpr hba)
  let K₁ : ℝ := min (c₁ * Cd⁻¹) r₀
  let K₂ : ℝ := max (c₂ * Cd) r₀
  refine ⟨K₁, lt_min (mul_pos hc₁ (inv_pos.mpr hCd_pos)) hr₀,
    K₂, lt_of_lt_of_le hr₀ (le_max_right _ _), fun w ↦ ?_⟩
  have hμ₀_w : μ₀ (wordMap Φ w '' Icc a b) = ENNReal.ofReal (diam (wordMap Φ w '' Icc a b)) := by
    have hsub : wordMap Φ w '' Icc a b ⊆ Icc a b := (h.wordMap_mapsTo_X w).image_subset
    rw [Measure.restrict_apply (by rw [h.wordMap_image_Icc_eq_Icc]; exact measurableSet_Icc),
      inter_eq_left.mpr hsub, h.diam_wordMap_image_Icc_eq w, h.wordMap_image_Icc_eq_Icc w,
      Real.volume_Icc, max_sub_min_eq_abs]
  rw [hμ₀_w]
  rcases Nat.eq_zero_or_pos w.length with hlen0 | hw
  · have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hw_nil
    have hdiam0 : diam (wordMap Φ [] '' Icc a b) = b - a := by
      simp [wordMap_nil, Real.diam_Icc hab.le]
    have him0 : wordMap Φ [] '' Icc a b = Icc a b := by simp [wordMap_nil]
    rw [hdiam0, him0]
    have hK₁_le : K₁ * (b - a) ≤ ν.real (Icc a b) := by
      calc K₁ * (b - a) ≤ r₀ * (b - a) := mul_le_mul_of_nonneg_right (min_le_right _ _) hba.le
        _ = ν.real (Icc a b) := by dsimp [r₀]; field_simp [hba.ne']
    have hK₂_ge : ν.real (Icc a b) ≤ K₂ * (b - a) := by
      calc ν.real (Icc a b) = r₀ * (b - a) := by dsimp [r₀]; field_simp [hba.ne']
        _ ≤ K₂ * (b - a) := mul_le_mul_of_nonneg_right (le_max_right _ _) hba.le
    rw [← ENNReal.ofReal_mul (lt_min (mul_pos hc₁ (inv_pos.mpr hCd_pos)) hr₀).le,
      ← ENNReal.ofReal_mul (lt_of_lt_of_le hr₀ (le_max_right _ _)).le,
      ← ENNReal.ofReal_toReal (measure_ne_top ν (Icc a b))]
    exact ⟨ENNReal.ofReal_le_ofReal hK₁_le, ENNReal.ofReal_le_ofReal hK₂_ge⟩
  · set E_w := Real.exp
      (birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
        w.length (periodicOneSidedSeq hw))
    obtain ⟨hd_lo, hd_hi⟩ := hd w hw
    obtain ⟨hc_lo, hc_hi⟩ := hcyl w hw
    have hlo_r : K₁ * diam (wordMap Φ w '' Icc a b) ≤ ν.real (wordMap Φ w '' Icc a b) := by
      have h1 : Cd⁻¹ * diam (wordMap Φ w '' Icc a b) ≤ E_w := by
        rw [inv_mul_le_iff₀ hCd_pos]; linarith
      calc K₁ * diam (wordMap Φ w '' Icc a b)
          ≤ (c₁ * Cd⁻¹) * diam (wordMap Φ w '' Icc a b) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) diam_nonneg
        _ = c₁ * (Cd⁻¹ * diam (wordMap Φ w '' Icc a b)) := by ring
        _ ≤ c₁ * E_w := mul_le_mul_of_nonneg_left h1 hc₁.le
        _ ≤ ν.real (wordMap Φ w '' Icc a b) := hc_lo
    have hhi_r : ν.real (wordMap Φ w '' Icc a b) ≤ K₂ * diam (wordMap Φ w '' Icc a b) := by
      calc ν.real (wordMap Φ w '' Icc a b)
          ≤ c₂ * E_w := hc_hi
        _ = (c₂ * Cd) * (Cd⁻¹ * E_w) := by field_simp [hCd_pos.ne']
        _ ≤ (c₂ * Cd) * diam (wordMap Φ w '' Icc a b) :=
            mul_le_mul_of_nonneg_left hd_lo (by positivity)
        _ ≤ K₂ * diam (wordMap Φ w '' Icc a b) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg
    rw [← ENNReal.ofReal_mul (lt_min (mul_pos hc₁ (inv_pos.mpr hCd_pos)) hr₀).le,
      ← ENNReal.ofReal_mul (lt_of_lt_of_le hr₀ (le_max_right _ _)).le,
      ← ENNReal.ofReal_toReal (measure_ne_top ν (wordMap Φ w '' Icc a b))]
    exact ⟨ENNReal.ofReal_le_ofReal hlo_r, ENNReal.ofReal_le_ofReal hhi_r⟩

/-- When `h.limitSet = Icc a b`, every zero-pressure Gibbs measure `μ` for
`oneDimGeometricPotential h` pushes forward under `ω ↦ h.codingMap ω.1` to a measure with
bounded Lebesgue density on `[a, b]`. -/
theorem isOneSidedGibbsMeasure_oneDimGeometricPotential_hasBoundedLebesgueDensityOnIcc
    {ι : Type*} [Finite ι] [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b)
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ) :
    HasBoundedLebesgueDensityOnIcc
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) a b := by
  have _ : IsProbabilityMeasure μ := hμ.1
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  let ν := μ.map π
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc a b)
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_map_codingMap h
  have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_volume_restrict_Icc a b
  obtain ⟨ρ₀, hρ₀, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  have hno_ν : NullSingletonClass ν := noAtoms_map_codingMap h hμ hφ_hol hρ₀
  have hno_μ₀ : NullSingletonClass μ₀ := nullSingleton_volume_restrict_Icc a b
  have hsupp_ν : ν (Icc a b)ᶜ = 0 := map_codingMap_compl_Icc_eq_zero h μ
  have hsupp_μ₀ : μ₀ (Icc a b)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hν_Icc : ν (Icc a b) = 1 := by
    rw [← measure_univ (μ := ν)]
    exact (measure_compl_eq_zero_iff_eq_univ measurableSet_Icc).mp hsupp_ν
  have hν_pos : 0 < ν.real (Icc a b) := by simp [Measure.real_def, hν_Icc]
  obtain ⟨c₁, hc₁, c₂, hc₂, hg⟩ := hμ.exists_pos_mul_bounds
  obtain ⟨K₁, hK₁, K₂, hK₂, hcyl⟩ := exists_cylinder_volume_comparability h hν_pos hc₁ hc₂
    fun w hw ↦ by
      have hν_w : ν.real (wordMap Φ w '' Icc a b) =
          μ.real (oneSidedCylinder (FullRel ι) (wordToFin w)) := by
        rw [h.wordMap_image_Icc_eq_Icc w, Measure.real_def, Measure.real_def,
          (map_codingMap_wordMap_intervals h hno_ν w).2.2.1]
      have hfin_eq : (fun j : Fin w.length ↦ (periodicOneSidedSeq hw).1 j.1) = wordToFin w := by
        ext j; simp [Nat.mod_eq_of_lt j.2]
      have hgb := hg w.length (periodicOneSidedSeq hw)
      rw [hfin_eq] at hgb
      simpa [hν_w] using hgb
  rw [hasBoundedLebesgueDensityOnIcc_iff_measureReal_bounds]
  refine ⟨K₁, hK₁, K₂, hK₂, fun s hs ↦ ?_⟩
  have hlo := measure_le_mul_of_cylinder_le h hlim hno_μ₀ hno_ν hsupp_μ₀ hsupp_ν
    (inv_nonneg.mpr hK₁.le)
    (fun w ↦ by
      have hinv : ENNReal.ofReal K₁⁻¹ * (ENNReal.ofReal K₁ * μ₀ (wordMap Φ w '' Icc a b)) ≤
          ENNReal.ofReal K₁⁻¹ * ν (wordMap Φ w '' Icc a b) :=
        mul_le_mul_right (hcyl w).1 _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK₁.le),
        inv_mul_cancel₀ hK₁.ne', ENNReal.ofReal_one, one_mul] at hinv
      exact hinv) hs
  have hhi := measure_le_mul_of_cylinder_le h hlim hno_ν hno_μ₀ hsupp_ν hsupp_μ₀ hK₂.le
    (fun w ↦ (hcyl w).2) hs
  have hμ₀_s : μ₀.real s = volume.real (s ∩ Icc a b) := by
    simp [μ₀, Measure.real_def, Measure.restrict_apply hs]
  have hlo_r := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν s)) hlo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hK₁.le)] at hlo_r
  have hlo_r' : K₁ * μ₀.real s ≤ ν.real s := (le_inv_mul_iff₀ hK₁).mp hlo_r
  have hhi_r := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₀ s)) hhi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK₂.le] at hhi_r
  exact ⟨hμ₀_s ▸ hlo_r', hμ₀_s ▸ hhi_r⟩

/-- Existence of a unit-eigenvalue Ruelle–Perron–Frobenius equilibrium for
`oneDimGeometricPotential h` when `h.limitSet = Icc a b`. -/
lemma exists_ruelleGibbsEquilibrium_oneDimGeometricPotential_of_limitSet_eq_Icc
    {ι : Type*} [Fintype ι] [Nontrivial ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b) :
    ∃ (ρ : ℝ) (eigenf : OneSidedMarkovSpace (FullRel ι) → ℝ)
      (m μ_φ : Measure (OneSidedMarkovSpace (FullRel ι)))
      (νHat : Measure (TwoSidedMarkovSpace (FullRel ι))),
      ρ ∈ Ioo (0 : ℝ) 1 ∧
      IsRuelleGibbsEquilibrium (FullRel ι) ρ (oneDimGeometricPotential h) 1 eigenf m μ_φ νHat ∧
      IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ_φ := by
  obtain ⟨ρ, hρ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  classical
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  obtain ⟨lam, eigenf, m, μ_φ, νHat, H⟩ :=
    ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ.1 hρ.2 hφ_hol
  have hP1 : cifsPressure Φ V 1 = 0 :=
    h.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero.mp hlim
  have hPφ : sftTopologicalPressure (FullRel ι) (oneDimGeometricPotential h) = 0 := by
    have hbr := (sftTopologicalPressure_smul_oneDimGeometricPotential h 1).2.2
    simpa [one_smul, hP1] using hbr
  have hlog_lam : Real.log lam = 0 :=
    H.sftTopologicalPressure_eq_log_eigval.symm.trans hPφ
  have hlam_eq : lam = 1 :=
    Real.log_injOn_pos H.eigval_pos zero_lt_one (hlog_lam.trans Real.log_one.symm)
  subst hlam_eq
  have hμ_gibbs : IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ_φ := by
    have h0 := H.isOneSidedGibbsMeasure_nu hprim
    simpa using h0
  exact ⟨ρ, eigenf, m, μ_φ, νHat, hρ, H, hμ_gibbs⟩

/-- Existence of a zero-pressure Gibbs measure `μ_φ` for `oneDimGeometricPotential h` whose
coding pushforward has bounded Lebesgue density on `[a, b]` whenever `h.limitSet = Icc a b`. -/
theorem exists_oneSidedGibbsMeasure_map_codingMap_hasBoundedLebesgueDensity
    {ι : Type*} [Finite ι] [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b) :
    ∃ μ_φ : Measure (OneSidedMarkovSpace (FullRel ι)),
      IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ_φ ∧
      IsProbabilityMeasure μ_φ ∧
      HasBoundedLebesgueDensityOnIcc
        (μ_φ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) a b := by
  have _ : Fintype ι := Fintype.ofFinite ι
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨_, _, _, μ_φ, _, _, _, hμ_gibbs⟩ :=
    exists_ruelleGibbsEquilibrium_oneDimGeometricPotential_of_limitSet_eq_Icc h hlim
  exact ⟨μ_φ, hμ_gibbs, hμ_gibbs.1,
    isOneSidedGibbsMeasure_oneDimGeometricPotential_hasBoundedLebesgueDensityOnIcc h hlim hμ_gibbs⟩

/-- Unconditional non-degenerate witness for `HasBoundedLebesgueDensityOnIcc` on `[0, 1]`. -/
theorem exists_nondegenerate_hasBoundedLebesgueDensityOnIcc_witness :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ HasBoundedLebesgueDensityOnIcc ν 0 1 := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have _ : IsFiniteMeasure ν := isFiniteMeasure_volume_restrict_Icc 0 1
  refine ⟨ν, hprob, (hasBoundedLebesgueDensityOnIcc_iff_measureReal_bounds).mpr
    ⟨1, one_pos, 1, one_pos, fun s hs ↦ ?_⟩⟩
  simp [ν, Measure.real_def, Measure.restrict_apply hs]

end FullIntervalGibbs

end Papers.arxiv_2509_11527
