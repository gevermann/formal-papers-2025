module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_01992.GaussKuzmin

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characterization of the Gauss--Kuzmin Measure by Reversal Symmetry

Elementary characterization of the Gauss--Kuzmin probability measure `gaussMeasure` on `[0, 1]`
among Borel probability measures with continuous Lebesgue densities via reversal symmetry
`μ(I(a)) = μ(I(a.reverse))` on continued-fraction digit cylinders and fundamental intervals,
together with the dense-prefix and set-integral formulations under standard Lean axioms:
(1) non-atomicity of Lebesgue-density measures, shrinking-interval differentiation for continuous
densities, and the asymptotic ratio law `f([0; a]) = f(0) / (1 + [0; a])` under one-digit extension
reversal symmetry (`nullSingletonClass_of_withDensity`, `tendsto_integral_orientedIco_div`,
`density_cfListVal_eq_div_one_add`); and (2) density of finite continued-fraction convergents with
prescribed lengths in `[0, 1]`, the dense-set, dense-prefix, set-integral, cylinder, and
fundamental-interval characterizations of `gaussMeasure` and `gaussDensity`
(`subset_closure_cfListVal_of_infinite`, `eq_gaussMeasure_of_dense_ratio`,
`eq_gaussMeasure_of_dense_prefix_reverse`, `eq_gaussMeasure_of_cfCylinder_reverse`,
`eq_gaussMeasure_of_fundamentalInterval_reverse`, `eq_gaussMeasure_of_setIntegral`,
`gaussMeasure_characterization_witness`).

## Main declarations

`nullSingletonClass_of_withDensity`, `measure_real_apply_of_withDensity_Icc`,
`tendsto_integral_orientedIco_div`, `density_cfListVal_eq_div_one_add`,
`subset_closure_cfListVal_of_infinite`, `eq_gaussMeasure_of_dense_ratio`,
`eq_gaussMeasure_of_dense_prefix_reverse`, `eq_gaussMeasure_of_cfCylinder_reverse`,
`eq_gaussMeasure_of_fundamentalInterval_reverse`, `eq_gaussMeasure_of_setIntegral`,
`gaussMeasure_characterization_witness`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{eq:proof1.1-mu-def}`: `nullSingletonClass_of_withDensity`,
  `measure_real_apply_of_withDensity_Icc`.
- `\label{lem:proof1.1-lemma1}`, `\label{eq:proof1.1-symmetry1}`:
  `tendsto_integral_orientedIco_div`, `density_cfListVal_eq_div_one_add`.
- `\label{eq:proof1.1-r-formula}`: `subset_closure_cfListVal_of_infinite`.
- `\label{thm:gk-characterization}`, `\label{sec:thm1}`: `eq_gaussMeasure_of_dense_ratio`,
  `eq_gaussMeasure_of_cfCylinder_reverse`, `eq_gaussMeasure_of_fundamentalInterval_reverse`,
  `eq_gaussMeasure_of_setIntegral`, `gaussMeasure_characterization_witness`.
- `\label{rem:thm1refinements}` (dense-prefix part): `eq_gaussMeasure_of_dense_prefix_reverse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Filter Function GenContFract MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Lebesgue-Density Helpers and Asymptotic Density Ratio -/

section DensityRatio

/-- Any measure on `ℝ` obtained from a restriction of Lebesgue measure by `Measure.withDensity`
assigns zero mass to singletons. -/
theorem nullSingletonClass_of_withDensity {μ : Measure ℝ} {s : Set ℝ} {g : ℝ → ℝ≥0∞}
    (hμ : μ = (volume.restrict s).withDensity g) : NullSingletonClass μ := by
  refine ⟨fun x ↦ ?_⟩
  rw [hμ, withDensity_apply _ (measurableSet_singleton x)]
  have h0 : (volume.restrict s).restrict {x} = 0 :=
    Measure.restrict_eq_zero.mpr <| nonpos_iff_eq_zero.mp <|
      (Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton
  rw [h0, lintegral_zero_measure]

private lemma measure_apply_of_withDensity_Icc {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Icc (0 : ℝ) 1) :
    μ E = ENNReal.ofReal (∫ x in E, f x) := by
  rw [hμ, withDensity_apply _ hE, Measure.restrict_restrict hE, inter_eq_left.mpr hsub]
  have hint : Integrable f (volume.restrict E) := hf_cont.integrableOn_Icc.mono_set hsub
  have hae : 0 ≤ᵐ[volume.restrict E] f :=
    ae_restrict_of_forall_mem hE fun x hx ↦ hf_nonneg x (hsub hx)
  exact (ofReal_integral_eq_lintegral_ofReal hint hae).symm

/-- Real measure `μ.real E = ∫ x in E, f x` for a Borel subset `E ⊆ [0, 1]` under a continuous
nonnegative Lebesgue density `f` on `[0, 1]`. -/
theorem measure_real_apply_of_withDensity_Icc {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Icc (0 : ℝ) 1) :
    μ.real E = ∫ x in E, f x := by
  have hae : 0 ≤ᵐ[volume.restrict E] f :=
    ae_restrict_of_forall_mem hE fun x hx ↦ hf_nonneg x (hsub hx)
  rw [measureReal_def, measure_apply_of_withDensity_Icc hf_cont hf_nonneg hμ hE hsub,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae)]

private lemma setIntegral_unit_eq_one_of_isProbabilityMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x)) :
    ∫ x in Icc (0 : ℝ) 1, f x = 1 := by
  have hcompl : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have hprob : μ (Icc (0 : ℝ) 1) = 1 := by
    have huniv : μ (Icc (0 : ℝ) 1 ∪ (Icc (0 : ℝ) 1)ᶜ) = 1 := by
      rw [union_compl_self, measure_univ]
    rwa [measure_union disjoint_compl_right measurableSet_Icc.compl, hcompl, add_zero] at huniv
  have hreal := measure_real_apply_of_withDensity_Icc hf_cont hf_nonneg hμ measurableSet_Icc
    Subset.rfl
  rw [measureReal_def, hprob, ENNReal.toReal_one] at hreal
  exact hreal.symm

private lemma abs_sub_le_of_mem_orientedIco_add {u s x : ℝ} (hx : x ∈ orientedIco u (u + s)) :
    |x - u| ≤ |s| := by
  rw [orientedIco_def] at hx
  split_ifs at hx with h
  · have hs : 0 ≤ s := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg hs]
    linarith [hx.2]
  · have hs : s < 0 := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_neg hs]
    linarith [hx.1]

/-- Shrinking oriented-interval differentiation: if `f` is continuous on `[0, 1]`, `u t → x₀ ∈
[0, 1]`, and `s t → 0` with `s t ≠ 0` and `orientedIco (u t) (u t + s t) ⊆ [0, 1]` eventually, then
`(∫ x in orientedIco (u t) (u t + s t), f x) / |s t| → f x₀`. -/
theorem tendsto_integral_orientedIco_div {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {u s : ℕ → ℝ}
    (hsub : ∀ᶠ t in atTop, orientedIco (u t) (u t + s t) ⊆ Icc (0 : ℝ) 1)
    (hs_ne : ∀ᶠ t in atTop, s t ≠ 0)
    (hu : Tendsto u atTop (𝓝 x₀)) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ (∫ x in orientedIco (u t) (u t + s t), f x) / |s t|)
      atTop (𝓝 (f x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_cont x₀ hx₀) (ε / 2) (half_pos hε)
  have hlim0 : Tendsto (fun t : ℕ ↦ |s t| + |u t - x₀|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ |s t|) atTop (𝓝 0) := by simpa using hs.abs
    have h2 : Tendsto (fun t : ℕ ↦ |u t - x₀|) atTop (𝓝 0) := by
      simpa using (hu.sub_const x₀).abs
    simpa using h1.add h2
  have hlt_δ : ∀ᶠ t in atTop, |s t| + |u t - x₀| < δ :=
    hlim0.eventually (gt_mem_nhds hδ_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsub.and (hs_ne.and hlt_δ))
  refine ⟨N, fun t ht ↦ ?_⟩
  obtain ⟨hsub_t, hs_ne_t, hδ_t⟩ := hN t ht
  set E : Set ℝ := orientedIco (u t) (u t + s t)
  have hvol_lt : volume E < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub_t) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hvol_eq : volume.real E = |s t| := by
    simpa [E] using volume_real_orientedIco (u t) (u t + s t)
  have hs_pos : 0 < |s t| := abs_pos.mpr hs_ne_t
  have hint_f : IntegrableOn f E volume := hf_cont.integrableOn_Icc.mono_set hsub_t
  have hint_c : IntegrableOn (fun _ : ℝ ↦ f x₀) E volume :=
    integrableOn_const hvol_lt.ne
  have hdiff_eq : (∫ x in E, f x) / |s t| - f x₀ = (∫ x in E, (f x - f x₀)) / |s t| := by
    rw [integral_sub hint_f hint_c, setIntegral_const, smul_eq_mul, hvol_eq, sub_div,
      mul_div_cancel_left₀ (f x₀) hs_pos.ne']
  have hbound : ‖∫ x in E, (f x - f x₀)‖ ≤ (ε / 2) * volume.real E := by
    refine norm_setIntegral_le_of_norm_le_const hvol_lt fun x hx ↦ ?_
    have hxu : |x - u t| ≤ |s t| := abs_sub_le_of_mem_orientedIco_add hx
    have hx_dist : dist x x₀ < δ := by
      rw [Real.dist_eq]
      have htri : |x - x₀| ≤ |x - u t| + |u t - x₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x - u t) (u t - x₀)
      linarith
    exact (Real.norm_eq_abs _).trans_le (by
      simpa [Real.dist_eq] using (hδ (hsub_t hx) hx_dist).le)
  rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hs_pos, ← Real.norm_eq_abs, hvol_eq] at *
  have hle : ‖∫ x in E, (f x - f x₀)‖ / |s t| ≤ ε / 2 :=
    (div_le_iff₀ hs_pos).mpr hbound
  linarith

private lemma tendsto_linear_frac_atTop {a b c d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun t : ℕ ↦ (a + (t : ℝ) * b) / (c + (t : ℝ) * d)) atTop (𝓝 (b / d)) := by
  have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun t : ℕ ↦ a * (t : ℝ)⁻¹ + b) atTop (𝓝 b) := by
    simpa using (hinv.const_mul a).add_const b
  have hden : Tendsto (fun t : ℕ ↦ c * (t : ℝ)⁻¹ + d) atTop (𝓝 d) := by
    simpa using (hinv.const_mul c).add_const d
  refine (hnum.div hden hd).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  field_simp [ht0]

/-- If a Borel probability measure `μ` on `[0, 1]` with continuous nonnegative density `f`
satisfies `μ (cfCylinder (a ++ [t])) = μ (cfCylinder (t :: a.reverse))` for a nonempty positive
digit string `a` and all `t ≥ 1`, then `f (cfListVal a) = f 0 / (1 + cfListVal a)`. -/
theorem density_cfListVal_eq_div_one_add {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    {a : List ℕ} (ha_ne : a ≠ []) (ha : ∀ d ∈ a, 1 ≤ d)
    (hsym : ∀ t : ℕ, 1 ≤ t → μ (cfCylinder (a ++ [t])) = μ (cfCylinder (t :: a.reverse))) :
    f (cfListVal a) = f 0 / (1 + cfListVal a) := by
  have : NullSingletonClass μ := nullSingletonClass_of_withDensity hμ
  set p' : ℝ := (convergentMatrix a 0 0 : ℝ)
  set p : ℝ := (convergentMatrix a 0 1 : ℝ)
  set q' : ℝ := (convergentMatrix a 1 0 : ℝ)
  set q : ℝ := (convergentMatrix a 1 1 : ℝ)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (one_le_convergentMatrix_zero_one ha_ne ha)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr (one_le_convergentMatrix_one_one ha)
  have hp' : 0 ≤ p' := Nat.cast_nonneg _
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hq_pos : 0 < q := by linarith
  have hpq_pos : 0 < p + q := by linarith
  let α : ℕ → ℝ := fun t ↦ (p' + (t : ℝ) * p) / (q' + (t : ℝ) * q)
  let δ : ℕ → ℝ := fun t ↦ 1 / ((q' + (t : ℝ) * q) * (q' + ((t : ℝ) + 1) * q))
  let s₁ : ℕ → ℝ := fun t ↦ (-1 : ℝ) ^ (a.length + 1) * δ t
  let β : ℕ → ℝ := fun t ↦ q / (q' + (t : ℝ) * q)
  let ε : ℕ → ℝ := fun t ↦ 1 / ((q' + (t : ℝ) * q) * (p' + q' + (t : ℝ) * (p + q)))
  let s₂ : ℕ → ℝ := fun t ↦ (-1 : ℝ) ^ (a.length + 1) * ε t
  have hδ_pos : ∀ {t : ℕ}, 1 ≤ t → 0 < δ t := fun {t} ht ↦ by
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    exact div_pos one_pos (mul_pos (by nlinarith) (by nlinarith))
  have hε_pos : ∀ {t : ℕ}, 1 ≤ t → 0 < ε t := fun {t} ht ↦ by
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    exact div_pos one_pos (mul_pos (by nlinarith) (by nlinarith))
  have hs₁_abs : ∀ {t : ℕ}, 1 ≤ t → |s₁ t| = δ t := fun {t} ht ↦ by
    simp only [s₁, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hδ_pos ht)]
  have hs₂_abs : ∀ {t : ℕ}, 1 ≤ t → |s₂ t| = ε t := fun {t} ht ↦ by
    simp only [s₂, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hε_pos ht)]
  have hI₁ : ∀ {t : ℕ}, 1 ≤ t →
      fundamentalInterval (a ++ [t]) = orientedIco (α t) (α t + s₁ t) := fun {t} ht ↦ by
    rw [fundamentalInterval_concat ha ht]
    simp only [α, s₁, δ, p', p, q', q, mul_one_div]
  have hI₂ : ∀ {t : ℕ}, 1 ≤ t →
      fundamentalInterval (t :: a.reverse) = orientedIco (β t) (β t + s₂ t) := fun {t} ht ↦ by
    rw [fundamentalInterval_cons_reverse ht ha]
    simp only [β, s₂, ε, p', p, q', q, mul_one_div]
  have hα_lim : Tendsto α atTop (𝓝 (cfListVal a)) := by
    rw [cfListVal_eq_convergentMatrix_div ha]
    exact tendsto_linear_frac_atTop hq_pos.ne'
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    simpa [zero_div] using
      (tendsto_linear_frac_atTop (a := q) (b := 0) (c := q') (d := q) hq_pos.ne').congr
        fun t ↦ by simp [β]
  have hs₁_lim : Tendsto s₁ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℕ ↦ 1 / (t : ℝ)) ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    rw [Real.norm_eq_abs, hs₁_abs ht]
    dsimp only [δ]
    have hf1 : (t : ℝ) ≤ q' + (t : ℝ) * q := by nlinarith
    have hf2 : 1 ≤ q' + ((t : ℝ) + 1) * q := by nlinarith
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hs₂_lim : Tendsto s₂ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℕ ↦ 1 / (t : ℝ)) ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    rw [Real.norm_eq_abs, hs₂_abs ht]
    dsimp only [ε]
    have hf1 : (t : ℝ) ≤ q' + (t : ℝ) * q := by nlinarith
    have hf2 : 1 ≤ p' + q' + (t : ℝ) * (p + q) := by nlinarith
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hsub₁ : ∀ᶠ t in atTop, orientedIco (α t) (α t + s₁ t) ⊆ Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← hI₁ ht]
    refine fundamentalInterval_subset_Icc fun d hd ↦ ?_
    rcases List.mem_append.mp hd with hd | hd
    · exact ha d hd
    · exact List.mem_singleton.mp hd ▸ ht
  have hsub₂ : ∀ᶠ t in atTop, orientedIco (β t) (β t + s₂ t) ⊆ Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← hI₂ ht]
    refine fundamentalInterval_subset_Icc fun d hd ↦ ?_
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ht
    · exact ha d (List.mem_reverse.mp hd)
  have hs₁_ne : ∀ᶠ t in atTop, s₁ t ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact abs_pos.mp (by rw [hs₁_abs ht]; exact hδ_pos ht)
  have hs₂_ne : ∀ᶠ t in atTop, s₂ t ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact abs_pos.mp (by rw [hs₂_abs ht]; exact hε_pos ht)
  have hint₁ := tendsto_integral_orientedIco_div hf_cont ⟨cfListVal_nonneg a, cfListVal_le_one ha⟩
    hsub₁ hs₁_ne hα_lim hs₁_lim
  have hint₂ := tendsto_integral_orientedIco_div hf_cont ⟨le_rfl, zero_le_one⟩
    hsub₂ hs₂_ne hβ_lim hs₂_lim
  have hratio : Tendsto (fun t : ℕ ↦ |s₂ t| / |s₁ t|) atTop (𝓝 (q / (p + q))) := by
    refine (tendsto_linear_frac_atTop (a := q' + q) (b := q) (c := p' + q') (d := p + q)
      hpq_pos.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    have h1 : q' + (t : ℝ) * q ≠ 0 := by nlinarith
    have h2 : q' + ((t : ℝ) + 1) * q ≠ 0 := by nlinarith
    have h3 : p' + q' + (t : ℝ) * (p + q) ≠ 0 := by nlinarith
    rw [hs₂_abs ht, hs₁_abs ht]
    dsimp only [ε, δ]
    field_simp [h1, h2, h3]
    ring
  have heq_ev : (fun t : ℕ ↦ (∫ x in orientedIco (α t) (α t + s₁ t), f x) / |s₁ t|) =ᶠ[atTop]
      fun t : ℕ ↦ ((∫ x in orientedIco (β t) (β t + s₂ t), f x) / |s₂ t|) *
        (|s₂ t| / |s₁ t|) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hat : ∀ d ∈ a ++ [t], 1 ≤ d := fun d hd ↦ by
      rcases List.mem_append.mp hd with h | h <;> [exact ha d h; exact List.mem_singleton.mp h ▸ ht]
    have htr : ∀ d ∈ t :: a.reverse, 1 ≤ d := fun d hd ↦ by
      rcases List.mem_cons.mp hd with rfl | h <;> [exact ht; exact ha d (List.mem_reverse.mp h)]
    have hmeas_eq : μ (fundamentalInterval (a ++ [t])) =
        μ (fundamentalInterval (t :: a.reverse)) := by
      rw [← measure_cfCylinder_eq_fundamentalInterval hat,
        ← measure_cfCylinder_eq_fundamentalInterval htr, hsym t ht]
    have hreal_eq : μ.real (fundamentalInterval (a ++ [t])) =
        μ.real (fundamentalInterval (t :: a.reverse)) :=
      (measureReal_eq_measureReal_iff (measure_ne_top μ _) (measure_ne_top μ _)).mpr hmeas_eq
    rw [measure_real_apply_of_withDensity_Icc hf_cont hf_nonneg hμ
        (measurableSet_fundamentalInterval _) (fundamentalInterval_subset_Icc hat),
      measure_real_apply_of_withDensity_Icc hf_cont hf_nonneg hμ
        (measurableSet_fundamentalInterval _) (fundamentalInterval_subset_Icc htr),
      hI₁ ht, hI₂ ht] at hreal_eq
    have hs₂_pos : (0 : ℝ) < |s₂ t| := by rw [hs₂_abs ht]; exact hε_pos ht
    rw [hreal_eq, div_mul_div_cancel₀ hs₂_pos.ne']
  have hlim_rhs := (hint₂.mul hratio).congr' heq_ev.symm
  have hval := tendsto_nhds_unique hint₁ hlim_rhs
  rw [cfListVal_eq_convergentMatrix_div ha] at hval ⊢
  rw [hval]
  change f 0 * (q / (p + q)) = f 0 / (1 + p / q)
  field_simp [hq_pos.ne', hpq_pos.ne']
  ring

end DensityRatio

/-! ### 2. Density of Convergents and Characterization of `gaussMeasure` -/

section Characterization

private lemma subset_closure_irrational_Ioo :
    Icc (0 : ℝ) 1 ⊆ closure {x ∈ Ioo (0 : ℝ) 1 | Irrational x} := by
  rw [← closure_Ioo (zero_ne_one (α := ℝ))]
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hy_irr : Irrational y
  · exact ⟨y, ⟨hy, hy_irr⟩, by simp [hε]⟩
  · have hy_rat : ∃ q : ℚ, (q : ℝ) = y := by
      simpa [Irrational] using hy_irr
    obtain ⟨q, rfl⟩ := hy_rat
    set φ₀ : ℝ := infEvalInt 0 (fun _ ↦ 1)
    obtain ⟨_, _, hφ_lo, hφ_hi, hφ_irr, _⟩ := golden_ratio_infEval_witness
    have hφ_pos : 0 < φ₀ := lt_trans (by norm_num) hφ_lo
    have hmin_pos : 0 < min ε (1 - (q : ℝ)) := lt_min hε (sub_pos.mpr hy.2)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hmin_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep_pos : 0 < φ₀ / ((m : ℝ) + 1) := div_pos hφ_pos hm_pos
    have hstep_lt : φ₀ / ((m : ℝ) + 1) < min ε (1 - (q : ℝ)) :=
      (div_lt_div_of_pos_right hφ_hi hm_pos).trans hm
    refine ⟨(q : ℝ) + φ₀ / ((m : ℝ) + 1),
      ⟨⟨by linarith [hy.1], by linarith [min_le_right ε (1 - (q : ℝ))]⟩, ?_⟩, ?_⟩
    · rintro ⟨r, hr⟩
      apply hφ_irr
      refine ⟨(r - q) * (m + 1), ?_⟩
      push_cast
      have hmul : ((r : ℝ) - q) * ((m : ℝ) + 1) = φ₀ := by
        have hsub : (r : ℝ) - q = φ₀ / ((m : ℝ) + 1) := by linarith
        rw [hsub, div_mul_cancel₀ φ₀ hm_pos.ne']
      exact hmul
    · rw [Real.dist_eq, show (q : ℝ) - ((q : ℝ) + φ₀ / ((m : ℝ) + 1)) =
        -(φ₀ / ((m : ℝ) + 1)) by ring, abs_neg, abs_of_pos hstep_pos]
      exact lt_of_lt_of_le hstep_lt (min_le_left _ _)

/-- For any infinite set `S : Set ℕ`, the rational continued-fraction values `cfListVal a` of
nonempty positive-integer strings `a` with `a.length + 1 ∈ S` are dense in `[0, 1]`. -/
theorem subset_closure_cfListVal_of_infinite {S : Set ℕ} (hS_inf : S.Infinite) :
    Icc (0 : ℝ) 1 ⊆
      closure (cfListVal '' {a : List ℕ | a ≠ [] ∧ a.length + 1 ∈ S ∧ ∀ d ∈ a, 1 ≤ d}) := by
  refine subset_closure_irrational_Ioo.trans
    (closure_minimal (fun x ⟨hx_Ioo, hx_irr⟩ ↦ ?_) isClosed_closure)
  have hx_Ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx_Ioo
  have hd : ∀ n, 1 ≤ n → 1 ≤ cfDigit x n :=
    (irrational_iff_forall_one_le_cfDigit hx_Ico).mp hx_irr
  have hx_eq : x = infEvalInt 0 (cfDigit x) := eq_infEvalInt_of_one_le_cfDigit hx_Ico hd
  have htend := tendsto_finEvalInt 0 hd
  rw [← hx_eq] at htend
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hex_S : ∃ s ∈ S, M + 1 < s := by
    by_contra! hle
    exact hS_inf ((finite_Iic (M + 1)).subset fun s hs ↦ hle s hs)
  obtain ⟨s, hs_mem, hs_gt⟩ := hex_S
  let n : ℕ := s - 1
  let a : List ℕ := (List.range n).map fun i ↦ cfDigit x (i + 1)
  have hn_pos : 1 ≤ n := by omega
  have hn_ge : M ≤ n := by omega
  have ha_mem : a ∈ {b : List ℕ | b ≠ [] ∧ b.length + 1 ∈ S ∧ ∀ d ∈ b, 1 ≤ d} := by
    refine ⟨List.ne_nil_of_length_pos (by simp [a]; omega), ?_, fun d hd_mem ↦ ?_⟩
    · simp only [a, List.length_map, List.length_range]
      rwa [show n + 1 = s by omega]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd_mem
      exact hd (i + 1) (by omega)
  refine ⟨cfListVal a, ⟨a, ha_mem, rfl⟩, ?_⟩
  have hval : cfListVal a = finEvalInt 0 (cfDigit x) n := by
    rw [cfListVal_def, finEvalInt_def]
  rw [hval, dist_comm]
  exact hM n hn_ge

private lemma eq_gaussMeasure_of_dense_ratio_nonneg {D : Set ℝ} (hD_sub : D ⊆ Icc (0 : ℝ) 1)
    (hD_dense : Icc (0 : ℝ) 1 ⊆ closure D)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfD : ∀ r ∈ D, f r = f 0 / (1 + r)) :
    μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  let g : ℝ → ℝ := fun x ↦ f 0 / (1 + x)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x hx ↦ by linarith [hx.1]
  have hfg_Icc : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x := fun x hx ↦ by
    by_contra hne
    set ε : ℝ := dist (f x) (g x)
    have hε : 0 < ε := dist_pos.mpr hne
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont x hx) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont x hx) (ε / 2) (half_pos hε)
    obtain ⟨r, hr_mem, hr_dist⟩ :=
      Metric.mem_closure_iff.mp (hD_dense hx) (min δ₁ δ₂) (lt_min hδ₁_pos hδ₂_pos)
    have hr_Icc : r ∈ Icc (0 : ℝ) 1 := hD_sub hr_mem
    have hfr_eq : f r = g r := hfD r hr_mem
    have hdf : dist (f r) (f x) < ε / 2 :=
      hδ₁ hr_Icc ((dist_comm r x).trans_lt (hr_dist.trans_le (min_le_left _ _)))
    have hdg : dist (g r) (g x) < ε / 2 :=
      hδ₂ hr_Icc ((dist_comm r x).trans_lt (hr_dist.trans_le (min_le_right _ _)))
    have htri : ε ≤ dist (f x) (f r) + dist (g r) (g x) := by
      dsimp only [ε]
      rw [← hfr_eq]
      exact dist_triangle (f x) (f r) (g x)
    rw [dist_comm (f x) (f r)] at htri
    linarith
  have hint_one := setIntegral_unit_eq_one_of_isProbabilityMeasure hf_cont hf_nonneg hμ
  have hint_eval : ∫ x in Icc (0 : ℝ) 1, f x = f 0 * Real.log 2 := by
    have hcongr : ∫ x in Icc (0 : ℝ) 1, f x = ∫ x in Icc (0 : ℝ) 1, f 0 * (1 + x)⁻¹ :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        rw [hfg_Icc x hx]
        dsimp only [g]
        rw [div_eq_mul_inv]
    rw [hcongr, integral_const_mul, setIntegral_inv_add_Icc zero_lt_one le_rfl zero_le_one]
    norm_num
  have hf0 : f 0 = (Real.log 2)⁻¹ := by
    rw [hint_eval] at hint_one
    exact eq_inv_of_mul_eq_one_left hint_one
  have hf_gauss : ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := fun x hx ↦ by
    rw [hfg_Icc x hx, gaussDensity_eq]
    dsimp only [g]
    rw [hf0, div_eq_mul_inv, mul_inv]
  refine ⟨?_, hf_gauss⟩
  rw [hμ, gaussMeasure_def, genGaussMeasure_def]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)
  dsimp only
  rw [hf_gauss x hx, gaussDensity_def]

private lemma eq_gaussMeasure_of_max_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, max (f x) 0 = gaussDensity x) :
    μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  have hmax : max (f x) 0 = gaussDensity x := h.2 x hx
  have hpos : 0 < gaussDensity x := gaussDensity_pos hx.1
  rcases le_total 0 (f x) with hfx | hfx
  · rwa [max_eq_left hfx] at hmax
  · rw [max_eq_right hfx] at hmax
    linarith

/-- If `D ⊆ [0, 1]` is dense in `[0, 1]` and a Borel probability measure `μ` on `[0, 1]` with
continuous density `f` satisfies `f r = f 0 / (1 + r)` for all `r ∈ D`, then `μ = gaussMeasure`
and `f` agrees with `gaussDensity` on `[0, 1]`. -/
theorem eq_gaussMeasure_of_dense_ratio {D : Set ℝ} (hD_sub : D ⊆ Icc (0 : ℝ) 1)
    (hD_dense : Icc (0 : ℝ) 1 ⊆ closure D)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfD : ∀ r ∈ D, f r = f 0 / (1 + r)) :
    μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  let g : ℝ → ℝ := fun x ↦ max (f x) 0
  have hg_cont : ContinuousOn g (Icc 0 1) := hf_cont.sup continuousOn_const
  have hg_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x := fun x _ ↦ le_max_right (f x) 0
  have hμ_g : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (g x) := by
    convert hμ using 3 with x
    rcases le_total 0 (f x) with hfx | hfx
    · simp [g, max_eq_left hfx]
    · simp [g, max_eq_right hfx, ENNReal.ofReal_of_nonpos hfx]
  refine eq_gaussMeasure_of_max_zero
    (eq_gaussMeasure_of_dense_ratio_nonneg hD_sub hD_dense hg_cont hg_nonneg hμ_g fun r hr ↦ ?_)
  have hr1 : 0 ≤ 1 + r := by linarith [(hD_sub hr).1]
  rw [hfD r hr]
  rcases le_total 0 (f 0) with hf0 | hf0
  · rw [max_eq_left (div_nonneg hf0 hr1), max_eq_left hf0]
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hf0 hr1), max_eq_right hf0, zero_div]

/-- Dense-prefix refinement of the Gauss--Kuzmin characterization: if `A` is a set of nonempty
positive-integer strings whose continued-fraction values `cfListVal '' A` are dense in `[0, 1]`,
and a Borel probability measure `μ` on `[0, 1]` with continuous density `f` satisfies
`μ (cfCylinder (a ++ [t])) = μ (cfCylinder (a ++ [t]).reverse)` for all `a ∈ A` and `t ≥ 1`,
then `μ = gaussMeasure` and `f` agrees with `gaussDensity` on `[0, 1]`. -/
theorem eq_gaussMeasure_of_dense_prefix_reverse {A : Set (List ℕ)}
    (hA_ne : ∀ a ∈ A, a ≠ []) (hA_pos : ∀ a ∈ A, ∀ d ∈ a, 1 ≤ d)
    (hA_dense : Icc (0 : ℝ) 1 ⊆ closure (cfListVal '' A))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    (hsym : ∀ a ∈ A, ∀ t : ℕ, 1 ≤ t →
      μ (cfCylinder (a ++ [t])) = μ (cfCylinder (a ++ [t]).reverse)) :
    μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  let g : ℝ → ℝ := fun x ↦ max (f x) 0
  have hg_cont : ContinuousOn g (Icc 0 1) := hf_cont.sup continuousOn_const
  have hg_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x := fun x _ ↦ le_max_right (f x) 0
  have hμ_g : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (g x) := by
    convert hμ using 3 with x
    rcases le_total 0 (f x) with hfx | hfx
    · simp [g, max_eq_left hfx]
    · simp [g, max_eq_right hfx, ENNReal.ofReal_of_nonpos hfx]
  refine eq_gaussMeasure_of_max_zero
    (eq_gaussMeasure_of_dense_ratio_nonneg ?_ hA_dense hg_cont hg_nonneg hμ_g ?_)
  · rintro _ ⟨a, haA, rfl⟩
    exact ⟨cfListVal_nonneg a, cfListVal_le_one (hA_pos a haA)⟩
  · rintro _ ⟨a, haA, rfl⟩
    refine density_cfListVal_eq_div_one_add hg_cont hg_nonneg hμ_g (hA_ne a haA) (hA_pos a haA)
      fun t ht ↦ ?_
    simpa using hsym a haA t ht

/-- Characterization of the Gauss--Kuzmin measure by symbolic cylinder reversal symmetry: if `S`
is an infinite set of positive integers and `μ` is a Borel probability measure on `[0, 1]` with
continuous density `f` satisfying `μ (cfCylinder a) = μ (cfCylinder a.reverse)` for every
positive-integer string `a` with `a.length ∈ S`, then `μ = gaussMeasure` and `f` agrees with
`gaussDensity` on `[0, 1]`. -/
theorem eq_gaussMeasure_of_cfCylinder_reverse {S : Set ℕ} (hS_pos : ∀ n ∈ S, 1 ≤ n)
    (hS_inf : S.Infinite) {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    (hsym : ∀ a : List ℕ, a.length ∈ S → (∀ d ∈ a, 1 ≤ d) →
      μ (cfCylinder a) = μ (cfCylinder a.reverse)) :
    μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  let A : Set (List ℕ) :=
    {a : List ℕ | (∃ s ∈ S \ {1}, a.length = s - 1) ∧ ∀ d ∈ a, 1 ≤ d}
  have hA_ne : ∀ a ∈ A, a ≠ [] := by
    rintro a ⟨⟨s, ⟨hsS, hs1⟩, hlen⟩, _⟩
    have hs_ge1 : 1 ≤ s := hS_pos s hsS
    have hs_ne1 : s ≠ 1 := hs1
    exact List.ne_nil_of_length_pos (by omega)
  have hA_dense : Icc (0 : ℝ) 1 ⊆ closure (cfListVal '' A) := by
    refine (subset_closure_cfListVal_of_infinite hS_inf).trans (closure_mono (image_mono ?_))
    rintro a ⟨ha_ne, ha_len, ha_pos⟩
    have hlen_pos : 1 ≤ a.length := List.length_pos_of_ne_nil ha_ne
    refine ⟨⟨a.length + 1, ⟨ha_len, ?_⟩, by omega⟩, ha_pos⟩
    simp only [mem_singleton_iff]
    omega
  refine eq_gaussMeasure_of_dense_prefix_reverse hA_ne (fun _ ha ↦ ha.2) hA_dense
    hf_cont hμ fun a ⟨⟨s, ⟨hsS, hs1⟩, hlen⟩, ha_pos⟩ t ht ↦ ?_
  have hs_ge1 : 1 ≤ s := hS_pos s hsS
  have hs_ne1 : s ≠ 1 := hs1
  have hat_len : (a ++ [t]).length ∈ S := by
    rw [List.length_append, List.length_singleton, hlen, show s - 1 + 1 = s by omega]
    exact hsS
  refine hsym (a ++ [t]) hat_len fun d hd ↦ ?_
  rcases List.mem_append.mp hd with hd | hd
  · exact ha_pos d hd
  · exact List.mem_singleton.mp hd ▸ ht

/-- Characterization of the Gauss--Kuzmin measure by fundamental-interval reversal symmetry: if
`S` is an infinite set of positive integers and `μ` is a Borel probability measure on `[0, 1]`
with continuous density `f` satisfying
`μ (fundamentalInterval a) = μ (fundamentalInterval a.reverse)` for every positive-integer string
`a` with `a.length ∈ S`, then `μ = gaussMeasure` and `f` agrees with `gaussDensity` on `[0, 1]`. -/
theorem eq_gaussMeasure_of_fundamentalInterval_reverse {S : Set ℕ} (hS_pos : ∀ n ∈ S, 1 ≤ n)
    (hS_inf : S.Infinite) {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    (hsym : ∀ a : List ℕ, a.length ∈ S → (∀ d ∈ a, 1 ≤ d) →
      μ (fundamentalInterval a) = μ (fundamentalInterval a.reverse)) :
    μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  have : NullSingletonClass μ := nullSingletonClass_of_withDensity hμ
  refine eq_gaussMeasure_of_cfCylinder_reverse hS_pos hS_inf hf_cont hμ fun a hlen ha ↦ ?_
  have har : ∀ d ∈ a.reverse, 1 ≤ d := by simpa using ha
  rw [measure_cfCylinder_eq_fundamentalInterval ha,
    measure_cfCylinder_eq_fundamentalInterval har, hsym a hlen ha]

/-- Set-integral characterization of `gaussMeasure` and `gaussDensity`: if `S` is an infinite
set of positive integers and `μ` is a Borel probability measure supported on `[0, 1]` whose
real mass on Borel subsets of `[0, 1]` is given by integrating a continuous function `f` on
`[0, 1]`, and `μ (cfCylinder a) = μ (cfCylinder a.reverse)` holds for every positive-integer
string `a` with `a.length ∈ S`, then `μ = gaussMeasure` and `f` agrees with `gaussDensity` on
`[0, 1]`. -/
theorem eq_gaussMeasure_of_setIntegral {S : Set ℕ} (hS_pos : ∀ n ∈ S, 1 ≤ n)
    (hS_inf : S.Infinite) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 1)ᶜ = 0) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hμ_int : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc 0 1 → μ.real E = ∫ x in E, f x)
    (hsym : ∀ a : List ℕ, a.length ∈ S → (∀ d ∈ a, 1 ≤ d) →
      μ (cfCylinder a) = μ (cfCylinder a.reverse)) :
    μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  have hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x₀ hx₀ ↦ by
    let u : ℕ → ℝ := fun _ ↦ x₀
    let s : ℕ → ℝ := fun t ↦
      if x₀ ≤ 1 / 2 then 1 / ((t : ℝ) + 1) / 2 else -(1 / ((t : ℝ) + 1) / 2)
    have hsub_all : ∀ t : ℕ, orientedIco (u t) (u t + s t) ⊆ Icc (0 : ℝ) 1 := fun t ↦ by
      have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hs_pos : 0 < 1 / ((t : ℝ) + 1) / 2 := by positivity
      have ht_le : 1 / ((t : ℝ) + 1) / 2 ≤ 1 / 2 := by
        have h1 : 1 / ((t : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) t]) ht_pos.le
        linarith
      refine orientedIco_subset_Icc hx₀ ?_
      dsimp only [u, s]
      split_ifs with hhalf <;> constructor <;> linarith [hx₀.1, hx₀.2]
    have hs_ne : ∀ᶠ t in atTop, s t ≠ 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have hs_pos : 0 < 1 / ((t : ℝ) + 1) / 2 := by positivity
      dsimp only [s]
      split_ifs
      · exact hs_pos.ne'
      · exact neg_ne_zero.mpr hs_pos.ne'
    have hs_lim : Tendsto s atTop (𝓝 0) := by
      have hbase : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1) / 2) atTop (𝓝 0) := by
        simpa using hbase.div_const 2
      dsimp only [s]
      split_ifs
      · exact h0
      · simpa using h0.neg
    have htend := tendsto_integral_orientedIco_div hf_cont hx₀
      (Filter.Eventually.of_forall hsub_all) hs_ne tendsto_const_nhds hs_lim
    refine ge_of_tendsto' htend fun t ↦ ?_
    rw [← hμ_int _ (measurableSet_orientedIco _ _) (hsub_all t)]
    exact div_nonneg measureReal_nonneg (abs_nonneg _)
  let ν : Measure ℝ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (f x)
  have hν_compl : ν (Icc (0 : ℝ) 1)ᶜ = 0 := by
    dsimp only [ν]
    rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hμ : μ = ν := by
    refine Measure.ext_of_Icc μ ν fun a b _ ↦ ?_
    set E : Set ℝ := Icc a b ∩ Icc 0 1
    have hE : MeasurableSet E := measurableSet_Icc.inter measurableSet_Icc
    have hE_sub : E ⊆ Icc (0 : ℝ) 1 := inter_subset_right
    have hμ_E : μ (Icc a b) = μ E := by
      have hsplit := measure_inter_add_sdiff (Icc a b)
        (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (μ := μ)
      have hnull : μ (Icc a b \ Icc 0 1) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hsupp
      rw [hnull, add_zero] at hsplit
      exact hsplit.symm
    have hν_E : ν (Icc a b) = ν E := by
      have hsplit := measure_inter_add_sdiff (Icc a b)
        (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (μ := ν)
      have hnull : ν (Icc a b \ Icc 0 1) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hν_compl
      rw [hnull, add_zero] at hsplit
      exact hsplit.symm
    rw [hμ_E, hν_E, measure_apply_of_withDensity_Icc hf_cont hf_nonneg rfl hE hE_sub,
      ← hμ_int E hE hE_sub, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact eq_gaussMeasure_of_cfCylinder_reverse hS_pos hS_inf hf_cont hμ hsym

/-- Non-vacuity witness verifying that `gaussMeasure`, `gaussDensity`, and `{n : ℕ | 1 ≤ n}`
jointly satisfy all hypotheses of `eq_gaussMeasure_of_cfCylinder_reverse` together with
nonnegativity `0 ≤ gaussDensity x` on `[0, 1]`. -/
theorem gaussMeasure_characterization_witness :
    let S : Set ℕ := {n : ℕ | 1 ≤ n}
    (∀ n ∈ S, 1 ≤ n) ∧ S.Infinite ∧ IsProbabilityMeasure gaussMeasure ∧
      ContinuousOn gaussDensity (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ gaussDensity x) ∧
      gaussMeasure = (volume.restrict (Icc 0 1)).withDensity
        (fun x ↦ ENNReal.ofReal (gaussDensity x)) ∧
      ∀ a : List ℕ, a.length ∈ S → (∀ d ∈ a, 1 ≤ d) →
        gaussMeasure (cfCylinder a) = gaussMeasure (cfCylinder a.reverse) := by
  refine ⟨fun _ hn ↦ hn, ?_, inferInstance, ?_, fun _ hx ↦ gaussDensity_nonneg hx.1, ?_,
    fun _ _ ha ↦ gaussMeasure_cfCylinder_reverse ha⟩
  · exact infinite_of_forall_exists_gt fun n ↦ ⟨n + 1, by simp, by omega⟩
  · rw [funext gaussDensity_def]
    exact continuousOn_genGaussDensity_unit zero_lt_one
  · rw [gaussMeasure_def, genGaussMeasure_def]
    simp_rw [← gaussDensity_def]

end Characterization

end Papers.arxiv_2511_01992
