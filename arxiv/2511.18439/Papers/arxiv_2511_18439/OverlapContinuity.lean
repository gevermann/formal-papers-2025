module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_18439.TwoReplicaFactorization

/-!
# Atomlessness of the Limiting Overlap Law and Local Two-Replica Continuity

This module proves atomlessness (`NullSingletonClass`) of the tilted `Beta(1 / 2, 1 / 2)` law and
the limiting two-spike overlap distribution, together with the local
two-replica approximation bounds used in Theorem 2 of Banerjee and Jana
(`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.nullSingletonClass_tiltedBetaLaw`,
  `Papers.arxiv_2511_18439.nullSingletonClass_limitingOverlapLaw`:
  atomlessness (`NullSingletonClass`) of `tiltedBetaLaw r₀ a` (`0 < r₀`) and of the limiting
  two-spike overlap distribution `limitingOverlapLaw β J c` (`1 < J`, `1 < β * J`).
- `Papers.arxiv_2511_18439.avg_d_integral_close`,
  `Papers.arxiv_2511_18439.pair_d_good_integral_close`:
  product-measure truncation and uniform-continuity comparison bounds for conditional two-replica
  overlap expectations on the optimizer neighborhood.

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 3 (`Theorem 2`, lines 189–203):
  `nullSingletonClass_limitingOverlapLaw`.
- Section 4 (`Proof of Theorem 2`, `\label{eq:densityfinale}`–`\label{eq:rv}`, lines 315–392):
  `nullSingletonClass_tiltedBetaLaw`, `avg_d_integral_close`, `pair_d_good_integral_close`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_18439

/-! ### 1. Atomlessness of `tiltedBetaLaw` and `limitingOverlapLaw` -/

section Atomlessness

/-- For `0 < r₀`, `tiltedBetaLaw r₀ a` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_tiltedBetaLaw {r₀ a : ℝ} (hr₀ : 0 < r₀) :
    NullSingletonClass (tiltedBetaLaw r₀ a) where
  measure_singleton x := by
    rw [tiltedBetaLaw_eq_withDensity hr₀, withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ (measure_singleton x)

private theorem quad_roots_at_most_two {A B C x₁ x₂ x₃ : ℝ} (hA : A ≠ 0)
    (h1 : A * x₁ ^ 2 + B * x₁ + C = 0)
    (h2 : A * x₂ ^ 2 + B * x₂ + C = 0)
    (h3 : A * x₃ ^ 2 + B * x₃ + C = 0) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  by_contra hne
  push Not at hne
  obtain ⟨h12, h13, h23⟩ := hne
  have hd12 : (x₁ - x₂) * (A * (x₁ + x₂) + B) = 0 := by
    linarith [show (x₁ - x₂) * (A * (x₁ + x₂) + B) =
      (A * x₁ ^ 2 + B * x₁ + C) - (A * x₂ ^ 2 + B * x₂ + C) by ring]
  have hd13 : (x₁ - x₃) * (A * (x₁ + x₃) + B) = 0 := by
    linarith [show (x₁ - x₃) * (A * (x₁ + x₃) + B) =
      (A * x₁ ^ 2 + B * x₁ + C) - (A * x₃ ^ 2 + B * x₃ + C) by ring]
  have hlin12 : A * (x₁ + x₂) + B = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hlin13 : A * (x₁ + x₃) + B = 0 :=
    (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
  have hdiff : A * (x₂ - x₃) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hA0 | h23'
  · exact hA hA0
  · exact h23 (sub_eq_zero.mp h23')

private theorem finite_fiber_limitingOverlapRV {r₀ s₁ ζ₁ ζ₂ q : ℝ} (hr₀ : 0 < r₀)
    (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) r₀) (hζ₁ : ζ₁ = 1 ∨ ζ₁ = -1) (hζ₂ : ζ₂ = 1 ∨ ζ₂ = -1) :
    {s₂ ∈ Set.Ioo (0 : ℝ) r₀ | limitingOverlapRV r₀ ((ζ₁, ζ₂), (s₁, s₂)) = q}.Finite := by
  let A : ℝ := r₀ ^ 2
  let B : ℝ := 2 * (r₀ * (q ^ 2 - r₀ * (r₀ - s₁)) - 2 * q ^ 2 * s₁)
  let C : ℝ := (q ^ 2 - r₀ * (r₀ - s₁)) ^ 2
  have hA : A ≠ 0 := pow_ne_zero 2 hr₀.ne'
  have hquad : ∀ s₂ ∈ Set.Ioo (0 : ℝ) r₀,
      limitingOverlapRV r₀ ((ζ₁, ζ₂), (s₁, s₂)) = q →
      A * s₂ ^ 2 + B * s₂ + C = 0 := by
    intro s₂ hs₂ heq
    rw [limitingOverlapRV_eq_of_mem_Icc (Set.Ioo_subset_Icc_self hs₁)
      (Set.Ioo_subset_Icc_self hs₂)] at heq
    have hζ₁2 : ζ₁ ^ 2 = 1 := by rcases hζ₁ with rfl | rfl <;> norm_num
    have hζ₂2 : ζ₂ ^ 2 = 1 := by rcases hζ₂ with rfl | rfl <;> norm_num
    have hsq1 : Real.sqrt (s₁ * s₂) ^ 2 = s₁ * s₂ :=
      Real.sq_sqrt (mul_nonneg hs₁.1.le hs₂.1.le)
    have hsq2 : Real.sqrt ((r₀ - s₁) * (r₀ - s₂)) ^ 2 = (r₀ - s₁) * (r₀ - s₂) :=
      Real.sq_sqrt (mul_nonneg (by linarith [hs₁.2]) (by linarith [hs₂.2]))
    have hstep1 : (q - Real.sqrt (s₁ * s₂) * ζ₁) ^ 2 = (r₀ - s₁) * (r₀ - s₂) := by
      have hid : q - Real.sqrt (s₁ * s₂) * ζ₁ =
          Real.sqrt ((r₀ - s₁) * (r₀ - s₂)) * ζ₂ := by linarith
      rw [hid, mul_pow, hsq2, hζ₂2, mul_one]
    have hstep2 : 2 * q * ζ₁ * Real.sqrt (s₁ * s₂) = r₀ * s₂ + (q ^ 2 - r₀ * (r₀ - s₁)) := by
      have hexp : (q - Real.sqrt (s₁ * s₂) * ζ₁) ^ 2 =
          q ^ 2 - 2 * q * ζ₁ * Real.sqrt (s₁ * s₂) + Real.sqrt (s₁ * s₂) ^ 2 * ζ₁ ^ 2 := by ring
      rw [hexp, hsq1, hζ₁2, mul_one] at hstep1
      linarith
    have hstep3 : 4 * q ^ 2 * (s₁ * s₂) = (r₀ * s₂ + (q ^ 2 - r₀ * (r₀ - s₁))) ^ 2 := by
      have hsq_lhs : (2 * q * ζ₁ * Real.sqrt (s₁ * s₂)) ^ 2 = 4 * q ^ 2 * (s₁ * s₂) := by
        calc (2 * q * ζ₁ * Real.sqrt (s₁ * s₂)) ^ 2
            = 4 * q ^ 2 * ζ₁ ^ 2 * Real.sqrt (s₁ * s₂) ^ 2 := by ring
          _ = 4 * q ^ 2 * 1 * (s₁ * s₂) := by rw [hζ₁2, hsq1]
          _ = 4 * q ^ 2 * (s₁ * s₂) := by ring
      rw [← hsq_lhs, hstep2]
    dsimp [A, B, C]
    linarith [show (r₀ * s₂ + (q ^ 2 - r₀ * (r₀ - s₁))) ^ 2 - 4 * q ^ 2 * (s₁ * s₂) =
      r₀ ^ 2 * s₂ ^ 2 + 2 * (r₀ * (q ^ 2 - r₀ * (r₀ - s₁)) - 2 * q ^ 2 * s₁) * s₂ +
        (q ^ 2 - r₀ * (r₀ - s₁)) ^ 2 by ring]
  let S : Set ℝ := {s₂ ∈ Set.Ioo (0 : ℝ) r₀ | limitingOverlapRV r₀ ((ζ₁, ζ₂), (s₁, s₂)) = q}
  change S.Finite
  rcases S.eq_empty_or_nonempty with h0 | ⟨x₁, hx₁⟩
  · rw [h0]; exact Set.finite_empty
  · by_cases h1 : S \ {x₁} = ∅
    · have hsub : S ⊆ {x₁} := by
        intro x hx
        by_contra hx1
        exact Set.eq_empty_iff_forall_notMem.mp h1 x ⟨hx, hx1⟩
      exact (Set.finite_singleton x₁).subset hsub
    · obtain ⟨x₂, hx₂⟩ := Set.nonempty_iff_ne_empty.mpr h1
      have hsub : S ⊆ {x₁, x₂} := by
        intro x₃ hx₃
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases quad_roots_at_most_two hA (hquad x₁ hx₁.1 hx₁.2)
          (hquad x₂ hx₂.1.1 hx₂.1.2) (hquad x₃ hx₃.1 hx₃.2) with h | h | h
        · exact absurd h.symm hx₂.2
        · left; exact h.symm
        · right; exact h.symm
      exact ((Set.finite_singleton x₂).insert x₁).subset hsub

/-- For `1 < J` and `1 < β * J`, the limiting overlap distribution `limitingOverlapLaw β J c`
has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_limitingOverlapLaw {β J : ℝ} (hJ : 1 < J) (hβJ : 1 < β * J) (c : ℝ) :
    NullSingletonClass (limitingOverlapLaw β J c : Measure ℝ) where
  measure_singleton q := by
    have hJ0 : 0 < J := zero_lt_one.trans hJ
    have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβJ) hJ0.le
    let r₀ : ℝ := rHatZero β J
    have hr₀ : 0 < r₀ := (rHatZero_pos_and_lt_one hβ hJ0 hβJ).1
    let μr : Measure (ℝ × ℝ) := rademacherMeasure.prod rademacherMeasure
    let μs : Measure ℝ := tiltedBetaLaw r₀ (c * β / 2)
    have _ : IsProbabilityMeasure μs := isProbabilityMeasure_tiltedBetaLaw r₀ (c * β / 2)
    have _ : IsProbabilityMeasure μr := by dsimp [μr]; infer_instance
    have _ : NullSingletonClass μs := nullSingletonClass_tiltedBetaLaw hr₀
    have hae_s : ∀ᵐ s ∂μs, s ∈ Set.Ioo (0 : ℝ) r₀ := by
      have hae_u : ∀ᵐ u ∂betaMeasure (1 / 2) (1 / 2), u ∈ Set.Ioo (0 : ℝ) 1 :=
        ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)
      have hae_tilt : ∀ᵐ u ∂((betaMeasure (1 / 2) (1 / 2)).tilted
          (fun u : ℝ ↦ -(c * β / 2) * (r₀ * u))), u ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [Measure.tilted, ae_withDensity_iff (by fun_prop)]
        filter_upwards [hae_u] with u hu _
        exact hu
      have hmap_eq : μs = ((betaMeasure (1 / 2) (1 / 2)).tilted
          (fun u : ℝ ↦ -(c * β / 2) * (r₀ * u))).map (fun u : ℝ ↦ r₀ * u) :=
        tiltedBetaLaw_eq_map_beta r₀ (c * β / 2)
      dsimp [μs] at hmap_eq ⊢
      rw [hmap_eq, ae_map_iff (by fun_prop) measurableSet_Ioo (p := fun s ↦ s ∈ Set.Ioo (0 : ℝ) r₀)]
      filter_upwards [hae_tilt] with u hu
      exact ⟨mul_pos hr₀ hu.1, mul_lt_of_lt_one_right hr₀ hu.2⟩
    rw [limitingOverlapLaw_def, limitingOverlapLawAt_def,
      Measure.map_apply (measurable_limitingOverlapRV r₀) (measurableSet_singleton q),
      limitingOverlapBaseMeasureAt_def]
    rw [Measure.prod_apply ((measurable_limitingOverlapRV r₀) (measurableSet_singleton q)),
      lintegral_eq_zero_iff (measurable_measure_prodMk_left
        ((measurable_limitingOverlapRV r₀) (measurableSet_singleton q)))]
    have hae_ζ : ∀ᵐ ζ ∂μr, ζ.1 ∈ ({1, -1} : Set ℝ) ∧ ζ.2 ∈ ({1, -1} : Set ℝ) := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ae_rademacherMeasure,
        measurePreserving_snd.quasiMeasurePreserving.ae ae_rademacherMeasure] with ζ hζ₁ hζ₂
      exact ⟨by simpa using hζ₁, by simpa using hζ₂⟩
    filter_upwards [hae_ζ] with ζ ⟨hζ₁, hζ₂⟩
    simp only [Pi.zero_apply]
    rw [Measure.prod_apply
      (((measurable_limitingOverlapRV r₀) (measurableSet_singleton q)).preimage
        measurable_prodMk_left),
      lintegral_eq_zero_iff (measurable_measure_prodMk_left
        (((measurable_limitingOverlapRV r₀) (measurableSet_singleton q)).preimage
          measurable_prodMk_left))]
    filter_upwards [hae_s] with s₁ hs₁
    have hsub : Prod.mk s₁ ⁻¹' (Prod.mk ζ ⁻¹' ((limitingOverlapRV r₀) ⁻¹' {q})) ⊆
        {s₂ ∈ Set.Ioo (0 : ℝ) r₀ | limitingOverlapRV r₀ ((ζ.1, ζ.2), (s₁, s₂)) = q} ∪
        (Set.Ioo (0 : ℝ) r₀)ᶜ := by
      intro s₂ hs₂
      by_cases hs₂_mem : s₂ ∈ Set.Ioo (0 : ℝ) r₀
      · left; exact ⟨hs₂_mem, hs₂⟩
      · right; exact hs₂_mem
    refine measure_mono_null hsub (measure_union_null ?_ hae_s)
    exact (finite_fiber_limitingOverlapRV hr₀ hs₁
      (by simpa using hζ₁) (by simpa using hζ₂)).measure_zero μs

end Atomlessness

/-! ### 2. Weak Convergence of the Overlap Law (Theorem 2) and Full RSB -/

section OverlapConvergence

theorem avg_d_integral_close {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {D : Set α} (hD : MeasurableSet D)
    {I_pair : α → α → ℝ} (hI_meas : Measurable (Function.uncurry I_pair))
    {M_f L₀ η : ℝ} (hM_f : 0 < M_f) (hη : 0 < η)
    (hI_bdd : ∀ d₁ d₂, |I_pair d₁ d₂| ≤ M_f) (hL₀_bdd : |L₀| ≤ M_f)
    (hD_compl : μ.real Dᶜ ≤ η / (24 * M_f))
    (hD_close : ∀ d₁ ∈ D, ∀ d₂ ∈ D, |I_pair d₁ d₂ - L₀| ≤ η / 2) :
    |(∫ d₁, ∫ d₂, I_pair d₁ d₂ ∂μ ∂μ) - L₀| ≤ 2 * η / 3 := by
  have hI_int : Integrable (Function.uncurry I_pair) (μ.prod μ) :=
    Integrable.of_bound hI_meas.aestronglyMeasurable M_f (ae_of_all _ fun p ↦ hI_bdd p.1 p.2)
  have hiter : (∫ d₁, ∫ d₂, I_pair d₁ d₂ ∂μ ∂μ) - L₀ =
      ∫ p : α × α, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ) := by
    change (∫ d₁, ∫ d₂, Function.uncurry I_pair (d₁, d₂) ∂μ ∂μ) - L₀ =
      ∫ p : α × α, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)
    rw [← integral_prod (Function.uncurry I_pair) hI_int,
      integral_sub hI_int (integrable_const L₀), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hiter]
  have hsplit := integral_add_compl (hD.prod hD) (hI_int.sub (integrable_const L₀))
  dsimp only [Pi.sub_apply] at hsplit
  rw [← hsplit]
  have h_in : |∫ p in D ×ˢ D, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)| ≤ η / 2 := by
    calc |∫ p in D ×ˢ D, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)|
        ≤ ∫ p in D ×ˢ D, |Function.uncurry I_pair p - L₀| ∂(μ.prod μ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in D ×ˢ D, (η / 2) ∂(μ.prod μ) :=
          setIntegral_mono_on (hI_int.sub (integrable_const L₀)).integrableOn.abs
            (integrableOn_const (hs := measure_ne_top _ _)) (hD.prod hD)
            (fun p hp ↦ hD_close p.1 hp.1 p.2 hp.2)
      _ = (μ.prod μ).real (D ×ˢ D) * (η / 2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (η / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa [Measure.real] using
            ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ.prod μ) (s := D ×ˢ D))
      _ = η / 2 := one_mul _
  have hprod_compl : (μ.prod μ).real (D ×ˢ D)ᶜ ≤ η / (12 * M_f) := by
    have hsub : (D ×ˢ D)ᶜ ⊆ (Dᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Dᶜ) := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
      rcases hp with h1 | h2
      · left; exact ⟨h1, Set.mem_univ _⟩
      · right; exact ⟨Set.mem_univ _, h2⟩
    calc (μ.prod μ).real (D ×ˢ D)ᶜ
        ≤ (μ.prod μ).real ((Dᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Dᶜ)) := measureReal_mono hsub
      _ ≤ (μ.prod μ).real (Dᶜ ×ˢ Set.univ) + (μ.prod μ).real (Set.univ ×ˢ Dᶜ) :=
          measureReal_union_le _ _
      _ = μ.real Dᶜ + μ.real Dᶜ := by
          simp [Measure.real, Measure.prod_prod]
      _ ≤ η / (12 * M_f) := by
          linarith [show η / (24 * M_f) + η / (24 * M_f) = η / (12 * M_f) by ring]
  have h_out : |∫ p in (D ×ˢ D)ᶜ, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)| ≤ η / 6 := by
    calc |∫ p in (D ×ˢ D)ᶜ, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)|
        ≤ ∫ p in (D ×ˢ D)ᶜ, |Function.uncurry I_pair p - L₀| ∂(μ.prod μ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in (D ×ˢ D)ᶜ, (2 * M_f) ∂(μ.prod μ) :=
          setIntegral_mono_on (hI_int.sub (integrable_const L₀)).integrableOn.abs
            (integrableOn_const (hs := measure_ne_top _ _)) (hD.prod hD).compl
            (fun p _ ↦ (abs_sub_le _ 0 _).trans (by
              rw [sub_zero, zero_sub, abs_neg]
              dsimp [Function.uncurry]
              linarith [hI_bdd p.1 p.2, hL₀_bdd]))
      _ = (μ.prod μ).real (D ×ˢ D)ᶜ * (2 * M_f) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (η / (12 * M_f)) * (2 * M_f) := mul_le_mul_of_nonneg_right hprod_compl (by positivity)
      _ = η / 6 := by field_simp [hM_f.ne']; ring
  calc |(∫ p in D ×ˢ D, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)) +
        ∫ p in (D ×ˢ D)ᶜ, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)|
      ≤ |∫ p in D ×ˢ D, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)| +
        |∫ p in (D ×ˢ D)ᶜ, (Function.uncurry I_pair p - L₀) ∂(μ.prod μ)| := abs_add_le _ _
    _ ≤ η / 2 + η / 6 := add_le_add h_in h_out
    _ = 2 * η / 3 := by ring

theorem pair_d_good_integral_close {m K : ℕ} (hK : 0 < K)
    {β J c rHat0 epsTilde δ_uc δ_bulk M_f η : ℝ}
    (hβ : 0 < β) (hJ : 1 < J) (hepsTilde : 0 < epsTilde)
    (hδ_bulk : 0 < δ_bulk) (hM_f : 0 < M_f) (hη : 0 < η)
    (hδ_bulk_eq : δ_bulk = δ_uc / 2)
    (heps_sqrt : 2 * Real.sqrt (2 * epsTilde) < δ_bulk)
    (heps_tilt : 4 * M_f * (Real.exp (2 * |c * β / 2| * epsTilde) - 1) ≤ η / 6)
    (hrHat0_mem : rHat0 ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ →ᵇ ℝ} (hf_bdd : ∀ x : ℝ, |f x| ≤ M_f)
    (hf_uc : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ∀ y ∈ Set.Icc (-3 : ℝ) 3,
      |x - y| < δ_uc → |f x - f y| < η / 6)
    {rHat : Fin (K + 1) → ℝ}
    (hrHat_succ_le : ∀ i : Fin K, rHat i.succ ≤ (β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ))
    (hCr_bulk : (β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde ≤ (η / (24 * M_f)) * δ_bulk ^ 2)
    {d₁ d₂ : EuclideanSpace ℝ (Fin (m + 1))}
    (hd₁_nonneg : ∀ l, 0 ≤ d₁ l) (hd₁_sum : ∑ l, d₁ l = 1) (hd₁_0 : |d₁ 0 - rHat0| ≤ epsTilde)
    (hd₁_blk : ∀ i : Fin K,
      |(∑ r with spikeBlockAssign (m + 2) K hK r = i, d₁ r.succ) - rHat i.succ| ≤ epsTilde)
    (hd₂_nonneg : ∀ l, 0 ≤ d₂ l) (hd₂_sum : ∑ l, d₂ l = 1) (hd₂_0 : |d₂ 0 - rHat0| ≤ epsTilde) :
    let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
    let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
    let a : ℝ := c * β / 2
    |(∫ u₁, ∫ u₂, ∫ ζ₁, ∫ ζ₂,
        f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
          WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ
        ∂μζ ∂μζ
        ∂(μu.tilted (fun u ↦ -a * (d₂ 0 * u)))
        ∂(μu.tilted (fun u ↦ -a * (d₁ 0 * u)))) -
      ∫ x, f x ∂(limitingOverlapLawAt rHat0 β c : Measure ℝ)| ≤ η / 2 := by
  intro μu μζ a
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure μζ := by dsimp [μζ]; infer_instance
  have hae_ζ : ∀ᵐ ζ ∂μζ, ∀ i : Fin (m + 2), ζ i = 1 ∨ ζ i = -1 := by
    rw [ae_all_iff]
    intro i
    have hproj : MeasurePreserving (fun ζ : Fin (m + 2) → ℝ ↦ ζ i) μζ rademacherMeasure :=
      measurePreserving_eval (fun _ : Fin (m + 2) ↦ rademacherMeasure) i
    exact hproj.quasiMeasurePreserving.ae ae_rademacherMeasure
  have hae_u : ∀ᵐ u ∂μu, u ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)).mono fun _ hu ↦ Set.Ioo_subset_Icc_self hu
  have hd₁_0_mem : d₁ 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hd₁_nonneg 0,
      (Finset.single_le_sum (fun l _ ↦ hd₁_nonneg l) (Finset.mem_univ 0)).trans hd₁_sum.le⟩
  have hd₂_0_mem : d₂ 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hd₂_nonneg 0,
      (Finset.single_le_sum (fun l _ ↦ hd₂_nonneg l) (Finset.mem_univ 0)).trans hd₂_sum.le⟩
  -- Bulk variance bound `∑ r : Fin m, d₁ r.succ * d₂ r.succ ≤ (η / (24 * M_f)) * δ_bulk ^ 2`
  have hbulk_sum_le : ∑ r : Fin m, d₁ r.succ * d₂ r.succ ≤ (η / (24 * M_f)) * δ_bulk ^ 2 := by
    let assign : Fin m → Fin K := spikeBlockAssign (m + 2) K hK
    have hfib : ∑ r : Fin m, d₁ r.succ * d₂ r.succ =
        ∑ i : Fin K, ∑ r with assign r = i, d₁ r.succ * d₂ r.succ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hfib_le : ∀ i : Fin K,
        (∑ r with assign r = i, d₁ r.succ * d₂ r.succ) ≤
        ((β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde) *
          (∑ r with assign r = i, d₂ r.succ) := by
      intro i
      have hb1 : ∑ r with assign r = i, d₁ r.succ ≤
          (β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde := by
        have h1 := (abs_le.mp (hd₁_blk i)).2
        dsimp [assign]
        exact (sub_le_iff_le_add'.mp h1).trans
          (add_le_add_left (hrHat_succ_le i) epsTilde)
      calc ∑ r with assign r = i, d₁ r.succ * d₂ r.succ
          ≤ ∑ r with assign r = i,
              ((β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde) * d₂ r.succ := by
            refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_ (hd₂_nonneg r.succ)
            exact (Finset.single_le_sum (fun r' _ ↦ hd₁_nonneg r'.succ) hr).trans hb1
        _ = ((β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde) * ∑ r with assign r = i, d₂ r.succ :=
            (Finset.mul_sum _ _ _).symm
    have hsum_d2 : (∑ i : Fin K, ∑ r with assign r = i, d₂ r.succ) ≤ 1 := by
      rw [Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      have htot : d₂ 0 + ∑ r : Fin m, d₂ r.succ = 1 := by rwa [← Fin.sum_univ_succ]
      linarith [hd₂_nonneg 0]
    rw [hfib]
    calc ∑ i : Fin K, ∑ r with assign r = i, d₁ r.succ * d₂ r.succ
        ≤ ∑ i : Fin K, ((β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde) *
            (∑ r with assign r = i, d₂ r.succ) := Finset.sum_le_sum fun i _ ↦ hfib_le i
      _ = ((β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde) *
            ∑ i : Fin K, ∑ r with assign r = i, d₂ r.succ := (Finset.mul_sum _ _ _).symm
      _ ≤ ((β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde) * 1 := by
          have h2_lt : 2 < J + J⁻¹ := by
            have hJ0 : 0 < J := zero_lt_one.trans hJ
            have hid : J + J⁻¹ - 2 = (J - 1) ^ 2 / J := by field_simp [hJ0.ne']; ring
            linarith [show 0 < (J - 1) ^ 2 / J by positivity]
          exact mul_le_mul_of_nonneg_left hsum_d2 (by positivity)
      _ ≤ (η / (24 * M_f)) * δ_bulk ^ 2 := by linarith
  -- Define the `u`-integrands: actual overlap expectation vs limiting overlap expectation
  let g_act : ℝ → ℝ → ℝ := fun u₁ u₂ ↦
    ∫ ζ₁, ∫ ζ₂,
      f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
        WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ ∂μζ ∂μζ
  let g_lim : ℝ → ℝ → ℝ := fun u₁ u₂ ↦
    ∫ z : ℝ × ℝ, f (limitingOverlapRV rHat0 (z, (rHat0 * u₁, rHat0 * u₂)))
      ∂(rademacherMeasure.prod rademacherMeasure)
  -- For `u₁, u₂ ∈ [0, 1]`, `|g_act u₁ u₂ - g_lim u₁ u₂| ≤ η / 3`
  have hg_diff : ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |g_act u₁ u₂ - g_lim u₁ u₂| ≤ η / 3 := by
    intro u₁ hu₁ u₂ hu₂
    have hlim_rew : g_lim u₁ u₂ =
        ∫ ζ₁, ∫ ζ₂,
          f (limitingOverlapRV rHat0 ((ζ₁ 1 * ζ₂ 1, ζ₁ 0 * ζ₂ 0), (rHat0 * u₁, rHat0 * u₂)))
          ∂μζ ∂μζ := by
      dsimp [g_lim]
      have hm_pair : Measurable (fun q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
          (q.1 1 * q.2 1, q.1 0 * q.2 0)) := by fun_prop
      rw [← rademacher_two_coords_law m,
        integral_map hm_pair.aemeasurable
          ((by fun_prop : Measurable fun z : ℝ × ℝ ↦
            f (limitingOverlapRV rHat0 (z, (rHat0 * u₁, rHat0 * u₂)))).aestronglyMeasurable)]
      have hint_p : Integrable (fun q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
          f (limitingOverlapRV rHat0 ((q.1 1 * q.2 1, q.1 0 * q.2 0), (rHat0 * u₁, rHat0 * u₂))))
          (μζ.prod μζ) :=
        Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
          (ae_of_all _ fun _ ↦ hf_bdd _)
      rw [integral_prod _ hint_p]
    dsimp [g_act]
    rw [hlim_rew]
    let Φ₁ : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) → ℝ := fun q ↦
      f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁)),
        WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))⟫_ℝ
    let Φ₂ : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) → ℝ := fun q ↦
      f (limitingOverlapRV rHat0 ((q.1 1 * q.2 1, q.1 0 * q.2 0), (rHat0 * u₁, rHat0 * u₂)))
    have hΦ₁_meas : Measurable Φ₁ := by unfold Φ₁; fun_prop
    have hΦ₂_meas : Measurable Φ₂ := by unfold Φ₂; fun_prop
    have hΦ₁_int : Integrable Φ₁ (μζ.prod μζ) :=
      Integrable.of_bound hΦ₁_meas.aestronglyMeasurable M_f (ae_of_all _ fun _ ↦ hf_bdd _)
    have hΦ₂_int : Integrable Φ₂ (μζ.prod μζ) :=
      Integrable.of_bound hΦ₂_meas.aestronglyMeasurable M_f (ae_of_all _ fun _ ↦ hf_bdd _)
    have hΦ_sub_int : Integrable (fun q ↦ Φ₁ q - Φ₂ q) (μζ.prod μζ) := hΦ₁_int.sub hΦ₂_int
    rw [← integral_prod Φ₁ hΦ₁_int, ← integral_prod Φ₂ hΦ₂_int, ← integral_sub hΦ₁_int hΦ₂_int]
    let E_bulk : Set ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)) :=
      {q | δ_bulk ≤ |bulkRademacherOverlap d₁ d₂ q.1 q.2|}
    have hE_meas : MeasurableSet E_bulk :=
      measurableSet_le measurable_const (by simp only [bulkRademacherOverlap_def]; fun_prop)
    have hE_prob : (μζ.prod μζ).real E_bulk ≤ η / (24 * M_f) := by
      let drop2 : (Fin (m + 2) → ℝ) → (Fin m → ℝ) := fun ζ r ↦ ζ ⟨r.val + 2, by omega⟩
      have hmp2 : MeasurePreserving (Prod.map drop2 drop2) (μζ.prod μζ)
          ((Measure.pi fun _ : Fin m ↦ rademacherMeasure).prod
            (Measure.pi fun _ : Fin m ↦ rademacherMeasure)) := by
        have hmp_a := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ rademacherMeasure) 0
        have hmp_b := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ rademacherMeasure) 0
        have h1 : MeasurePreserving drop2 μζ (Measure.pi fun _ : Fin m ↦ rademacherMeasure) := by
          have hcomp : drop2 = fun ζ ↦ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0 ζ).2).2 := by
            funext ζ r; rfl
          rw [hcomp]
          exact measurePreserving_snd.comp
            (hmp_b.comp (measurePreserving_snd.comp hmp_a))
        exact h1.prod h1
      have hpre : E_bulk = (Prod.map drop2 drop2) ⁻¹'
          {p : (Fin m → ℝ) × (Fin m → ℝ) |
            δ_bulk ≤ |∑ r : Fin m, (p.1 r * p.2 r) * Real.sqrt (d₁ r.succ * d₂ r.succ)|} := by
        ext q; simp [E_bulk, bulkRademacherOverlap_def, drop2]
      rw [hpre, Measure.real, ← Measure.map_apply hmp2.measurable
        (measurableSet_le measurable_const (by fun_prop)), hmp2.map_eq]
      exact (chebyshev_bulk_rademacher_sum (fun r ↦ d₁ r.succ) (fun r ↦ d₂ r.succ)
        (fun r ↦ hd₁_nonneg r.succ) (fun r ↦ hd₂_nonneg r.succ) hδ_bulk).trans
        (((div_le_div_iff_of_pos_right (sq_pos_of_pos hδ_bulk)).mpr hbulk_sum_le).trans_eq
          (mul_div_cancel_right₀ _ (sq_pos_of_pos hδ_bulk).ne'))
    rw [← integral_add_compl hE_meas hΦ_sub_int]
    have hae_ζ2 : ∀ᵐ q ∂(μζ.prod μζ),
        (∀ i : Fin (m + 2), q.1 i = 1 ∨ q.1 i = -1) ∧
        (∀ i : Fin (m + 2), q.2 i = 1 ∨ q.2 i = -1) := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae_ζ,
        measurePreserving_snd.quasiMeasurePreserving.ae hae_ζ] with q h1 h2
      exact ⟨h1, h2⟩
    have h_in : |∫ q in E_bulkᶜ, (Φ₁ q - Φ₂ q) ∂(μζ.prod μζ)| ≤ η / 6 := by
      calc |∫ q in E_bulkᶜ, (Φ₁ q - Φ₂ q) ∂(μζ.prod μζ)|
          ≤ ∫ q in E_bulkᶜ, |Φ₁ q - Φ₂ q| ∂(μζ.prod μζ) := abs_integral_le_integral_abs
        _ ≤ ∫ _ in E_bulkᶜ, (η / 6) ∂(μζ.prod μζ) := by
            refine integral_mono_ae hΦ_sub_int.abs.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) ?_
            change ∀ᵐ q ∂(μζ.prod μζ).restrict E_bulkᶜ, |Φ₁ q - Φ₂ q| ≤ η / 6
            rw [ae_restrict_iff' hE_meas.compl]
            filter_upwards [hae_ζ2] with q ⟨hζ₁, hζ₂⟩ hq_not
            have hbulk_lt : |bulkRademacherOverlap d₁ d₂ q.1 q.2| < δ_bulk := not_le.mp hq_not
            have hζ1_abs : |q.1 1 * q.2 1| ≤ 1 := by
              rcases hζ₁ 1 with h1 | h1 <;> rcases hζ₂ 1 with h2 | h2 <;> simp [h1, h2]
            have hζ0_abs : |q.1 0 * q.2 0| ≤ 1 := by
              rcases hζ₁ 0 with h1 | h1 <;> rcases hζ₂ 0 with h2 | h2 <;> simp [h1, h2]
            have hdiff_x : |⟪WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁)),
                WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))⟫_ℝ -
                limitingOverlapRV rHat0
                  ((q.1 1 * q.2 1, q.1 0 * q.2 0), (rHat0 * u₁, rHat0 * u₂))| < δ_uc := by
              rw [inner_sphereOfRadBetaDir_eq hd₁_nonneg hd₂_nonneg hu₁ hu₂]
              have hsp := abs_spike_overlap_sub_limitingOverlapRV_le hrHat0_mem hd₁_0_mem hd₂_0_mem
                hu₁ hu₂ hζ1_abs hζ0_abs
              have hsq_le : 2 * Real.sqrt (|d₁ 0 - rHat0| + |d₂ 0 - rHat0|) ≤
                  2 * Real.sqrt (2 * epsTilde) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
              have htri :
                  (Real.sqrt ((d₁ 0 * u₁) * (d₂ 0 * u₂)) * (q.1 1 * q.2 1) +
                    Real.sqrt ((d₁ 0 * (1 - u₁)) * (d₂ 0 * (1 - u₂))) * (q.1 0 * q.2 0) +
                    bulkRademacherOverlap d₁ d₂ q.1 q.2) -
                  limitingOverlapRV rHat0
                    ((q.1 1 * q.2 1, q.1 0 * q.2 0), (rHat0 * u₁, rHat0 * u₂)) =
                  ((Real.sqrt ((d₁ 0 * u₁) * (d₂ 0 * u₂)) * (q.1 1 * q.2 1) +
                    Real.sqrt ((d₁ 0 * (1 - u₁)) * (d₂ 0 * (1 - u₂))) * (q.1 0 * q.2 0)) -
                    limitingOverlapRV rHat0
                      ((q.1 1 * q.2 1, q.1 0 * q.2 0), (rHat0 * u₁, rHat0 * u₂))) +
                    bulkRademacherOverlap d₁ d₂ q.1 q.2 := by ring
              rw [htri]
              calc |_ + bulkRademacherOverlap d₁ d₂ q.1 q.2|
                  ≤ |_ - limitingOverlapRV rHat0
                      ((q.1 1 * q.2 1, q.1 0 * q.2 0), (rHat0 * u₁, rHat0 * u₂))| +
                    |bulkRademacherOverlap d₁ d₂ q.1 q.2| := abs_add_le _ _
                _ < δ_bulk + δ_bulk := by linarith
                _ = δ_uc := by linarith
            have hx_mem : ⟪WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁)),
                WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))⟫_ℝ ∈ Set.Icc (-3 : ℝ) 3 := by
              have h1 : |⟪WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁)),
                  WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))⟫_ℝ| ≤ 1 := by
                have hn1 : ‖WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁))‖ = 1 := by
                  rw [EuclideanSpace.norm_eq]
                  have hsq : ∑ i : Fin (m + 2),
                      ‖(WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁))).ofLp i‖ ^ 2 = 1 := by
                    simp only [Real.norm_eq_abs, sq_abs]
                    have hcoord : ∀ i : Fin (m + 2),
                        (sphereOfRadBetaDir (q.1, u₁, d₁) i) ^ 2 =
                          recombineSpikeDirichlet u₁ d₁ i := by
                      intro i
                      rw [sphereOfRadBetaDir_apply, mul_pow]
                      have hζ2 : (q.1 i) ^ 2 = 1 := by rcases hζ₁ i with h | h <;> simp [h]
                      have hnn : 0 ≤ recombineSpikeDirichlet u₁ d₁ i := by
                        rcases i with ⟨_ | _ | r, hi⟩
                        · rw [show (⟨0, hi⟩ : Fin (m + 2)) = 0 from rfl,
                            recombineSpikeDirichlet_zero]
                          exact mul_nonneg (sub_nonneg.mpr hu₁.2) (hd₁_nonneg 0)
                        · rw [show (⟨0 + 1, hi⟩ : Fin (m + 2)) = 1 from rfl,
                            recombineSpikeDirichlet_one]
                          exact mul_nonneg hu₁.1 (hd₁_nonneg 0)
                        · rw [recombineSpikeDirichlet_add_two]; exact hd₁_nonneg _
                      rw [hζ2, one_mul, Real.sq_sqrt hnn]
                    simp_rw [hcoord, sum_recombineSpikeDirichlet, hd₁_sum]
                  rw [hsq, Real.sqrt_one]
                have hn2 : ‖WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))‖ = 1 := by
                  rw [EuclideanSpace.norm_eq]
                  have hsq : ∑ i : Fin (m + 2),
                      ‖(WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))).ofLp i‖ ^ 2 = 1 := by
                    simp only [Real.norm_eq_abs, sq_abs]
                    have hcoord : ∀ i : Fin (m + 2),
                        (sphereOfRadBetaDir (q.2, u₂, d₂) i) ^ 2 =
                          recombineSpikeDirichlet u₂ d₂ i := by
                      intro i
                      rw [sphereOfRadBetaDir_apply, mul_pow]
                      have hζ2 : (q.2 i) ^ 2 = 1 := by rcases hζ₂ i with h | h <;> simp [h]
                      have hnn : 0 ≤ recombineSpikeDirichlet u₂ d₂ i := by
                        rcases i with ⟨_ | _ | r, hi⟩
                        · rw [show (⟨0, hi⟩ : Fin (m + 2)) = 0 from rfl,
                            recombineSpikeDirichlet_zero]
                          exact mul_nonneg (sub_nonneg.mpr hu₂.2) (hd₂_nonneg 0)
                        · rw [show (⟨0 + 1, hi⟩ : Fin (m + 2)) = 1 from rfl,
                            recombineSpikeDirichlet_one]
                          exact mul_nonneg hu₂.1 (hd₂_nonneg 0)
                        · rw [recombineSpikeDirichlet_add_two]; exact hd₂_nonneg _
                      rw [hζ2, one_mul, Real.sq_sqrt hnn]
                    simp_rw [hcoord, sum_recombineSpikeDirichlet, hd₂_sum]
                  rw [hsq, Real.sqrt_one]
                calc |⟪WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁)),
                      WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))⟫_ℝ|
                    ≤ ‖WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁))‖ *
                      ‖WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))‖ :=
                        abs_real_inner_le_norm _ _
                  _ = 1 := by rw [hn1, hn2, mul_one]
              rw [abs_le] at h1
              exact ⟨by linarith, by linarith⟩
            have hy_mem : limitingOverlapRV rHat0
                ((q.1 1 * q.2 1, q.1 0 * q.2 0), (rHat0 * u₁, rHat0 * u₂)) ∈
                Set.Icc (-3 : ℝ) 3 := by
              rw [limitingOverlapRV_eq_of_mem_Icc
                ⟨mul_nonneg hrHat0_mem.1 hu₁.1, mul_le_of_le_one_right hrHat0_mem.1 hu₁.2⟩
                ⟨mul_nonneg hrHat0_mem.1 hu₂.1, mul_le_of_le_one_right hrHat0_mem.1 hu₂.2⟩]
              have h1 : |Real.sqrt ((rHat0 * u₁) * (rHat0 * u₂)) * (q.1 1 * q.2 1) +
                  Real.sqrt ((rHat0 - rHat0 * u₁) * (rHat0 - rHat0 * u₂)) * (q.1 0 * q.2 0)| ≤
                  2 := by
                have hs1 : Real.sqrt ((rHat0 * u₁) * (rHat0 * u₂)) ≤ 1 := by
                  rw [← Real.sqrt_one]
                  refine Real.sqrt_le_sqrt ?_
                  exact (mul_le_mul
                    ((mul_le_mul hrHat0_mem.2 hu₁.2 hu₁.1 zero_le_one).trans_eq (mul_one _))
                    ((mul_le_mul hrHat0_mem.2 hu₂.2 hu₂.1 zero_le_one).trans_eq (mul_one _))
                    (mul_nonneg hrHat0_mem.1 hu₂.1) zero_le_one).trans_eq (mul_one _)
                have hs2 : Real.sqrt ((rHat0 - rHat0 * u₁) * (rHat0 - rHat0 * u₂)) ≤ 1 := by
                  rw [← Real.sqrt_one]
                  refine Real.sqrt_le_sqrt ?_
                  exact (mul_le_mul
                    (by nlinarith [hrHat0_mem.1, hrHat0_mem.2, hu₁.1, hu₁.2])
                    (by nlinarith [hrHat0_mem.1, hrHat0_mem.2, hu₂.1, hu₂.2])
                    (by nlinarith [hrHat0_mem.1, hrHat0_mem.2, hu₂.1, hu₂.2])
                    zero_le_one).trans_eq (mul_one _)
                calc |_ + _|
                    ≤ |Real.sqrt ((rHat0 * u₁) * (rHat0 * u₂)) * (q.1 1 * q.2 1)| +
                      |Real.sqrt ((rHat0 - rHat0 * u₁) * (rHat0 - rHat0 * u₂)) *
                        (q.1 0 * q.2 0)| := abs_add_le _ _
                  _ = Real.sqrt ((rHat0 * u₁) * (rHat0 * u₂)) * |q.1 1 * q.2 1| +
                      Real.sqrt ((rHat0 - rHat0 * u₁) * (rHat0 - rHat0 * u₂)) *
                        |q.1 0 * q.2 0| := by
                        congr 1 <;> rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                  _ ≤ 1 * 1 + 1 * 1 := add_le_add
                        (mul_le_mul hs1 hζ1_abs (abs_nonneg _) zero_le_one)
                        (mul_le_mul hs2 hζ0_abs (abs_nonneg _) zero_le_one)
                  _ = 2 := by norm_num
              rw [abs_le] at h1
              exact ⟨by linarith, by linarith⟩
            exact (hf_uc _ hx_mem _ hy_mem hdiff_x).le
        _ = (μζ.prod μζ).real E_bulkᶜ * (η / 6) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (η / 6) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simpa [Measure.real] using
              ENNReal.toReal_mono ENNReal.one_ne_top
                (prob_le_one (μ := μζ.prod μζ) (s := E_bulkᶜ))
        _ = η / 6 := one_mul _
    have h_out : |∫ q in E_bulk, (Φ₁ q - Φ₂ q) ∂(μζ.prod μζ)| ≤ η / 6 := by
      calc |∫ q in E_bulk, (Φ₁ q - Φ₂ q) ∂(μζ.prod μζ)|
          ≤ ∫ q in E_bulk, |Φ₁ q - Φ₂ q| ∂(μζ.prod μζ) := abs_integral_le_integral_abs
        _ ≤ ∫ _ in E_bulk, (2 * M_f) ∂(μζ.prod μζ) :=
            setIntegral_mono_on hΦ_sub_int.abs.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) hE_meas
              (fun q _ ↦ (abs_sub_le (Φ₁ q) 0 (Φ₂ q)).trans (by
                rw [sub_zero, zero_sub, abs_neg]
                dsimp [Φ₁, Φ₂]
                exact (add_le_add (hf_bdd _) (hf_bdd _)).trans_eq (two_mul M_f).symm))
        _ = (μζ.prod μζ).real E_bulk * (2 * M_f) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ (η / (24 * M_f)) * (2 * M_f) := mul_le_mul_of_nonneg_right hE_prob (by positivity)
        _ ≤ η / 6 := by
            have hid : (η / (24 * M_f)) * (2 * M_f) = η / 12 := by field_simp [hM_f.ne']; ring
            linarith [show (0 : ℝ) < η / 12 by positivity, show η / 6 = 2 * (η / 12) by ring]
    linarith [abs_add_le (∫ q in E_bulk, (Φ₁ q - Φ₂ q) ∂(μζ.prod μζ))
      (∫ q in E_bulkᶜ, (Φ₁ q - Φ₂ q) ∂(μζ.prod μζ))]
  -- Now integrate over `u₁` and `u₂` and apply `abs_tiltedBeta_integral_sub_le` twice
  let ν₁ : Measure ℝ := μu.tilted (fun u ↦ -a * (d₁ 0 * u))
  let ν₂ : Measure ℝ := μu.tilted (fun u ↦ -a * (d₂ 0 * u))
  let ν₀ : Measure ℝ := μu.tilted (fun u ↦ -a * (rHat0 * u))
  have hprob_tilt : ∀ t : ℝ, IsProbabilityMeasure (μu.tilted (fun u ↦ -a * (t * u))) := by
    intro t
    refine isProbabilityMeasure_tilted ?_
    refine Integrable.of_bound (by fun_prop) (Real.exp (|a * t|)) ?_
    filter_upwards [hae_u] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc -a * (t * u) ≤ |-(a * t) * u| := by
          rw [show -a * (t * u) = -(a * t) * u by ring]; exact le_abs_self _
      _ = |a * t| * u := by rw [abs_mul, abs_neg, abs_of_nonneg hu.1]
      _ ≤ |a * t| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
      _ = |a * t| := mul_one _
  have _ : IsProbabilityMeasure ν₁ := hprob_tilt (d₁ 0)
  have _ : IsProbabilityMeasure ν₂ := hprob_tilt (d₂ 0)
  have _ : IsProbabilityMeasure ν₀ := hprob_tilt rHat0
  have hae_u_tilt : ∀ t : ℝ, ∀ᵐ u ∂(μu.tilted (fun u ↦ -a * (t * u))), u ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    rw [Measure.tilted, ae_withDensity_iff (by fun_prop)]
    filter_upwards [hae_u] with u hu _; exact hu
  have hm_ζ1 : ∀ (u₁ u₂ : ℝ), Measurable (fun ζ₁ : Fin (m + 2) → ℝ ↦
      ∫ ζ₂, f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
        WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ ∂μζ) := fun u₁ u₂ ↦
    ((by fun_prop : Measurable fun p : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
      f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (p.1, u₁, d₁)),
        WithLp.toLp 2 (sphereOfRadBetaDir (p.2, u₂, d₂))⟫_ℝ
      ).stronglyMeasurable.integral_prod_right'.measurable)
  -- Step A: replace `g_act` by `g_lim` under `ν₁ × ν₂` (error `≤ η / 3`)
  have hstepA :
      |(∫ u₁, ∫ u₂, g_act u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₂ ∂ν₁)| ≤ η / 3 := by
    have hinner : ∀ u₁ ∈ Set.Icc (0 : ℝ) 1,
        |(∫ u₂, g_act u₁ u₂ ∂ν₂) - (∫ u₂, g_lim u₁ u₂ ∂ν₂)| ≤ η / 3 := by
      intro u₁ hu₁
      have hint1 : Integrable (g_act u₁) ν₂ :=
        Integrable.of_bound (by
          have hm : Measurable (fun p : ℝ × ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)) ↦
              f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (p.2.1, u₁, d₁)),
                WithLp.toLp 2 (sphereOfRadBetaDir (p.2.2, p.1, d₂))⟫_ℝ) := by fun_prop
          have hrew : g_act u₁ = fun u₂ ↦ ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
              f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁)),
                WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))⟫_ℝ ∂(μζ.prod μζ) := by
            funext u₂; dsimp [g_act]
            rw [integral_prod _
              (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                (ae_of_all _ fun _ ↦ hf_bdd _))]
          rw [hrew]
          exact hm.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
          M_f (ae_of_all _ fun u₂ ↦ by
            dsimp [g_act]
            calc |∫ ζ₁, ∫ ζ₂, _ ∂μζ ∂μζ| ≤ ∫ ζ₁, |∫ ζ₂, _ ∂μζ| ∂μζ :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _ : Fin (m + 2) → ℝ, M_f ∂μζ :=
                  integral_mono
                    (Integrable.of_bound (hm_ζ1 u₁ u₂).aestronglyMeasurable M_f
                      (ae_of_all _ fun _ ↦ by
                        calc |∫ ζ₂, _ ∂μζ| ≤ ∫ ζ₂, |_| ∂μζ := abs_integral_le_integral_abs
                          _ ≤ ∫ _, M_f ∂μζ := integral_mono
                              (Integrable.of_bound
                                ((by fun_prop : Measurable _).aestronglyMeasurable)
                                M_f (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _)
                              (fun _ ↦ hf_bdd _)
                          _ = M_f := by simp)).abs (integrable_const _) (fun _ ↦ by
                    calc |∫ ζ₂, _ ∂μζ| ≤ ∫ ζ₂, |_| ∂μζ := abs_integral_le_integral_abs
                      _ ≤ ∫ _, M_f ∂μζ := integral_mono
                          (Integrable.of_bound
                            ((by fun_prop : Measurable _).aestronglyMeasurable)
                            M_f (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _)
                          (fun _ ↦ hf_bdd _)
                      _ = M_f := by simp)
              _ = M_f := by simp)
      have hint2 : Integrable (g_lim u₁) ν₂ :=
        Integrable.of_bound
          (by
            unfold g_lim
            exact (by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) ↦
              f (limitingOverlapRV rHat0 (p.2, (rHat0 * u₁, rHat0 * p.1)))
              ).stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
          M_f (ae_of_all _ fun u₂ ↦ by
            dsimp [g_lim]
            calc |∫ z, _ ∂_| ≤ ∫ z, |_| ∂_ := abs_integral_le_integral_abs
              _ ≤ ∫ _, M_f ∂_ := integral_mono
                  (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                    (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _) (fun _ ↦ hf_bdd _)
              _ = M_f := by simp)
      rw [← integral_sub hint1 hint2]
      calc |∫ u₂, (g_act u₁ u₂ - g_lim u₁ u₂) ∂ν₂|
          ≤ ∫ u₂, |g_act u₁ u₂ - g_lim u₁ u₂| ∂ν₂ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, (η / 3) ∂ν₂ := by
            refine integral_mono_ae (hint1.sub hint2).abs (integrable_const _) ?_
            filter_upwards [hae_u_tilt (d₂ 0)] with u₂ hu₂
            exact hg_diff u₁ hu₁ u₂ hu₂
        _ = η / 3 := by simp
    have houter1 : Integrable (fun u₁ ↦ ∫ u₂, g_act u₁ u₂ ∂ν₂) ν₁ :=
      Integrable.of_bound (by
        have hrew : (fun u₁ ↦ ∫ u₂, g_act u₁ u₂ ∂ν₂) = fun u₁ ↦
            ∫ q : ℝ × ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)),
              f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (q.2.1, u₁, d₁)),
                WithLp.toLp 2 (sphereOfRadBetaDir (q.2.2, q.1, d₂))⟫_ℝ
              ∂(ν₂.prod (μζ.prod μζ)) := by
          funext u₁
          rw [integral_prod _
            (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
              (ae_of_all _ fun _ ↦ hf_bdd _))]
          refine integral_congr_ae (.of_forall fun u₂ ↦ ?_)
          dsimp [g_act]
          rw [integral_prod _
            (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
              (ae_of_all _ fun _ ↦ hf_bdd _))]
        rw [hrew]
        exact (by fun_prop :
            Measurable fun p : ℝ × (ℝ × ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ))) ↦
          f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (p.2.2.1, p.1, d₁)),
            WithLp.toLp 2 (sphereOfRadBetaDir (p.2.2.2, p.2.1, d₂))⟫_ℝ
          ).stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
        M_f (ae_of_all _ fun u₁ ↦ by
          calc |∫ u₂, g_act u₁ u₂ ∂ν₂| ≤ ∫ u₂, |g_act u₁ u₂| ∂ν₂ := abs_integral_le_integral_abs
            _ ≤ ∫ _ : ℝ, M_f ∂ν₂ := integral_mono (Integrable.of_bound (by
                have hrew : g_act u₁ = fun u₂ ↦ ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
                    f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (q.1, u₁, d₁)),
                      WithLp.toLp 2 (sphereOfRadBetaDir (q.2, u₂, d₂))⟫_ℝ ∂(μζ.prod μζ) := by
                  funext u₂; dsimp [g_act]
                  rw [integral_prod _
                    (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                      (ae_of_all _ fun _ ↦ hf_bdd _))]
                rw [hrew]
                exact (by fun_prop :
                    Measurable fun p : ℝ × ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)) ↦
                  f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (p.2.1, u₁, d₁)),
                    WithLp.toLp 2 (sphereOfRadBetaDir (p.2.2, p.1, d₂))⟫_ℝ
                  ).stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
                M_f (ae_of_all _ fun u₂ ↦ by
                  dsimp [g_act]
                  calc |∫ ζ₁, ∫ ζ₂, _ ∂μζ ∂μζ| ≤ ∫ ζ₁, |∫ ζ₂, _ ∂μζ| ∂μζ :=
                        abs_integral_le_integral_abs
                    _ ≤ ∫ _, M_f ∂μζ := integral_mono
                        (Integrable.of_bound (hm_ζ1 u₁ u₂).aestronglyMeasurable M_f
                          (ae_of_all _ fun _ ↦ by
                            calc |∫ ζ₂, _ ∂μζ| ≤ ∫ ζ₂, |_| ∂μζ := abs_integral_le_integral_abs
                              _ ≤ ∫ _, M_f ∂μζ := integral_mono
                                  (Integrable.of_bound
                                    ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                                    (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _)
                                  (fun _ ↦ hf_bdd _)
                              _ = M_f := by simp)).abs (integrable_const _) (fun _ ↦ by
                          calc |∫ ζ₂, _ ∂μζ| ≤ ∫ ζ₂, |_| ∂μζ := abs_integral_le_integral_abs
                            _ ≤ ∫ _, M_f ∂μζ := integral_mono
                                (Integrable.of_bound
                                  ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                                  (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _)
                                (fun _ ↦ hf_bdd _)
                            _ = M_f := by simp)
                    _ = M_f := by simp)).abs (integrable_const _) (fun u₂ ↦ by
                  dsimp [g_act]
                  calc |∫ ζ₁, ∫ ζ₂, _ ∂μζ ∂μζ| ≤ ∫ ζ₁, |∫ ζ₂, _ ∂μζ| ∂μζ :=
                        abs_integral_le_integral_abs
                    _ ≤ ∫ _, M_f ∂μζ := integral_mono
                        (Integrable.of_bound (hm_ζ1 u₁ u₂).aestronglyMeasurable M_f
                          (ae_of_all _ fun _ ↦ by
                            calc |∫ ζ₂, _ ∂μζ| ≤ ∫ ζ₂, |_| ∂μζ := abs_integral_le_integral_abs
                              _ ≤ ∫ _, M_f ∂μζ := integral_mono
                                  (Integrable.of_bound
                                    ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                                    (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _)
                                  (fun _ ↦ hf_bdd _)
                              _ = M_f := by simp)).abs (integrable_const _) (fun _ ↦ by
                          calc |∫ ζ₂, _ ∂μζ| ≤ ∫ ζ₂, |_| ∂μζ := abs_integral_le_integral_abs
                            _ ≤ ∫ _, M_f ∂μζ := integral_mono
                                (Integrable.of_bound
                                  ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                                  (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _)
                                (fun _ ↦ hf_bdd _)
                            _ = M_f := by simp)
                    _ = M_f := by simp)
            _ = M_f := by simp)
    have houter2 : Integrable (fun u₁ ↦ ∫ u₂, g_lim u₁ u₂ ∂ν₂) ν₁ :=
      Integrable.of_bound
        (by
          have hrew : (fun u₁ ↦ ∫ u₂, g_lim u₁ u₂ ∂ν₂) = fun u₁ ↦
              ∫ q : ℝ × (ℝ × ℝ), f (limitingOverlapRV rHat0 (q.2, (rHat0 * u₁, rHat0 * q.1)))
                ∂(ν₂.prod (rademacherMeasure.prod rademacherMeasure)) := by
            funext u₁
            rw [integral_prod _
              (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                (ae_of_all _ fun _ ↦ hf_bdd _))]
          rw [hrew]
          exact (by fun_prop : Measurable fun p : ℝ × (ℝ × (ℝ × ℝ)) ↦
            f (limitingOverlapRV rHat0 (p.2.2, (rHat0 * p.1, rHat0 * p.2.1)))
            ).stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
        M_f (ae_of_all _ fun u₁ ↦ by
          calc |∫ u₂, g_lim u₁ u₂ ∂ν₂| ≤ ∫ u₂, |g_lim u₁ u₂| ∂ν₂ := abs_integral_le_integral_abs
            _ ≤ ∫ _, M_f ∂ν₂ := integral_mono (Integrable.of_bound
                (by
                  unfold g_lim
                  exact (by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) ↦
                    f (limitingOverlapRV rHat0 (p.2, (rHat0 * u₁, rHat0 * p.1)))
                    ).stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
                M_f (ae_of_all _ fun u₂ ↦ by
                  dsimp [g_lim]
                  calc |∫ z, _ ∂_| ≤ ∫ z, |_| ∂_ := abs_integral_le_integral_abs
                    _ ≤ ∫ _, M_f ∂_ := integral_mono
                        (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                          (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _)
                        (fun _ ↦ hf_bdd _)
                    _ = M_f := by simp)).abs (integrable_const _) (fun u₂ ↦ by
                  dsimp [g_lim]
                  calc |∫ z, _ ∂_| ≤ ∫ z, |_| ∂_ := abs_integral_le_integral_abs
                    _ ≤ ∫ _, M_f ∂_ := integral_mono
                        (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                          (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _)
                        (fun _ ↦ hf_bdd _)
                    _ = M_f := by simp)
            _ = M_f := by simp)
    rw [← integral_sub houter1 houter2]
    calc |∫ u₁, ((∫ u₂, g_act u₁ u₂ ∂ν₂) - (∫ u₂, g_lim u₁ u₂ ∂ν₂)) ∂ν₁|
        ≤ ∫ u₁, |(∫ u₂, g_act u₁ u₂ ∂ν₂) - (∫ u₂, g_lim u₁ u₂ ∂ν₂)| ∂ν₁ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (η / 3) ∂ν₁ := by
          refine integral_mono_ae (houter1.sub houter2).abs (integrable_const _) ?_
          filter_upwards [hae_u_tilt (d₁ 0)] with u₁ hu₁
          exact hinner u₁ hu₁
      _ = η / 3 := by simp
  -- Step B: replace `ν₂` by `ν₀` and `ν₁` by `ν₀` using `abs_tiltedBeta_integral_sub_le`
  have hglim_meas : Measurable (Function.uncurry g_lim) := by
    unfold Function.uncurry g_lim
    exact (by fun_prop : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      f (limitingOverlapRV rHat0 (p.2, (rHat0 * p.1.1, rHat0 * p.1.2)))
      ).stronglyMeasurable.integral_prod_right'.measurable
  have hglim_bdd : ∀ u₁ u₂, |g_lim u₁ u₂| ≤ M_f := fun u₁ u₂ ↦ by
    dsimp [g_lim]
    calc |∫ z, _ ∂_| ≤ ∫ z, |_| ∂_ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M_f ∂_ := integral_mono
          (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
            (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _) (fun _ ↦ hf_bdd _)
      _ = M_f := by simp
  have hstepB1 :
      |(∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₁)| ≤
      2 * M_f * (Real.exp (2 * |a| * epsTilde) - 1) := by
    have hm1 : Measurable (fun u₁ ↦ ∫ u₂, g_lim u₁ u₂ ∂ν₂) :=
      hglim_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hm2 : Measurable (fun u₁ ↦ ∫ u₂, g_lim u₁ u₂ ∂ν₀) :=
      hglim_meas.stronglyMeasurable.integral_prod_right'.measurable
    have h1 : Integrable (fun u₁ ↦ ∫ u₂, g_lim u₁ u₂ ∂ν₂) ν₁ :=
      Integrable.of_bound hm1.aestronglyMeasurable M_f (ae_of_all _ fun u₁ ↦ by
        calc |∫ u₂, g_lim u₁ u₂ ∂ν₂| ≤ ∫ u₂, |g_lim u₁ u₂| ∂ν₂ := abs_integral_le_integral_abs
          _ ≤ ∫ _, M_f ∂ν₂ := integral_mono (Integrable.of_bound
              (hglim_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              M_f (ae_of_all _ fun u₂ ↦ hglim_bdd u₁ u₂)).abs (integrable_const _)
              (fun u₂ ↦ hglim_bdd u₁ u₂)
          _ = M_f := by simp)
    have h2 : Integrable (fun u₁ ↦ ∫ u₂, g_lim u₁ u₂ ∂ν₀) ν₁ :=
      Integrable.of_bound hm2.aestronglyMeasurable M_f (ae_of_all _ fun u₁ ↦ by
        calc |∫ u₂, g_lim u₁ u₂ ∂ν₀| ≤ ∫ u₂, |g_lim u₁ u₂| ∂ν₀ := abs_integral_le_integral_abs
          _ ≤ ∫ _, M_f ∂ν₀ := integral_mono (Integrable.of_bound
              (hglim_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              M_f (ae_of_all _ fun u₂ ↦ hglim_bdd u₁ u₂)).abs (integrable_const _)
              (fun u₂ ↦ hglim_bdd u₁ u₂)
          _ = M_f := by simp)
    rw [← integral_sub h1 h2]
    calc |∫ u₁, ((∫ u₂, g_lim u₁ u₂ ∂ν₂) - (∫ u₂, g_lim u₁ u₂ ∂ν₀)) ∂ν₁|
        ≤ ∫ u₁, |(∫ u₂, g_lim u₁ u₂ ∂ν₂) - (∫ u₂, g_lim u₁ u₂ ∂ν₀)| ∂ν₁ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (2 * M_f * (Real.exp (2 * |a| * epsTilde) - 1)) ∂ν₁ :=
          integral_mono (h1.sub h2).abs (integrable_const _) fun u₁ ↦
            abs_tiltedBeta_integral_sub_le hepsTilde.le hd₂_0 hM_f.le
              (hglim_meas.comp (measurable_const.prodMk measurable_id)) (fun u₂ ↦ hglim_bdd u₁ u₂)
      _ = 2 * M_f * (Real.exp (2 * |a| * epsTilde) - 1) := by simp
  have hstepB2 :
      |(∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₀)| ≤
      2 * M_f * (Real.exp (2 * |a| * epsTilde) - 1) := by
    have hm2 : Measurable (fun u₁ ↦ ∫ u₂, g_lim u₁ u₂ ∂ν₀) :=
      hglim_meas.stronglyMeasurable.integral_prod_right'.measurable
    exact abs_tiltedBeta_integral_sub_le hepsTilde.le hd₁_0 hM_f.le hm2
      (fun u₁ ↦ by
        calc |∫ u₂, g_lim u₁ u₂ ∂ν₀| ≤ ∫ u₂, |g_lim u₁ u₂| ∂ν₀ := abs_integral_le_integral_abs
          _ ≤ ∫ _, M_f ∂ν₀ := integral_mono (Integrable.of_bound
              (hglim_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              M_f (ae_of_all _ fun u₂ ↦ hglim_bdd u₁ u₂)).abs (integrable_const _)
              (fun u₂ ↦ hglim_bdd u₁ u₂)
          _ = M_f := by simp)
  have hlaw_rHat0 :
      (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₀) =
      ∫ x, f x ∂(limitingOverlapLawAt rHat0 β c : Measure ℝ) := by
    rw [limitingOverlapLawAt_def,
      integral_map (measurable_limitingOverlapRV rHat0).aemeasurable
        f.continuous.aestronglyMeasurable,
      limitingOverlapBaseMeasureAt_def]
    dsimp only [ν₀]
    rw [tiltedBetaLaw_eq_map_beta rHat0 a]
    have hprod_map :
        (rademacherMeasure.prod rademacherMeasure).prod
          ((((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (rHat0 * u))).map
              (fun x ↦ rHat0 * x)).prod
            (((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (rHat0 * u))).map
              (fun x ↦ rHat0 * x))) =
        ((rademacherMeasure.prod rademacherMeasure).prod
          (((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (rHat0 * u))).prod
            ((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (rHat0 * u))))).map
          (Prod.map id (Prod.map (fun x ↦ rHat0 * x) (fun x ↦ rHat0 * x))) := by
      rw [← Measure.map_prod_map _ _ measurable_id
        ((measurable_const_mul rHat0).prodMap (measurable_const_mul rHat0)),
        Measure.map_id,
        Measure.map_prod_map _ _ (measurable_const_mul rHat0) (measurable_const_mul rHat0)]
    rw [hprod_map,
      integral_map ((by fun_prop : Measurable _).aemeasurable)
        ((by fun_prop : Measurable _).aestronglyMeasurable),
      integral_prod _
        (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
          (ae_of_all _ fun _ ↦ hf_bdd _))]
    have hswap : ∀ z : ℝ × ℝ,
        (∫ u : ℝ × ℝ, f (limitingOverlapRV rHat0 (z, (rHat0 * u.1, rHat0 * u.2))) ∂(ν₀.prod ν₀)) =
        ∫ u₁, ∫ u₂, f (limitingOverlapRV rHat0 (z, (rHat0 * u₁, rHat0 * u₂))) ∂ν₀ ∂ν₀ := fun z ↦
      integral_prod _
        (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
          (ae_of_all _ fun _ ↦ hf_bdd _))
    change _ = ∫ z : ℝ × ℝ,
      ∫ u : ℝ × ℝ, f (limitingOverlapRV rHat0 (z, (rHat0 * u.1, rHat0 * u.2))) ∂(ν₀.prod ν₀)
      ∂(rademacherMeasure.prod rademacherMeasure)
    simp_rw [hswap]
    have h1 : (∫ z : ℝ × ℝ, ∫ u₁, ∫ u₂,
        f (limitingOverlapRV rHat0 (z, (rHat0 * u₁, rHat0 * u₂))) ∂ν₀ ∂ν₀
        ∂(rademacherMeasure.prod rademacherMeasure)) =
        ∫ u₁, ∫ z : ℝ × ℝ, ∫ u₂,
          f (limitingOverlapRV rHat0 (z, (rHat0 * u₁, rHat0 * u₂))) ∂ν₀
          ∂(rademacherMeasure.prod rademacherMeasure) ∂ν₀ := by
      have hint_h1 : Integrable
          (fun p : (ℝ × ℝ) × ℝ ↦
            ∫ u₂, f (limitingOverlapRV rHat0 (p.1, (rHat0 * p.2, rHat0 * u₂))) ∂ν₀)
          ((rademacherMeasure.prod rademacherMeasure).prod ν₀) :=
        Integrable.of_bound
          ((by fun_prop : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
            f (limitingOverlapRV rHat0 (p.1.1, (rHat0 * p.1.2, rHat0 * p.2)))
            ).stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
          M_f (ae_of_all _ fun p ↦ by
            calc |∫ u₂, _ ∂ν₀| ≤ ∫ u₂, |_| ∂ν₀ := abs_integral_le_integral_abs
              _ ≤ ∫ _, M_f ∂ν₀ := integral_mono
                  (Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) M_f
                    (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _) (fun _ ↦ hf_bdd _)
              _ = M_f := by rw [integral_const, probReal_univ, one_smul])
      rw [← integral_prod _ hint_h1, integral_prod_symm _ hint_h1]
    rw [h1]
    refine integral_congr_ae (.of_forall fun u₁ ↦ ?_)
    dsimp [g_lim]
    have hint_u1 : Integrable
        (fun p : (ℝ × ℝ) × ℝ ↦ f (limitingOverlapRV rHat0 (p.1, (rHat0 * u₁, rHat0 * p.2))))
        ((rademacherMeasure.prod rademacherMeasure).prod ν₀) :=
      Integrable.of_bound
        ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ ↦
          f (limitingOverlapRV rHat0 (p.1, (rHat0 * u₁, rHat0 * p.2)))).aestronglyMeasurable)
        M_f (ae_of_all _ fun _ ↦ hf_bdd _)
    rw [← integral_prod_symm _ hint_u1, integral_prod _ hint_u1]
  rw [← hlaw_rHat0]
  have htot_tri :
      (∫ u₁, ∫ u₂, g_act u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₀) =
      ((∫ u₁, ∫ u₂, g_act u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₂ ∂ν₁)) +
      ((∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₁)) +
      ((∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₀)) := by ring
  rw [htot_tri]
  have h1 := abs_add_le
    (((∫ u₁, ∫ u₂, g_act u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₂ ∂ν₁)) +
      ((∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₁)))
    ((∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₀))
  have h2 := abs_add_le
    ((∫ u₁, ∫ u₂, g_act u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₂ ∂ν₁))
    ((∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₂ ∂ν₁) - (∫ u₁, ∫ u₂, g_lim u₁ u₂ ∂ν₀ ∂ν₁))
  linarith [heps_tilt]


end OverlapConvergence

end Papers.arxiv_2511_18439
