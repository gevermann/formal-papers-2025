module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_18439.OverlapFactorization

/-!
# Two-Replica Conditional Factorization and Perturbation Estimates

This module establishes the two-replica conditional Dirichlet–Beta–Rademacher factorization
(`\label{eq:densityfinale}`–`\label{eq:rv}`, lines 354–391) and elementary perturbation bounds for
Theorem 2 of Banerjee and Jana (`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.spikeDirichletLogWeight`,
  `Papers.arxiv_2511_18439.spikeDirichletGibbs`,
  `Papers.arxiv_2511_18439.integral_diagGibbs_eq_spikeDirichletGibbs`,
  `Papers.arxiv_2511_18439.twoReplica_integral_diagGibbs_eq`:
  normalized `Dirichlet(1, 1/2, ..., 1/2)` marginal law of the block weights and exact two-replica
  iterated conditional representation.
- `Papers.arxiv_2511_18439.bulkRademacherOverlap`,
  `Papers.arxiv_2511_18439.inner_sphereOfRadBetaDir_eq`,
  `Papers.arxiv_2511_18439.abs_spike_overlap_sub_limitingOverlapRV_le`:
  exact two-spike plus bulk Rademacher decomposition of the overlap and square-root stability
  bound around `rHat0`.
- `Papers.arxiv_2511_18439.abs_tiltedBeta_integral_sub_le`:
  perturbation bound for expectations under `betaMeasure (1 / 2) (1 / 2)` tilted by `-a * (d₀ * u)`
  as `d₀ → rHat0`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_18439

section RademacherBulkVariance

/-- The product of two independent Rademacher random variables has Rademacher distribution. -/
theorem rademacher_prod_map_mul :
    (rademacherMeasure.prod rademacherMeasure).map (fun q : ℝ × ℝ ↦ q.1 * q.2) =
      rademacherMeasure := by
  apply Measure.ext
  intro S hS
  have hmul_meas : Measurable (fun q : ℝ × ℝ ↦ q.1 * q.2) := by fun_prop
  rw [Measure.map_apply hmul_meas hS, Measure.prod_apply (hmul_meas hS)]
  have hae : (fun s₁ : ℝ ↦
      rademacherMeasure (Prod.mk s₁ ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' S))) =ᵐ[rademacherMeasure]
      fun _ ↦ rademacherMeasure S := by
    filter_upwards [ae_rademacherMeasure] with s₁ hs₁
    have hpre : Prod.mk s₁ ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' S) =
        (fun s₂ : ℝ ↦ s₁ * s₂) ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply (measurable_const_mul s₁) hS, rademacherMeasure_map_sign_mul hs₁]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Coordinatewise product of two i.i.d. Rademacher vectors on `Fin m` has law
`Measure.pi fun _ : Fin m ↦ rademacherMeasure`. -/
theorem rademacher_pi_prod_mul_law : ∀ m : ℕ,
    ((Measure.pi fun _ : Fin m ↦ rademacherMeasure).prod
      (Measure.pi fun _ : Fin m ↦ rademacherMeasure)).map
      (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ fun r : Fin m ↦ p.1 r * p.2 r) =
      Measure.pi fun _ : Fin m ↦ rademacherMeasure
  | 0 => by
      symm
      refine Measure.pi_eq (α := fun _ : Fin 0 ↦ ℝ) (μ := fun _ : Fin 0 ↦ rademacherMeasure)
        fun s _ ↦ ?_
      have hpre :
          (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) ↦ fun r : Fin 0 ↦ p.1 r * p.2 r) ⁻¹'
            (Set.univ.pi s) = Set.univ := by
        ext p; simp
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi fun i ↦ Fin.elim0 i),
        hpre, measure_univ]
      simp
  | m + 1 => by
      let μ₀ : Measure ℝ := rademacherMeasure
      let μm : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
      let μ₁ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
      have _ : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
      have _ : IsProbabilityMeasure μm := by dsimp [μm]; infer_instance
      have _ : IsProbabilityMeasure μ₁ := by dsimp [μ₁]; infer_instance
      have hsplit : MeasurePreserving
          (fun x : Fin (m + 1) → ℝ ↦ (x 0, Fin.tail x)) μ₁ (μ₀.prod μm) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ rademacherMeasure) 0
      have hswap : MeasurePreserving
          (fun q : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
          ((μ₀.prod μm).prod (μ₀.prod μm)) ((μ₀.prod μ₀).prod (μm.prod μm)) := by
        refine ⟨by fun_prop, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
        rw [Measure.map_apply (by fun_prop) (hA.prod hB)]
        let fA : ℝ × ℝ → ENNReal := A.indicator 1
        let fB : (Fin m → ℝ) × (Fin m → ℝ) → ENNReal := B.indicator 1
        have hfA : Measurable fA := measurable_const.indicator hA
        have hfB : Measurable fB := measurable_const.indicator hB
        have hpre_ind :
            ∀ q : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)),
              Set.indicator
                ((fun q' : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦
                  ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2))) ⁻¹' (A ×ˢ B))
                1 q =
              fA (q.1.1, q.2.1) * fB (q.1.2, q.2.2) := by
          intro q
          dsimp [fA, fB]
          by_cases h1 : (q.1.1, q.2.1) ∈ A <;> by_cases h2 : (q.1.2, q.2.2) ∈ B
          · have h12 : q ∈ ((fun q' : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦
                ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2))) ⁻¹' (A ×ˢ B)) := ⟨h1, h2⟩
            rw [Set.indicator_of_mem h12, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
            simp only [Pi.one_apply, mul_one]
          · have h12 : q ∉ ((fun q' : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦
                ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2))) ⁻¹' (A ×ˢ B)) := fun h ↦ h2 h.2
            rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h2, mul_zero]
          · have h12 : q ∉ ((fun q' : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦
                ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2))) ⁻¹' (A ×ˢ B)) := fun h ↦ h1 h.1
            rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h1, zero_mul]
          · have h12 : q ∉ ((fun q' : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦
                ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2))) ⁻¹' (A ×ˢ B)) := fun h ↦ h1 h.1
            rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h1, zero_mul]
        have hmeas_pre : MeasurableSet
            ((fun q' : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦
              ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2))) ⁻¹' (A ×ˢ B)) :=
          (by fun_prop : Measurable fun q' : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦
            ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2))) (hA.prod hB)
        rw [← lintegral_indicator_one hmeas_pre, lintegral_congr hpre_ind]
        rw [lintegral_prod _ (by fun_prop)]
        have hinner : ∀ q1 : ℝ × (Fin m → ℝ),
            (∫⁻ q2 : ℝ × (Fin m → ℝ), fA (q1.1, q2.1) * fB (q1.2, q2.2) ∂(μ₀.prod μm)) =
            (∫⁻ y0 : ℝ, fA (q1.1, y0) ∂μ₀) * (∫⁻ ym : Fin m → ℝ, fB (q1.2, ym) ∂μm) := by
          intro q1
          rw [lintegral_prod _ (by fun_prop)]
          simp_rw [lintegral_const_mul _ (by fun_prop : Measurable fun ym ↦ fB (q1.2, ym))]
          rw [lintegral_mul_const _ (by fun_prop : Measurable fun y0 ↦ fA (q1.1, y0))]
        simp_rw [hinner]
        rw [lintegral_prod _ (by fun_prop)]
        simp_rw [lintegral_const_mul _ (by fun_prop : Measurable fun xm ↦ ∫⁻ ym, fB (xm, ym) ∂μm)]
        rw [lintegral_mul_const _ (by fun_prop : Measurable fun x0 ↦ ∫⁻ y0, fA (x0, y0) ∂μ₀)]
        congr 1
        · rw [← lintegral_indicator_one hA, lintegral_prod _ hfA.aemeasurable]
        · rw [← lintegral_indicator_one hB, lintegral_prod _ hfB.aemeasurable]
      have hcomb : MeasurePreserving
          (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
            ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2)))
          (μ₁.prod μ₁) ((μ₀.prod μ₀).prod (μm.prod μm)) :=
        hswap.comp (hsplit.prod hsplit)
      symm
      refine Measure.pi_eq (α := fun _ : Fin (m + 1) ↦ ℝ)
        (μ := fun _ : Fin (m + 1) ↦ rademacherMeasure) fun s hs ↦ ?_
      have hpre :
          (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ fun r : Fin (m + 1) ↦ p.1 r * p.2 r) ⁻¹'
            (Set.univ.pi s) =
          (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
            ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2))) ⁻¹'
            (((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' s 0) ×ˢ
              ((fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ fun r : Fin m ↦ q.1 r * q.2 r) ⁻¹'
                (Set.univ.pi (Fin.tail s)))) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          Fin.tail]
        exact ⟨fun h ↦ ⟨h 0, fun r ↦ h r.succ⟩, fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i⟩
      have hmeas_prod : MeasurableSet
          (((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' s 0) ×ˢ
            ((fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ fun r : Fin m ↦ q.1 r * q.2 r) ⁻¹'
              (Set.univ.pi (Fin.tail s)))) :=
        ((by fun_prop : Measurable fun q : ℝ × ℝ ↦ q.1 * q.2) (hs 0)).prod
          ((by fun_prop : Measurable fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
            fun r : Fin m ↦ q.1 r * q.2 r) (MeasurableSet.univ_pi fun r ↦ hs r.succ))
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), hpre,
        ← Measure.map_apply hcomb.measurable hmeas_prod,
        hcomb.map_eq, Measure.prod_prod]
      dsimp [μ₀, μm]
      rw [← Measure.map_apply (by fun_prop) (hs 0), rademacher_prod_map_mul, Fin.prod_univ_succ]
      congr 1
      have hmul_m : Measurable
          (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ fun r : Fin m ↦ q.1 r * q.2 r) := by
        fun_prop
      have htail_meas : MeasurableSet (Set.univ.pi (Fin.tail s)) :=
        MeasurableSet.univ_pi fun r ↦ hs r.succ
      rw [← Measure.map_apply hmul_m htail_meas,
        rademacher_pi_prod_mul_law m, Measure.pi_pi]
      rfl

/-- Mean of a Rademacher random variable is `0`. -/
theorem integral_rademacher_id : ∫ s : ℝ, s ∂rademacherMeasure = 0 := by
  have hneg : ∫ s : ℝ, (-s) ∂rademacherMeasure = ∫ s : ℝ, s ∂rademacherMeasure := by
    conv_rhs => rw [← rademacherMeasure_map_neg]
    symm
    exact integral_map (measurable_neg : Measurable fun x : ℝ ↦ -x).aemeasurable
      aestronglyMeasurable_id
  rw [integral_neg] at hneg
  linarith

/-- Second moment of a Rademacher random variable is `1`. -/
theorem integral_rademacher_sq : ∫ s : ℝ, s ^ 2 ∂rademacherMeasure = 1 := by
  have hae : (fun s : ℝ ↦ s ^ 2) =ᵐ[rademacherMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_rademacherMeasure] with s hs
    rcases hs with rfl | rfl <;> norm_num
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Chebyshev tail bound for the bulk Rademacher overlap sum
`∑ r : Fin m, (ζ₁ r * ζ₂ r) * Real.sqrt (a₁ r * a₂ r)` (lines 379–383):
for `0 ≤ a₁ r`, `0 ≤ a₂ r`, and `0 < δ`,
`P({δ ≤ |∑ r, (ζ₁ r * ζ₂ r) * √(a₁ r * a₂ r)|}) ≤ (∑ r, a₁ r * a₂ r) / δ ^ 2`. -/
theorem chebyshev_bulk_rademacher_sum {m : ℕ} (a₁ a₂ : Fin m → ℝ)
    (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r) {δ : ℝ} (hδ : 0 < δ) :
    let μ := (Measure.pi fun _ : Fin m ↦ rademacherMeasure).prod
      (Measure.pi fun _ : Fin m ↦ rademacherMeasure)
    μ.real {p | δ ≤ |∑ r : Fin m, (p.1 r * p.2 r) * Real.sqrt (a₁ r * a₂ r)|} ≤
      (∑ r : Fin m, a₁ r * a₂ r) / δ ^ 2 := by
  intro μ
  have _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let ξ : (Fin m → ℝ) × (Fin m → ℝ) → Fin m → ℝ := fun p r ↦ p.1 r * p.2 r
  have hξ_law : μ.map ξ = Measure.pi fun _ : Fin m ↦ rademacherMeasure :=
    rademacher_pi_prod_mul_law m
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ rademacherMeasure
  have _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hae_z : ∀ᵐ z : Fin m → ℝ ∂ν, ∀ r : Fin m, z r = 1 ∨ z r = -1 := by
    rw [ae_all_iff]
    intro r
    exact (measurePreserving_eval (fun _ : Fin m ↦ rademacherMeasure) r).quasiMeasurePreserving.ae
      ae_rademacherMeasure
  have hae_z_abs : ∀ᵐ z : Fin m → ℝ ∂ν, ∀ r : Fin m, |z r| = 1 :=
    hae_z.mono fun z hz r ↦ by rcases hz r with h | h <;> simp [h]
  let B : (Fin m → ℝ) → ℝ := fun z ↦ ∑ r : Fin m, z r * Real.sqrt (a₁ r * a₂ r)
  have hB_meas : Measurable B := by unfold B; fun_prop
  have hB_int : Integrable (fun z ↦ (B z) ^ 2) ν := by
    refine Integrable.of_bound (by fun_prop)
      ((∑ r : Fin m, Real.sqrt (a₁ r * a₂ r)) ^ 2) ?_
    filter_upwards [hae_z_abs] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (B z)), ← sq_abs (B z)]
    have hle : |B z| ≤ ∑ r : Fin m, Real.sqrt (a₁ r * a₂ r) := by
      calc |∑ r : Fin m, z r * Real.sqrt (a₁ r * a₂ r)|
          ≤ ∑ r : Fin m, |z r * Real.sqrt (a₁ r * a₂ r)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin m, Real.sqrt (a₁ r * a₂ r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [abs_mul, hz r, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hB_sq_int : ∫ z, (B z) ^ 2 ∂ν = ∑ r : Fin m, a₁ r * a₂ r := by
    have hsq_expand : ∀ z : Fin m → ℝ, (B z) ^ 2 =
        ∑ r : Fin m, (z r) ^ 2 * (a₁ r * a₂ r) +
        ∑ r : Fin m, ∑ r' ∈ Finset.univ.erase r,
          (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) := by
      intro z
      dsimp [B]
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsplit_r : ∀ r : Fin m,
          (∑ r' : Fin m, (z r * Real.sqrt (a₁ r * a₂ r)) * (z r' * Real.sqrt (a₁ r' * a₂ r'))) =
          (z r) ^ 2 * (a₁ r * a₂ r) +
            ∑ r' ∈ Finset.univ.erase r,
              (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) := by
        intro r
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        congr 1
        · have hsq_r := Real.mul_self_sqrt (mul_nonneg (ha₁ r) (ha₂ r))
          calc (z r * Real.sqrt (a₁ r * a₂ r)) * (z r * Real.sqrt (a₁ r * a₂ r))
              = (z r) ^ 2 * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r * a₂ r)) := by ring
            _ = (z r) ^ 2 * (a₁ r * a₂ r) := by rw [hsq_r]
        · refine Finset.sum_congr rfl fun r' _ ↦ by ring
      simp_rw [hsplit_r, Finset.sum_add_distrib]
    simp_rw [hsq_expand]
    have hint_term1 : ∀ r : Fin m,
        Integrable (fun z : Fin m → ℝ ↦ (z r) ^ 2 * (a₁ r * a₂ r)) ν := fun r ↦ by
      refine Integrable.of_bound
        (((measurable_pi_apply r).pow_const 2).mul_const _).aestronglyMeasurable
        (a₁ r * a₂ r) ?_
      filter_upwards [hae_z_abs] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_pow (z r) 2, hz r, one_pow, one_mul,
        abs_of_nonneg (mul_nonneg (ha₁ r) (ha₂ r))]
    have hint_term2 : ∀ r r' : Fin m,
        Integrable (fun z : Fin m → ℝ ↦
          (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r'))) ν :=
      fun r r' ↦ by
        refine Integrable.of_bound
          (((measurable_pi_apply r).mul (measurable_pi_apply r')).mul_const _).aestronglyMeasurable
          (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ?_
        filter_upwards [hae_z_abs] with z hz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, hz r, hz r', one_mul, one_mul,
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hdiag_pair :
        Integrable (fun z : Fin m → ℝ ↦ ∑ r : Fin m, (z r) ^ 2 * (a₁ r * a₂ r)) ν ∧
          (∫ z : Fin m → ℝ, ∑ r : Fin m, (z r) ^ 2 * (a₁ r * a₂ r) ∂ν) =
            ∑ r : Fin m, ∫ z : Fin m → ℝ, (z r) ^ 2 * (a₁ r * a₂ r) ∂ν := by
      suffices h : ∀ s : Finset (Fin m),
          Integrable (fun z : Fin m → ℝ ↦ ∑ r ∈ s, (z r) ^ 2 * (a₁ r * a₂ r)) ν ∧
            (∫ z : Fin m → ℝ, ∑ r ∈ s, (z r) ^ 2 * (a₁ r * a₂ r) ∂ν) =
              ∑ r ∈ s, ∫ z : Fin m → ℝ, (z r) ^ 2 * (a₁ r * a₂ r) ∂ν from h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ⟨(hint_term1 a).add ih.1, by rw [integral_add (hint_term1 a) ih.1, ih.2]⟩
    have hoff_inner : ∀ r : Fin m,
        Integrable (fun z : Fin m → ℝ ↦ ∑ r' ∈ Finset.univ.erase r,
          (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r'))) ν ∧
        (∫ z : Fin m → ℝ, ∑ r' ∈ Finset.univ.erase r,
          (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν) =
          ∑ r' ∈ Finset.univ.erase r, ∫ z : Fin m → ℝ,
            (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν := by
      intro r
      suffices h : ∀ s : Finset (Fin m),
          Integrable (fun z : Fin m → ℝ ↦ ∑ r' ∈ s,
            (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r'))) ν ∧
          (∫ z : Fin m → ℝ, ∑ r' ∈ s,
            (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν) =
            ∑ r' ∈ s, ∫ z : Fin m → ℝ,
              (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν from
        h (Finset.univ.erase r)
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ⟨(hint_term2 r a).add ih.1, by rw [integral_add (hint_term2 r a) ih.1, ih.2]⟩
    have hoff_pair :
        Integrable (fun z : Fin m → ℝ ↦ ∑ r : Fin m, ∑ r' ∈ Finset.univ.erase r,
          (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r'))) ν ∧
        (∫ z : Fin m → ℝ, ∑ r : Fin m, ∑ r' ∈ Finset.univ.erase r,
          (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν) =
          ∑ r : Fin m, ∫ z : Fin m → ℝ, ∑ r' ∈ Finset.univ.erase r,
            (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν := by
      suffices h : ∀ s : Finset (Fin m),
          Integrable (fun z : Fin m → ℝ ↦ ∑ r ∈ s, ∑ r' ∈ Finset.univ.erase r,
            (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r'))) ν ∧
          (∫ z : Fin m → ℝ, ∑ r ∈ s, ∑ r' ∈ Finset.univ.erase r,
            (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν) =
            ∑ r ∈ s, ∫ z : Fin m → ℝ, ∑ r' ∈ Finset.univ.erase r,
              (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν from
        h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ⟨(hoff_inner a).1.add ih.1, by rw [integral_add (hoff_inner a).1 ih.1, ih.2]⟩
    rw [integral_add hdiag_pair.1 hoff_pair.1, hdiag_pair.2, hoff_pair.2]
    have hdiag : ∑ r : Fin m, ∫ z : Fin m → ℝ, (z r) ^ 2 * (a₁ r * a₂ r) ∂ν =
        ∑ r : Fin m, a₁ r * a₂ r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_mul_const]
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ rademacherMeasure) r
      have hev : (∫ z : Fin m → ℝ, (z r) ^ 2 ∂ν) = ∫ s : ℝ, s ^ 2 ∂rademacherMeasure := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
      rw [hev, integral_rademacher_sq, one_mul]
    have hoff : ∑ r : Fin m, ∫ z : Fin m → ℝ, ∑ r' ∈ Finset.univ.erase r,
        (z r * z r') * (Real.sqrt (a₁ r * a₂ r) * Real.sqrt (a₁ r' * a₂ r')) ∂ν = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [(hoff_inner r).2]
      refine Finset.sum_eq_zero fun r' hr' ↦ ?_
      have hne : r ≠ r' := (Finset.ne_of_mem_erase hr').symm
      rw [integral_mul_const]
      let φ : (Fin m → ℝ) → (Fin m → ℝ) := fun z ↦ Function.update z r (-z r)
      have hφ_meas : Measurable φ := by
        refine measurable_pi_iff.mpr fun i ↦ ?_
        by_cases hi : i = r
        · subst hi; simp only [φ, Function.update_self]; fun_prop
        · simp only [φ, Function.update_of_ne hi]; fun_prop
      have hφ_mp : MeasurePreserving φ ν ν := by
        refine ⟨hφ_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
        rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hs)]
        have hpre_φ : φ ⁻¹' (Set.univ.pi s) =
            Set.univ.pi (Function.update s r ((fun x : ℝ ↦ -x) ⁻¹' s r)) := by
          ext z
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, φ]
          constructor
          · intro h i
            by_cases hi : i = r
            · subst hi; simpa using h i
            · simpa [Function.update_of_ne hi] using h i
          · intro h i
            by_cases hi : i = r
            · subst hi; simpa using h i
            · simpa [Function.update_of_ne hi] using h i
        rw [hpre_φ, Measure.pi_pi]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i = r
        · subst hi
          simp only [Function.update_self]
          rw [← Measure.map_apply measurable_neg (hs i), rademacherMeasure_map_neg]
        · simp [Function.update_of_ne hi]
      have hflip_int :
          (∫ z : Fin m → ℝ, z r * z r' ∂ν) = ∫ z : Fin m → ℝ, -(z r * z r') ∂ν := by
        calc (∫ z : Fin m → ℝ, z r * z r' ∂ν)
            = ∫ z : Fin m → ℝ, φ z r * φ z r' ∂ν := by
              conv_lhs => rw [← hφ_mp.map_eq]
              rw [integral_map hφ_mp.measurable.aemeasurable (by fun_prop)]
          _ = ∫ z : Fin m → ℝ, -(z r * z r') ∂ν := by
              refine integral_congr_ae (.of_forall fun z ↦ ?_)
              simp [φ, Function.update_of_ne hne.symm]
      rw [integral_neg] at hflip_int
      have hzero : (∫ z : Fin m → ℝ, z r * z r' ∂ν) = 0 := by linarith
      rw [hzero, zero_mul]
    linarith
  have hset_eq : {p : (Fin m → ℝ) × (Fin m → ℝ) | δ ≤ |∑ r : Fin m, (p.1 r * p.2 r) *
      Real.sqrt (a₁ r * a₂ r)|} = ξ ⁻¹' {z : Fin m → ℝ | δ ^ 2 ≤ (B z) ^ 2} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, ξ]
    constructor
    · intro h
      have h1 := pow_le_pow_left₀ hδ.le h 2
      rwa [sq_abs] at h1
    · intro h
      rw [← sq_abs, abs_of_pos hδ] at h
      by_contra hlt
      push Not at hlt
      have h1 := pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
      rw [sq_abs] at h1
      linarith
  rw [Measure.real, hset_eq, ← Measure.map_apply (by unfold ξ; fun_prop)
    (measurableSet_le measurable_const (hB_meas.pow_const 2)), hξ_law, ← Measure.real]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hB_int (δ ^ 2)
  rw [hB_sq_int] at hmarkov
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith)


end RademacherBulkVariance

section TwoReplicaFactorization

/-- Log-weight on `Dirichlet(1, 1/2, ..., 1/2)` obtained by integrating out the spike split
`u ~ Beta(1/2, 1/2)` and Rademacher signs `ζ`. -/
def spikeDirichletLogWeight {m : ℕ} (lam : Fin (m + 2) → ℝ) (c β : ℝ)
    (d : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  β * spikeBlockDiagEnergy lam d +
    Real.log (∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂(betaMeasure (1 / 2) (1 / 2)))

/-- `spikeDirichletLogWeight lam c β` is measurable. -/
theorem measurable_spikeDirichletLogWeight {m : ℕ} (lam : Fin (m + 2) → ℝ) (c β : ℝ) :
    Measurable (spikeDirichletLogWeight lam c β) := by
  unfold spikeDirichletLogWeight
  simp_rw [spikeBlockDiagEnergy_def]
  have h1 : Measurable (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦
      β * (((m + 2 : ℝ) / 2) *
        (lam ⟨0, by omega⟩ * d 0 + ∑ r : Fin m, lam ⟨r.val + 2, by omega⟩ * d r.succ))) := by
    refine measurable_const.mul (measurable_const.mul (Measurable.add ?_ ?_))
    · exact measurable_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable)
    · refine Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) r.succ).continuous.measurable
  have h2 : Measurable (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂(betaMeasure (1 / 2) (1 / 2))) := by
    have _ : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
      isProbabilityMeasureBeta (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)
    have hm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦
        Real.exp (-(c * β / 2) * (p.1 0 * p.2))) := by
      refine (Real.measurable_exp.comp
        (measurable_const.mul (Measurable.mul ?_ measurable_snd))).stronglyMeasurable
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
        measurable_fst
    exact hm.integral_prod_right'.measurable
  exact h1.add (Real.measurable_log.comp h2)

/-- Tilted `Dirichlet(1, 1/2, ..., 1/2)` marginal law of the block weights `d` under
`diagGibbsMeasure lam β`. -/
def spikeDirichletGibbs {m : ℕ} (lam : Fin (m + 2) → ℝ) (c β : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))).tilted
    (spikeDirichletLogWeight lam c β)

/-- Unfolding identity for `spikeDirichletGibbs`. -/
theorem spikeDirichletGibbs_def {m : ℕ} (lam : Fin (m + 2) → ℝ) (c β : ℝ) :
    spikeDirichletGibbs lam c β =
      (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))).tilted
        (spikeDirichletLogWeight lam c β) := rfl

private theorem integrable_exp_neg_betaHalf_mul (a : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (-a * u)) (betaMeasure (1 / 2) (1 / 2)) := by
  let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  refine Integrable.of_bound (by fun_prop) (Real.exp (|a|)) ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc -a * u ≤ |-a * u| := le_abs_self _
    _ = |a| * u := by rw [abs_mul, abs_neg, abs_of_pos hu.1]
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg _)
    _ = |a| := mul_one _

private theorem integrable_exp_spikeDirichletLogWeight {m : ℕ}
    (lam : Fin (m + 2) → ℝ) (c β : ℝ) :
    Integrable (fun d ↦ Real.exp (spikeDirichletLogWeight lam c β d))
      (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))) := by
  let μd : Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
    dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))
  let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure μd := isProbabilityMeasure_dirichletMeasure fun l ↦
    Fin.cases zero_lt_one (fun _ ↦ by norm_num) l
  have hae_d : ∀ᵐ d ∂μd, (∀ l : Fin (m + 1), 0 ≤ d l) ∧ ∑ l : Fin (m + 1), d l = 1 :=
    (ae_pos_dirichletMeasure.mono fun _ hd l ↦ (hd l).le).and ae_sum_eq_one_dirichletMeasure
  let B : ℝ :=
    Real.exp (|β| * ((m + 2 : ℝ) / 2) * ∑ i : Fin (m + 2), |lam i| + |c * β / 2|)
  refine Integrable.of_bound
    (Real.measurable_exp.comp
      (measurable_spikeDirichletLogWeight lam c β)).aestronglyMeasurable B ?_
  filter_upwards [hae_d] with d ⟨hd_nonneg, hd_sum⟩
  have hd_le1 : ∀ l : Fin (m + 1), d l ≤ 1 := fun l ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ hd_nonneg j) (Finset.mem_univ l)
    linarith
  have hZ_u_pos : 0 < ∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu := by
    have heq : (fun u : ℝ ↦ Real.exp (-(c * β / 2) * (d 0 * u))) =
        fun u : ℝ ↦ Real.exp (-(c * β / 2 * d 0) * u) := by
      funext u; ring_nf
    rw [heq]
    exact integral_exp_pos (integrable_exp_neg_betaHalf_mul _)
  have hZ_u_le : ∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu ≤ Real.exp (|c * β / 2|) := by
    calc ∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu
        ≤ ∫ _ : ℝ, Real.exp (|c * β / 2|) ∂μu := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · refine Integrable.of_bound (by fun_prop) (Real.exp (|c * β / 2|)) ?_
            filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
            calc -(c * β / 2) * (d 0 * u) ≤ |-(c * β / 2) * (d 0 * u)| := le_abs_self _
              _ = |c * β / 2| * (d 0 * u) := by
                  rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (hd_nonneg 0) hu.1.le)]
              _ ≤ |c * β / 2| * 1 :=
                  mul_le_mul_of_nonneg_left
                    (by nlinarith [hd_nonneg 0, hd_le1 0, hu.1, hu.2]) (abs_nonneg _)
              _ = |c * β / 2| := mul_one _
          · filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
            rw [Real.exp_le_exp]
            calc -(c * β / 2) * (d 0 * u) ≤ |-(c * β / 2) * (d 0 * u)| := le_abs_self _
              _ = |c * β / 2| * (d 0 * u) := by
                  rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (hd_nonneg 0) hu.1.le)]
              _ ≤ |c * β / 2| * 1 :=
                  mul_le_mul_of_nonneg_left
                    (by nlinarith [hd_nonneg 0, hd_le1 0, hu.1, hu.2]) (abs_nonneg _)
              _ = |c * β / 2| := mul_one _
      _ = Real.exp (|c * β / 2|) := by simp
  have henergy_le : β * spikeBlockDiagEnergy lam d ≤
      |β| * ((m + 2 : ℝ) / 2) * ∑ i : Fin (m + 2), |lam i| := by
    rw [spikeBlockDiagEnergy_def]
    calc β * (((m + 2 : ℝ) / 2) *
            (lam ⟨0, by omega⟩ * d 0 + ∑ r : Fin m, lam ⟨r.val + 2, by omega⟩ * d r.succ))
        ≤ |β * (((m + 2 : ℝ) / 2) *
            (lam ⟨0, by omega⟩ * d 0 + ∑ r : Fin m, lam ⟨r.val + 2, by omega⟩ * d r.succ))| :=
          le_abs_self _
      _ = |β| * ((m + 2 : ℝ) / 2) *
            |lam ⟨0, by omega⟩ * d 0 + ∑ r : Fin m, lam ⟨r.val + 2, by omega⟩ * d r.succ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((m + 2 : ℝ) / 2))]
          ring
      _ ≤ |β| * ((m + 2 : ℝ) / 2) *
            (|lam ⟨0, by omega⟩| * d 0 + ∑ r : Fin m, |lam ⟨r.val + 2, by omega⟩| * d r.succ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |lam ⟨0, by omega⟩ * d 0 + ∑ r : Fin m, lam ⟨r.val + 2, by omega⟩ * d r.succ|
              ≤ |lam ⟨0, by omega⟩ * d 0| +
                  |∑ r : Fin m, lam ⟨r.val + 2, by omega⟩ * d r.succ| :=
                abs_add_le _ _
            _ ≤ |lam ⟨0, by omega⟩| * d 0 +
                  ∑ r : Fin m, |lam ⟨r.val + 2, by omega⟩ * d r.succ| := by
                rw [abs_mul, abs_of_nonneg (hd_nonneg 0)]
                exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
            _ = |lam ⟨0, by omega⟩| * d 0 +
                  ∑ r : Fin m, |lam ⟨r.val + 2, by omega⟩| * d r.succ := by
                congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (hd_nonneg _)]
      _ ≤ |β| * ((m + 2 : ℝ) / 2) *
            (|lam ⟨0, by omega⟩| + ∑ r : Fin m, |lam ⟨r.val + 2, by omega⟩|) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add ?_ (Finset.sum_le_sum fun r _ ↦ ?_)) (by positivity)
          · exact mul_le_of_le_one_right (abs_nonneg _) (hd_le1 0)
          · exact mul_le_of_le_one_right (abs_nonneg _) (hd_le1 r.succ)
      _ ≤ |β| * ((m + 2 : ℝ) / 2) * ∑ i : Fin (m + 2), |lam i| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
          have hr : ∀ r : Fin m, r.succ.succ = ⟨r.val + 2, by omega⟩ := fun r ↦ rfl
          simp_rw [h0, hr]
          linarith [abs_nonneg (lam (Fin.succ 0))]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  unfold spikeDirichletLogWeight
  rw [Real.exp_add, Real.exp_log hZ_u_pos]
  calc Real.exp (β * spikeBlockDiagEnergy lam d) *
        (∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu)
      ≤ Real.exp (|β| * ((m + 2 : ℝ) / 2) * ∑ i : Fin (m + 2), |lam i|) *
          Real.exp (|c * β / 2|) :=
        mul_le_mul (Real.exp_le_exp.mpr henergy_le) hZ_u_le hZ_u_pos.le (Real.exp_pos _).le
    _ = B := (Real.exp_add _ _).symm

/-- `spikeDirichletGibbs lam c β` is a probability measure. -/
instance isProbabilityMeasure_spikeDirichletGibbs {m : ℕ} (lam : Fin (m + 2) → ℝ) (c β : ℝ) :
    IsProbabilityMeasure (spikeDirichletGibbs lam c β) := by
  have _ : IsProbabilityMeasure
      (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))) :=
    isProbabilityMeasure_dirichletMeasure fun l ↦ Fin.cases zero_lt_one (fun _ ↦ by norm_num) l
  exact isProbabilityMeasure_tilted (integrable_exp_spikeDirichletLogWeight lam c β)

/-- Single-replica expectation under `diagGibbsMeasure lam β` expressed as an expectation under
`spikeDirichletGibbs lam c β`. -/
theorem integral_diagGibbs_eq_spikeDirichletGibbs {m : ℕ} {J c β : ℝ}
    {lam : Fin (m + 2) → ℝ}
    (hlam0 : lam ⟨0, by omega⟩ = J + J⁻¹)
    (hlam1 : lam ⟨1, by omega⟩ = J + J⁻¹ - c / ((m + 2 : ℕ) : ℝ))
    {ψ : (Fin (m + 2) → ℝ) → ℝ}
    (hψ_meas : Measurable ψ) (C : ℝ) (hψ_bdd : ∀ x, |ψ x| ≤ C) :
    let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
    let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
    ∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        ψ (fun i ↦ σ.val.ofLp i) ∂(diagGibbsMeasure lam β) =
      ∫ d, (∫ u, ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ
        ∂(μu.tilted (fun u ↦ -(c * β / 2) * (d 0 * u)))) ∂(spikeDirichletGibbs lam c β) := by
  intro μu μζ
  let μd : Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
    dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin (m + 2))) := inferInstance
  have _ : IsProbabilityMeasure (diagGibbsMeasure lam β) :=
    isProbabilityMeasure_diagGibbsMeasure (by omega) lam β
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure μd := isProbabilityMeasure_dirichletMeasure fun l ↦
    Fin.cases zero_lt_one (fun _ ↦ by norm_num) l
  have _ : IsProbabilityMeasure μζ := by dsimp [μζ]; infer_instance
  have hZ_pos : 0 < diagPartitionFun lam β := diagPartitionFun_pos (by omega) lam β
  have hZ_u_pos : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
      0 < ∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu := by
    intro d
    have heq : (fun u : ℝ ↦ Real.exp (-(c * β / 2) * (d 0 * u))) =
        fun u : ℝ ↦ Real.exp (-(c * β / 2 * d 0) * u) := by
      funext u; ring_nf
    rw [heq]
    exact integral_exp_pos (integrable_exp_neg_betaHalf_mul _)
  have hexp_w : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
      Real.exp (spikeDirichletLogWeight lam c β d) =
        Real.exp (β * spikeBlockDiagEnergy lam d) *
          (∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu) := by
    intro d
    unfold spikeDirichletLogWeight
    rw [Real.exp_add, Real.exp_log (hZ_u_pos d)]
  have hZ_eq : ∫ d, Real.exp (spikeDirichletLogWeight lam c β d) ∂μd = diagPartitionFun lam β := by
    have _ : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
        IsProbabilityMeasure ((betaMeasure (1 / 2) (1 / 2)).tilted
          (fun u ↦ -(c * β / 2) * (d 0 * u))) := by
      intro d
      refine isProbabilityMeasure_tilted ?_
      convert integrable_exp_neg_betaHalf_mul (c * β / 2 * d 0) using 2
      dsimp only
      ring
    have h1 := integral_diagGibbs_eq_sphereRadFactor (β := β) hlam0 hlam1
      (ψ := fun _ ↦ (1 : ℝ)) measurable_const 1 (fun _ ↦ by norm_num)
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h1' : (∫ d, Real.exp (spikeDirichletLogWeight lam c β d) ∂μd) /
        diagPartitionFun lam β = 1 := by
      simpa only [hexp_w, mul_one] using h1.symm
    exact ((div_eq_iff hZ_pos.ne').mp h1').trans (one_mul _)
  let F_inner : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun d ↦
    ∫ u, ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ
      ∂(μu.tilted (fun u ↦ -(c * β / 2) * (d 0 * u)))
  have hF_bdd : ∀ d, |F_inner d| ≤ max C 0 := by
    intro d
    let νu : Measure ℝ := μu.tilted (fun u ↦ -(c * β / 2) * (d 0 * u))
    have hnu_prob : IsProbabilityMeasure νu := by
      refine isProbabilityMeasure_tilted ?_
      convert integrable_exp_neg_betaHalf_mul (c * β / 2 * d 0) using 2
      dsimp only
      ring
    have hinner_bdd : ∀ u : ℝ, |∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ| ≤ max C 0 := by
      intro u
      have hζ_int : Integrable (fun ζ : Fin (m + 2) → ℝ ↦ ψ (sphereOfRadBetaDir (ζ, u, d))) μζ :=
        Integrable.of_bound
          ((hψ_meas.comp (measurable_sphereOfRadBetaDir.comp
            (measurable_id.prodMk
              (measurable_const.prodMk measurable_const)))).aestronglyMeasurable)
          (max C 0) (ae_of_all _ fun ζ ↦ (hψ_bdd _).trans (le_max_left _ _))
      calc |∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ|
          ≤ ∫ ζ, |ψ (sphereOfRadBetaDir (ζ, u, d))| ∂μζ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin (m + 2) → ℝ, max C 0 ∂μζ :=
            integral_mono hζ_int.abs (integrable_const _)
              (fun ζ ↦ (hψ_bdd _).trans (le_max_left _ _))
        _ = max C 0 := by simp
    have hu_meas : Measurable (fun u : ℝ ↦ ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) :=
      ((hψ_meas.comp (measurable_sphereOfRadBetaDir.comp
        (measurable_fst.prodMk
          (measurable_snd.prodMk
            measurable_const)))).stronglyMeasurable.integral_prod_left').measurable
    have hu_int : Integrable (fun u : ℝ ↦ ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) νu :=
      Integrable.of_bound hu_meas.aestronglyMeasurable (max C 0) (ae_of_all _ hinner_bdd)
    calc |F_inner d|
        ≤ ∫ u, |∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ| ∂νu := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, max C 0 ∂νu := integral_mono hu_int.abs (integrable_const _) hinner_bdd
      _ = max C 0 := by simp
  have hF_meas : Measurable F_inner := by
    unfold F_inner
    have hrew_tilt : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
        (∫ u, ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ
          ∂(μu.tilted (fun u ↦ -(c * β / 2) * (d 0 * u)))) =
        (∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) *
          ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ ∂μu) /
        (∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu) := by
      intro d
      refine integral_tilted_eq μu (by fun_prop) ?_
      have hint_e : Integrable (fun u : ℝ ↦ Real.exp (-(c * β / 2) * (d 0 * u))) μu := by
        have heq : (fun u : ℝ ↦ Real.exp (-(c * β / 2) * (d 0 * u))) =
            fun u : ℝ ↦ Real.exp (-(c * β / 2 * d 0) * u) := by
          funext u; ring_nf
        rw [heq]
        exact integrable_exp_neg_betaHalf_mul _
      have hm_int : Measurable (fun u : ℝ ↦ ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) :=
        ((hψ_meas.comp (measurable_sphereOfRadBetaDir.comp
          (measurable_fst.prodMk
            (measurable_snd.prodMk
              measurable_const)))).stronglyMeasurable.integral_prod_left').measurable
      refine (hint_e.bdd_mul (c := max C 0) hm_int.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
      rw [Real.norm_eq_abs]
      have hζ_int : Integrable (fun ζ : Fin (m + 2) → ℝ ↦ ψ (sphereOfRadBetaDir (ζ, u, d))) μζ :=
        Integrable.of_bound
          ((hψ_meas.comp (measurable_sphereOfRadBetaDir.comp
            (measurable_id.prodMk
              (measurable_const.prodMk measurable_const)))).aestronglyMeasurable)
          (max C 0) (ae_of_all _ fun ζ ↦ (hψ_bdd _).trans (le_max_left _ _))
      calc |∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ|
          ≤ ∫ ζ, |ψ (sphereOfRadBetaDir (ζ, u, d))| ∂μζ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin (m + 2) → ℝ, max C 0 ∂μζ :=
            integral_mono hζ_int.abs (integrable_const _)
              (fun ζ ↦ (hψ_bdd _).trans (le_max_left _ _))
        _ = max C 0 := by simp
    simp_rw [hrew_tilt]
    have hm_num : Measurable (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) *
          ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ ∂μu) := by
      have hm_inner : Measurable (fun q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦
          Real.exp (-(c * β / 2) * (q.1 0 * q.2)) *
            ∫ ζ, ψ (sphereOfRadBetaDir (ζ, q.2, q.1)) ∂μζ) := by
        refine (Real.measurable_exp.comp (measurable_const.mul (Measurable.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
            measurable_fst)
          measurable_snd))).mul ?_
        have hm3 : Measurable (fun p : (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) × (Fin (m + 2) → ℝ) ↦
            ψ (sphereOfRadBetaDir (p.2, p.1.2, p.1.1))) :=
          hψ_meas.comp (measurable_sphereOfRadBetaDir.comp
            (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_fst))))
        exact hm3.stronglyMeasurable.integral_prod_right'.measurable
      exact hm_inner.stronglyMeasurable.integral_prod_right'.measurable
    have hm_den : Measurable (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu) := by
      have hm_in : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦
          Real.exp (-(c * β / 2) * (q.1 0 * q.2))) :=
        (Real.measurable_exp.comp (measurable_const.mul (Measurable.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
            measurable_fst)
          measurable_snd))).stronglyMeasurable
      exact hm_in.integral_prod_right'.measurable
    exact hm_num.div hm_den
  have hint_tilt :
      Integrable (fun d ↦ Real.exp (spikeDirichletLogWeight lam c β d) * F_inner d) μd :=
    ((integrable_exp_spikeDirichletLogWeight lam c β).bdd_mul (c := max C 0)
      hF_meas.aestronglyMeasurable (ae_of_all _ hF_bdd)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [spikeDirichletGibbs,
    integral_tilted_eq μd (measurable_spikeDirichletLogWeight lam c β) hint_tilt,
    hZ_eq, integral_diagGibbs_eq_sphereRadFactor hlam0 hlam1 hψ_meas C hψ_bdd]
  congr 1
  refine integral_congr_ae (.of_forall fun d ↦ ?_)
  dsimp only
  rw [hexp_w]

/-- Bulk Rademacher overlap sum
`∑ r : Fin m, (ζ₁ (r + 2) * ζ₂ (r + 2)) * √(d₁ (r + 1) * d₂ (r + 1))`. -/
def bulkRademacherOverlap {m : ℕ}
    (d₁ d₂ : EuclideanSpace ℝ (Fin (m + 1))) (ζ₁ ζ₂ : Fin (m + 2) → ℝ) : ℝ :=
  ∑ r : Fin m, (ζ₁ ⟨r.val + 2, by omega⟩ * ζ₂ ⟨r.val + 2, by omega⟩) *
    Real.sqrt (d₁ r.succ * d₂ r.succ)

/-- Unfolding identity for `bulkRademacherOverlap`. -/
theorem bulkRademacherOverlap_def {m : ℕ}
    (d₁ d₂ : EuclideanSpace ℝ (Fin (m + 1))) (ζ₁ ζ₂ : Fin (m + 2) → ℝ) :
    bulkRademacherOverlap d₁ d₂ ζ₁ ζ₂ =
      ∑ r : Fin m, (ζ₁ ⟨r.val + 2, by omega⟩ * ζ₂ ⟨r.val + 2, by omega⟩) *
        Real.sqrt (d₁ r.succ * d₂ r.succ) := rfl

/-- Exact two-spike plus bulk decomposition of the inner product on `sphereOfRadBetaDir`
(`\label{eq:rv}`, lines 376–389). -/
theorem inner_sphereOfRadBetaDir_eq {m : ℕ}
    {d₁ d₂ : EuclideanSpace ℝ (Fin (m + 1))} (hd₁ : ∀ l, 0 ≤ d₁ l) (_hd₂ : ∀ l, 0 ≤ d₂ l)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (_hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1)
    (ζ₁ ζ₂ : Fin (m + 2) → ℝ) :
    ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
      WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ =
      Real.sqrt ((d₁ 0 * u₁) * (d₂ 0 * u₂)) * (ζ₁ 1 * ζ₂ 1) +
        Real.sqrt ((d₁ 0 * (1 - u₁)) * (d₂ 0 * (1 - u₂))) * (ζ₁ 0 * ζ₂ 0) +
        bulkRademacherOverlap d₁ d₂ ζ₁ ζ₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : Fin.succ (0 : Fin (m + 1)) = 1 := rfl
  have hr : ∀ r : Fin m, r.succ.succ = ⟨r.val + 2, by omega⟩ := fun r ↦ rfl
  simp_rw [h1, hr, sphereOfRadBetaDir_apply, recombineSpikeDirichlet_zero,
    recombineSpikeDirichlet_one, recombineSpikeDirichlet_add_two]
  have ht0 : (ζ₂ 0 * Real.sqrt ((1 - u₂) * d₂ 0)) * (ζ₁ 0 * Real.sqrt ((1 - u₁) * d₁ 0)) =
      Real.sqrt ((d₁ 0 * (1 - u₁)) * (d₂ 0 * (1 - u₂))) * (ζ₁ 0 * ζ₂ 0) := by
    have hrearr : (ζ₂ 0 * Real.sqrt ((1 - u₂) * d₂ 0)) * (ζ₁ 0 * Real.sqrt ((1 - u₁) * d₁ 0)) =
        (Real.sqrt ((1 - u₁) * d₁ 0) * Real.sqrt ((1 - u₂) * d₂ 0)) * (ζ₁ 0 * ζ₂ 0) := by ring
    have hmul : ((1 - u₁) * d₁ 0) * ((1 - u₂) * d₂ 0) =
        (d₁ 0 * (1 - u₁)) * (d₂ 0 * (1 - u₂)) := by ring
    rw [hrearr, ← Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hu₁.2) (hd₁ 0)), hmul]
  have ht1 : (ζ₂ 1 * Real.sqrt (u₂ * d₂ 0)) * (ζ₁ 1 * Real.sqrt (u₁ * d₁ 0)) =
      Real.sqrt ((d₁ 0 * u₁) * (d₂ 0 * u₂)) * (ζ₁ 1 * ζ₂ 1) := by
    have hrearr : (ζ₂ 1 * Real.sqrt (u₂ * d₂ 0)) * (ζ₁ 1 * Real.sqrt (u₁ * d₁ 0)) =
        (Real.sqrt (u₁ * d₁ 0) * Real.sqrt (u₂ * d₂ 0)) * (ζ₁ 1 * ζ₂ 1) := by ring
    have hmul : (u₁ * d₁ 0) * (u₂ * d₂ 0) = (d₁ 0 * u₁) * (d₂ 0 * u₂) := by ring
    rw [hrearr, ← Real.sqrt_mul (mul_nonneg hu₁.1 (hd₁ 0)), hmul]
  have hbulk_eq :
      (∑ x : Fin m, (ζ₂ ⟨x.val + 2, by omega⟩ * Real.sqrt (d₂ ⟨x.val + 1, by omega⟩)) *
        (ζ₁ ⟨x.val + 2, by omega⟩ * Real.sqrt (d₁ ⟨x.val + 1, by omega⟩))) =
      bulkRademacherOverlap d₁ d₂ ζ₁ ζ₂ := by
    unfold bulkRademacherOverlap
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsucc_eq : (⟨r.val + 1, by omega⟩ : Fin (m + 1)) = r.succ := rfl
    have hrearr :
        (ζ₂ ⟨r.val + 2, by omega⟩ * Real.sqrt (d₂ r.succ)) *
          (ζ₁ ⟨r.val + 2, by omega⟩ * Real.sqrt (d₁ r.succ)) =
        (ζ₁ ⟨r.val + 2, by omega⟩ * ζ₂ ⟨r.val + 2, by omega⟩) *
          (Real.sqrt (d₁ r.succ) * Real.sqrt (d₂ r.succ)) := by ring
    rw [hsucc_eq, hrearr, ← Real.sqrt_mul (hd₁ r.succ)]
  rw [ht0, ht1, hbulk_eq]
  ring

private theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  have hsq : |Real.sqrt x - Real.sqrt y| ^ 2 ≤ |x - y| := by
    rw [sq_abs]
    have hdiff : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
      have h2 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy
      linarith [show (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) =
        Real.sqrt x * Real.sqrt x - Real.sqrt y * Real.sqrt y by ring]
    have hsum_ge : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt x + Real.sqrt y := by
      rw [abs_le]
      exact ⟨by linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y],
        by linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]⟩
    calc (Real.sqrt x - Real.sqrt y) ^ 2
        = |Real.sqrt x - Real.sqrt y| * |Real.sqrt x - Real.sqrt y| := by rw [← sq_abs, sq]
      _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |(Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
      _ = |x - y| := by rw [hdiff]
  calc |Real.sqrt x - Real.sqrt y|
      = Real.sqrt (|Real.sqrt x - Real.sqrt y| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt |x - y| := Real.sqrt_le_sqrt hsq

/-- Stability bound comparing the two-spike overlap at `(d₁ 0, d₂ 0)` with `limitingOverlapRV r₀`
at `(r₀ * u₁, r₀ * u₂)`. -/
theorem abs_spike_overlap_sub_limitingOverlapRV_le {r₀ d₁0 d₂0 u₁ u₂ ζ₁_1 ζ₂_1 ζ₁_0 ζ₂_0 : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1) (hd₁0 : d₁0 ∈ Set.Icc (0 : ℝ) 1)
    (hd₂0 : d₂0 ∈ Set.Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hζ1 : |ζ₁_1 * ζ₂_1| ≤ 1) (hζ0 : |ζ₁_0 * ζ₂_0| ≤ 1) :
    |(Real.sqrt ((d₁0 * u₁) * (d₂0 * u₂)) * (ζ₁_1 * ζ₂_1) +
        Real.sqrt ((d₁0 * (1 - u₁)) * (d₂0 * (1 - u₂))) * (ζ₁_0 * ζ₂_0)) -
      limitingOverlapRV r₀ ((ζ₁_1 * ζ₂_1, ζ₁_0 * ζ₂_0), (r₀ * u₁, r₀ * u₂))| ≤
      2 * Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) := by
  have hs₁ : r₀ * u₁ ∈ Set.Icc (0 : ℝ) r₀ :=
    ⟨mul_nonneg hr₀.1 hu₁.1, mul_le_of_le_one_right hr₀.1 hu₁.2⟩
  have hs₂ : r₀ * u₂ ∈ Set.Icc (0 : ℝ) r₀ :=
    ⟨mul_nonneg hr₀.1 hu₂.1, mul_le_of_le_one_right hr₀.1 hu₂.2⟩
  rw [limitingOverlapRV_eq_of_mem_Icc hs₁ hs₂]
  have hprod_diff : |d₁0 * d₂0 - r₀ * r₀| ≤ |d₁0 - r₀| + |d₂0 - r₀| := by
    have hid : d₁0 * d₂0 - r₀ * r₀ = (d₁0 - r₀) * d₂0 + r₀ * (d₂0 - r₀) := by ring
    rw [hid]
    calc |(d₁0 - r₀) * d₂0 + r₀ * (d₂0 - r₀)|
        ≤ |(d₁0 - r₀) * d₂0| + |r₀ * (d₂0 - r₀)| := abs_add_le _ _
      _ = |d₁0 - r₀| * d₂0 + r₀ * |d₂0 - r₀| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hd₂0.1, abs_of_nonneg hr₀.1]
      _ ≤ |d₁0 - r₀| * 1 + 1 * |d₂0 - r₀| :=
          add_le_add (mul_le_mul_of_nonneg_left hd₂0.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hr₀.2 (abs_nonneg _))
      _ = |d₁0 - r₀| + |d₂0 - r₀| := by ring
  have hsq_bound : |Real.sqrt (d₁0 * d₂0) - Real.sqrt (r₀ * r₀)| ≤
      Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) :=
    (abs_sqrt_sub_sqrt_le (mul_nonneg hd₁0.1 hd₂0.1) (mul_nonneg hr₀.1 hr₀.1)).trans
      (Real.sqrt_le_sqrt hprod_diff)
  have hu12 : Real.sqrt (u₁ * u₂) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((mul_le_mul hu₁.2 hu₂.2 hu₂.1 zero_le_one).trans_eq (mul_one 1))
  have hu12' : Real.sqrt ((1 - u₁) * (1 - u₂)) ≤ 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    have h1b : 1 - u₁ ≤ 1 := by linarith [hu₁.1]
    have h2a : 0 ≤ 1 - u₂ := sub_nonneg.mpr hu₂.2
    have h2b : 1 - u₂ ≤ 1 := by linarith [hu₂.1]
    exact Real.sqrt_le_sqrt ((mul_le_mul h1b h2b h2a zero_le_one).trans_eq (mul_one 1))
  have h1 : |Real.sqrt ((d₁0 * u₁) * (d₂0 * u₂)) * (ζ₁_1 * ζ₂_1) -
      Real.sqrt ((r₀ * u₁) * (r₀ * u₂)) * (ζ₁_1 * ζ₂_1)| ≤
      Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) := by
    have heq1 : (d₁0 * u₁) * (d₂0 * u₂) = (d₁0 * d₂0) * (u₁ * u₂) := by ring
    have heq2 : (r₀ * u₁) * (r₀ * u₂) = (r₀ * r₀) * (u₁ * u₂) := by ring
    rw [heq1, heq2, Real.sqrt_mul (mul_nonneg hd₁0.1 hd₂0.1),
      Real.sqrt_mul (mul_nonneg hr₀.1 hr₀.1), ← sub_mul, ← sub_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |Real.sqrt (d₁0 * d₂0) - Real.sqrt (r₀ * r₀)| * Real.sqrt (u₁ * u₂) * |ζ₁_1 * ζ₂_1|
        ≤ Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) * 1 * 1 :=
          mul_le_mul (mul_le_mul hsq_bound hu12 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            hζ1 (abs_nonneg _) (by positivity)
      _ = Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) := by ring
  have h2 : |Real.sqrt ((d₁0 * (1 - u₁)) * (d₂0 * (1 - u₂))) * (ζ₁_0 * ζ₂_0) -
      Real.sqrt ((r₀ - r₀ * u₁) * (r₀ - r₀ * u₂)) * (ζ₁_0 * ζ₂_0)| ≤
      Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) := by
    have heq1 : (d₁0 * (1 - u₁)) * (d₂0 * (1 - u₂)) =
        (d₁0 * d₂0) * ((1 - u₁) * (1 - u₂)) := by ring
    have heq2 : (r₀ - r₀ * u₁) * (r₀ - r₀ * u₂) =
        (r₀ * r₀) * ((1 - u₁) * (1 - u₂)) := by ring
    rw [heq1, heq2, Real.sqrt_mul (mul_nonneg hd₁0.1 hd₂0.1),
      Real.sqrt_mul (mul_nonneg hr₀.1 hr₀.1), ← sub_mul, ← sub_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |Real.sqrt (d₁0 * d₂0) - Real.sqrt (r₀ * r₀)| *
            Real.sqrt ((1 - u₁) * (1 - u₂)) * |ζ₁_0 * ζ₂_0|
        ≤ Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) * 1 * 1 :=
          mul_le_mul (mul_le_mul hsq_bound hu12' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            hζ0 (abs_nonneg _) (by positivity)
      _ = Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) := by ring
  have htri :
      (Real.sqrt ((d₁0 * u₁) * (d₂0 * u₂)) * (ζ₁_1 * ζ₂_1) +
        Real.sqrt ((d₁0 * (1 - u₁)) * (d₂0 * (1 - u₂))) * (ζ₁_0 * ζ₂_0)) -
      (Real.sqrt ((r₀ * u₁) * (r₀ * u₂)) * (ζ₁_1 * ζ₂_1) +
        Real.sqrt ((r₀ - r₀ * u₁) * (r₀ - r₀ * u₂)) * (ζ₁_0 * ζ₂_0)) =
      (Real.sqrt ((d₁0 * u₁) * (d₂0 * u₂)) * (ζ₁_1 * ζ₂_1) -
        Real.sqrt ((r₀ * u₁) * (r₀ * u₂)) * (ζ₁_1 * ζ₂_1)) +
      (Real.sqrt ((d₁0 * (1 - u₁)) * (d₂0 * (1 - u₂))) * (ζ₁_0 * ζ₂_0) -
        Real.sqrt ((r₀ - r₀ * u₁) * (r₀ - r₀ * u₂)) * (ζ₁_0 * ζ₂_0)) := by ring
  rw [htri]
  calc |(Real.sqrt ((d₁0 * u₁) * (d₂0 * u₂)) * (ζ₁_1 * ζ₂_1) -
          Real.sqrt ((r₀ * u₁) * (r₀ * u₂)) * (ζ₁_1 * ζ₂_1)) +
        (Real.sqrt ((d₁0 * (1 - u₁)) * (d₂0 * (1 - u₂))) * (ζ₁_0 * ζ₂_0) -
          Real.sqrt ((r₀ - r₀ * u₁) * (r₀ - r₀ * u₂)) * (ζ₁_0 * ζ₂_0))|
      ≤ |Real.sqrt ((d₁0 * u₁) * (d₂0 * u₂)) * (ζ₁_1 * ζ₂_1) -
          Real.sqrt ((r₀ * u₁) * (r₀ * u₂)) * (ζ₁_1 * ζ₂_1)| +
        |Real.sqrt ((d₁0 * (1 - u₁)) * (d₂0 * (1 - u₂))) * (ζ₁_0 * ζ₂_0) -
          Real.sqrt ((r₀ - r₀ * u₁) * (r₀ - r₀ * u₂)) * (ζ₁_0 * ζ₂_0)| := abs_add_le _ _
    _ ≤ Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) + Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) :=
        add_le_add h1 h2
    _ = 2 * Real.sqrt (|d₁0 - r₀| + |d₂0 - r₀|) := by ring

/-- Perturbation bound comparing expectations under `betaMeasure (1 / 2) (1 / 2)` tilted by
`-a * (d₀ * u)` versus `-a * (r₀ * u)`. -/
theorem abs_tiltedBeta_integral_sub_le {a r₀ d₀ epsTilde M : ℝ}
    (heps : 0 ≤ epsTilde) (hd₀ : |d₀ - r₀| ≤ epsTilde) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ u, |g u| ≤ M) :
    let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
    |(∫ u, g u ∂(μu.tilted (fun u ↦ -a * (d₀ * u)))) -
      (∫ u, g u ∂(μu.tilted (fun u ↦ -a * (r₀ * u))))| ≤
      2 * M * (Real.exp (2 * |a| * epsTilde) - 1) := by
  intro μu
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  let h : ℝ → ℝ := fun u ↦ g u + M
  have hh_nonneg : ∀ u, 0 ≤ h u := fun u ↦ by linarith [(abs_le.mp (hg_bdd u)).1]
  have hh_le : ∀ u, h u ≤ 2 * M := fun u ↦ by linarith [(abs_le.mp (hg_bdd u)).2]
  have hint_e : ∀ t : ℝ, Integrable (fun u : ℝ ↦ Real.exp (-a * (t * u))) μu := by
    intro t
    refine Integrable.of_bound (by fun_prop) (Real.exp (|a * t|)) ?_
    filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc -a * (t * u) ≤ |-(a * t) * u| := by
          rw [show -a * (t * u) = -(a * t) * u by ring]; exact le_abs_self _
      _ = |a * t| * u := by rw [abs_mul, abs_neg, abs_of_pos hu.1]
      _ ≤ |a * t| * 1 := mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg _)
      _ = |a * t| := mul_one _
  have hint_h : ∀ t : ℝ, Integrable (fun u : ℝ ↦ Real.exp (-a * (t * u)) * h u) μu := fun t ↦
    ((hint_e t).bdd_mul (c := 2 * M) (hg_meas.add measurable_const).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]
        have h1 : 0 ≤ (g + fun _ : ℝ ↦ M) u := hh_nonneg u
        have h2 : (g + fun _ : ℝ ↦ M) u ≤ 2 * M := hh_le u
        exact abs_le.mpr ⟨by linarith, h2⟩)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hZ_pos : ∀ t : ℝ, 0 < ∫ u, Real.exp (-a * (t * u)) ∂μu := fun t ↦ integral_exp_pos (hint_e t)
  have hexp_ratio : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (-|a| * epsTilde) * Real.exp (-a * (r₀ * u)) ≤ Real.exp (-a * (d₀ * u)) ∧
      Real.exp (-a * (d₀ * u)) ≤ Real.exp (|a| * epsTilde) * Real.exp (-a * (r₀ * u)) := by
    intro u hu
    have hdiff : |-a * (d₀ * u) - (-a * (r₀ * u))| ≤ |a| * epsTilde := by
      have hid : -a * (d₀ * u) - (-a * (r₀ * u)) = -a * (d₀ - r₀) * u := by ring
      rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos hu.1]
      calc |a| * |d₀ - r₀| * u
          ≤ |a| * epsTilde * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd₀ (abs_nonneg _))
              hu.2.le hu.1.le (by positivity)
        _ = |a| * epsTilde := mul_one _
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdiff).1])
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdiff).2])
  have hnum_bounds :
      Real.exp (-|a| * epsTilde) * (∫ u, Real.exp (-a * (r₀ * u)) * h u ∂μu) ≤
        (∫ u, Real.exp (-a * (d₀ * u)) * h u ∂μu) ∧
      (∫ u, Real.exp (-a * (d₀ * u)) * h u ∂μu) ≤
        Real.exp (|a| * epsTilde) * (∫ u, Real.exp (-a * (r₀ * u)) * h u ∂μu) := by
    refine ⟨?_, ?_⟩
    · rw [← integral_const_mul]
      refine integral_mono_ae ((hint_h r₀).const_mul _) (hint_h d₀) ?_
      filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
      have h1 := mul_le_mul_of_nonneg_right (hexp_ratio u hu).1 (hh_nonneg u)
      linarith [show Real.exp (-|a| * epsTilde) * (Real.exp (-a * (r₀ * u)) * h u) =
        (Real.exp (-|a| * epsTilde) * Real.exp (-a * (r₀ * u))) * h u by ring]
    · rw [← integral_const_mul]
      refine integral_mono_ae (hint_h d₀) ((hint_h r₀).const_mul _) ?_
      filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
      have h1 := mul_le_mul_of_nonneg_right (hexp_ratio u hu).2 (hh_nonneg u)
      linarith [show Real.exp (|a| * epsTilde) * (Real.exp (-a * (r₀ * u)) * h u) =
        (Real.exp (|a| * epsTilde) * Real.exp (-a * (r₀ * u))) * h u by ring]
  have hden_bounds :
      Real.exp (-|a| * epsTilde) * (∫ u, Real.exp (-a * (r₀ * u)) ∂μu) ≤
        (∫ u, Real.exp (-a * (d₀ * u)) ∂μu) ∧
      (∫ u, Real.exp (-a * (d₀ * u)) ∂μu) ≤
        Real.exp (|a| * epsTilde) * (∫ u, Real.exp (-a * (r₀ * u)) ∂μu) := by
    refine ⟨?_, ?_⟩
    · rw [← integral_const_mul]
      refine integral_mono_ae ((hint_e r₀).const_mul _) (hint_e d₀) ?_
      filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
      exact (hexp_ratio u hu).1
    · rw [← integral_const_mul]
      refine integral_mono_ae (hint_e d₀) ((hint_e r₀).const_mul _) ?_
      filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
      exact (hexp_ratio u hu).2
  let E_d : ℝ := ∫ u, h u ∂(μu.tilted (fun u ↦ -a * (d₀ * u)))
  let E_r : ℝ := ∫ u, h u ∂(μu.tilted (fun u ↦ -a * (r₀ * u)))
  have hEd_eq : E_d = (∫ u, Real.exp (-a * (d₀ * u)) * h u ∂μu) /
      (∫ u, Real.exp (-a * (d₀ * u)) ∂μu) :=
    integral_tilted_eq μu (by fun_prop) (hint_h d₀)
  have hEr_eq : E_r = (∫ u, Real.exp (-a * (r₀ * u)) * h u ∂μu) /
      (∫ u, Real.exp (-a * (r₀ * u)) ∂μu) :=
    integral_tilted_eq μu (by fun_prop) (hint_h r₀)
  have hEr_nonneg : 0 ≤ E_r := by
    rw [hEr_eq]
    exact div_nonneg (integral_nonneg fun u ↦ mul_nonneg (Real.exp_pos _).le (hh_nonneg u))
      (hZ_pos r₀).le
  have hEr_le : E_r ≤ 2 * M := by
    have _ : IsProbabilityMeasure (μu.tilted (fun u ↦ -a * (r₀ * u))) :=
      isProbabilityMeasure_tilted (hint_e r₀)
    dsimp [E_r]
    calc ∫ u, h u ∂(μu.tilted (fun u ↦ -a * (r₀ * u)))
        ≤ ∫ _ : ℝ, 2 * M ∂(μu.tilted (fun u ↦ -a * (r₀ * u))) :=
          integral_mono
            (Integrable.of_bound (hg_meas.add measurable_const).aestronglyMeasurable (2 * M)
              (ae_of_all _ fun u ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg u)]
                exact hh_le u))
            (integrable_const _) hh_le
      _ = 2 * M := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hEd_hi : E_d ≤ Real.exp (2 * |a| * epsTilde) * E_r := by
    rw [hEd_eq, hEr_eq]
    calc (∫ u, Real.exp (-a * (d₀ * u)) * h u ∂μu) / (∫ u, Real.exp (-a * (d₀ * u)) ∂μu)
        ≤ (Real.exp (|a| * epsTilde) * ∫ u, Real.exp (-a * (r₀ * u)) * h u ∂μu) /
            (Real.exp (-|a| * epsTilde) * ∫ u, Real.exp (-a * (r₀ * u)) ∂μu) :=
          div_le_div₀
            (mul_nonneg (Real.exp_pos (|a| * epsTilde)).le
              (integral_nonneg fun u ↦ mul_nonneg (Real.exp_pos (-a * (r₀ * u))).le (hh_nonneg u)))
            hnum_bounds.2
            (mul_pos (Real.exp_pos _) (hZ_pos r₀))
            hden_bounds.1
      _ = Real.exp (2 * |a| * epsTilde) *
            ((∫ u, Real.exp (-a * (r₀ * u)) * h u ∂μu) / (∫ u, Real.exp (-a * (r₀ * u)) ∂μu)) := by
          have hexp2 : Real.exp (|a| * epsTilde) / Real.exp (-|a| * epsTilde) =
              Real.exp (2 * |a| * epsTilde) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [← div_mul_div_comm, hexp2]
  have hEd_lo : Real.exp (-2 * |a| * epsTilde) * E_r ≤ E_d := by
    rw [hEd_eq, hEr_eq]
    calc Real.exp (-2 * |a| * epsTilde) *
            ((∫ u, Real.exp (-a * (r₀ * u)) * h u ∂μu) / (∫ u, Real.exp (-a * (r₀ * u)) ∂μu))
        = (Real.exp (-|a| * epsTilde) * ∫ u, Real.exp (-a * (r₀ * u)) * h u ∂μu) /
            (Real.exp (|a| * epsTilde) * ∫ u, Real.exp (-a * (r₀ * u)) ∂μu) := by
          have hexp2 : Real.exp (-|a| * epsTilde) / Real.exp (|a| * epsTilde) =
              Real.exp (-2 * |a| * epsTilde) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [← div_mul_div_comm, hexp2]
      _ ≤ (∫ u, Real.exp (-a * (d₀ * u)) * h u ∂μu) / (∫ u, Real.exp (-a * (d₀ * u)) ∂μu) :=
          div_le_div₀
            (integral_nonneg fun u ↦ mul_nonneg (Real.exp_pos (-a * (d₀ * u))).le (hh_nonneg u))
            hnum_bounds.1
            (hZ_pos d₀)
            hden_bounds.2
  have _ : IsProbabilityMeasure (μu.tilted (fun u ↦ -a * (d₀ * u))) :=
    isProbabilityMeasure_tilted (hint_e d₀)
  have _ : IsProbabilityMeasure (μu.tilted (fun u ↦ -a * (r₀ * u))) :=
    isProbabilityMeasure_tilted (hint_e r₀)
  have hg_int_d : Integrable g (μu.tilted (fun u ↦ -a * (d₀ * u))) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ hg_bdd)
  have hg_int_r : Integrable g (μu.tilted (fun u ↦ -a * (r₀ * u))) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ hg_bdd)
  have hdiff_E : (∫ u, g u ∂(μu.tilted (fun u ↦ -a * (d₀ * u)))) -
      (∫ u, g u ∂(μu.tilted (fun u ↦ -a * (r₀ * u)))) = E_d - E_r := by
    change (∫ u, g u ∂(μu.tilted (fun u ↦ -a * (d₀ * u)))) -
      (∫ u, g u ∂(μu.tilted (fun u ↦ -a * (r₀ * u)))) =
      (∫ u, (g u + M) ∂(μu.tilted (fun u ↦ -a * (d₀ * u)))) -
      (∫ u, (g u + M) ∂(μu.tilted (fun u ↦ -a * (r₀ * u))))
    rw [integral_add hg_int_d (integrable_const M), integral_add hg_int_r (integrable_const M),
      integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [hdiff_E, abs_le]
  have hexp_ge1 : 1 ≤ Real.exp (2 * |a| * epsTilde) := Real.one_le_exp (by positivity)
  have hexp_symm : 1 - Real.exp (-2 * |a| * epsTilde) ≤ Real.exp (2 * |a| * epsTilde) - 1 := by
    have hprod : Real.exp (2 * |a| * epsTilde) * Real.exp (-2 * |a| * epsTilde) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h1 : 0 ≤ (Real.exp (2 * |a| * epsTilde) - 1) * (1 - Real.exp (-2 * |a| * epsTilde)) := by
      have hlt1 : Real.exp (-2 * |a| * epsTilde) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg a])
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : -(1 - Real.exp (-2 * |a| * epsTilde)) * E_r ≤ E_d - E_r := by linarith
    have h2 : (1 - Real.exp (-2 * |a| * epsTilde)) * E_r ≤
        (Real.exp (2 * |a| * epsTilde) - 1) * (2 * M) :=
      mul_le_mul hexp_symm hEr_le hEr_nonneg (by linarith)
    linarith
  · have h1 : E_d - E_r ≤ (Real.exp (2 * |a| * epsTilde) - 1) * E_r := by linarith
    have h2 : (Real.exp (2 * |a| * epsTilde) - 1) * E_r ≤
        (Real.exp (2 * |a| * epsTilde) - 1) * (2 * M) :=
      mul_le_mul_of_nonneg_left hEr_le (by linarith)
    linarith

/-- Under the product of two independent `(m + 2)`-dimensional Rademacher vectors, the pair of
spike sign products `(ζ₁ 1 * ζ₂ 1, ζ₁ 0 * ζ₂ 0)` has law `rademacherMeasure.prod rademacherMeasure`.
-/
theorem rademacher_two_coords_law (m : ℕ) :
    let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
    ((μζ.prod μζ).map (fun q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
      (q.1 1 * q.2 1, q.1 0 * q.2 0))) = rademacherMeasure.prod rademacherMeasure := by
  intro μζ
  let ξ : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ := fun q i ↦ q.1 i * q.2 i
  have hcomp :
      (fun q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦ (q.1 1 * q.2 1, q.1 0 * q.2 0)) =
      (fun z : Fin (m + 2) → ℝ ↦ (z 1, z 0)) ∘ ξ := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by unfold ξ; fun_prop), rademacher_pi_prod_mul_law]
  let ν : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  have _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hne10 : (1 : Fin (m + 2)) ≠ 0 := by
    intro h; exact absurd (congrArg Fin.val h) (by simp)
  have hindep : IndepFun (fun z : Fin (m + 2) → ℝ ↦ z 1)
      (fun z : Fin (m + 2) → ℝ ↦ z 0) ν :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hne10
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : (fun z : Fin (m + 2) → ℝ ↦ (z 1, z 0)) ⁻¹' (s ×ˢ t) =
      ((fun z : Fin (m + 2) → ℝ ↦ z 1) ⁻¹' s) ∩ ((fun z : Fin (m + 2) → ℝ ↦ z 0) ⁻¹' t) := by
    ext z; simp
  rw [hpre, hindep.measure_inter_preimage_eq_mul s t hs ht]
  have hev1 := measurePreserving_eval (fun _ : Fin (m + 2) ↦ rademacherMeasure) 1
  have hev0 := measurePreserving_eval (fun _ : Fin (m + 2) ↦ rademacherMeasure) 0
  rw [← Measure.map_apply hev1.measurable hs, hev1.map_eq,
    ← Measure.map_apply hev0.measurable ht, hev0.map_eq]

/-- Two-replica conditional expectation under
`(diagGibbsMeasure lam β).prod (diagGibbsMeasure lam β)` expressed as an iterated expectation
over `spikeDirichletGibbs lam c β`. -/
theorem twoReplica_integral_diagGibbs_eq {m : ℕ} {J c β : ℝ}
    {lam : Fin (m + 2) → ℝ}
    (hlam0 : lam ⟨0, by omega⟩ = J + J⁻¹)
    (hlam1 : lam ⟨1, by omega⟩ = J + J⁻¹ - c / ((m + 2 : ℕ) : ℝ))
    {Φ : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) → ℝ}
    (hΦ_meas : Measurable Φ) (C : ℝ) (hΦ_bdd : ∀ p, |Φ p| ≤ C) :
    let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
    let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
    let μdG : Measure (EuclideanSpace ℝ (Fin (m + 1))) := spikeDirichletGibbs lam c β
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        Φ (fun i ↦ p.1.val.ofLp i, fun i ↦ p.2.val.ofLp i)
        ∂((diagGibbsMeasure lam β).prod (diagGibbsMeasure lam β)) =
      ∫ d₁, ∫ d₂, ∫ u₁, ∫ u₂, ∫ ζ₁, ∫ ζ₂,
        Φ (sphereOfRadBetaDir (ζ₁, u₁, d₁), sphereOfRadBetaDir (ζ₂, u₂, d₂))
        ∂μζ ∂μζ
        ∂(μu.tilted (fun u ↦ -(c * β / 2) * (d₂ 0 * u)))
        ∂(μu.tilted (fun u ↦ -(c * β / 2) * (d₁ 0 * u)))
        ∂μdG ∂μdG := by
  intro μu μζ μdG
  have _ : Nontrivial (EuclideanSpace ℝ (Fin (m + 2))) := inferInstance
  have _ : IsProbabilityMeasure (diagGibbsMeasure lam β) :=
    isProbabilityMeasure_diagGibbsMeasure (by omega) lam β
  have _ : IsProbabilityMeasure μdG := isProbabilityMeasure_spikeDirichletGibbs lam c β
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure μζ := by dsimp [μζ]; infer_instance
  have hcoord_meas : Measurable (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      fun i ↦ σ.val.ofLp i) :=
    measurable_pi_iff.mpr fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp
        continuous_subtype_val.measurable
  have hΦ_sph_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      Φ (fun i ↦ p.1.val.ofLp i, fun i ↦ p.2.val.ofLp i)) :=
    hΦ_meas.comp ((hcoord_meas.comp measurable_fst).prodMk (hcoord_meas.comp measurable_snd))
  have hΦ_int : Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      Φ (fun i ↦ p.1.val.ofLp i, fun i ↦ p.2.val.ofLp i))
      ((diagGibbsMeasure lam β).prod (diagGibbsMeasure lam β)) :=
    Integrable.of_bound hΦ_sph_meas.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun p ↦ (hΦ_bdd _).trans (le_max_left _ _))
  rw [integral_prod _ hΦ_int]
  have hinner_eq : ∀ σ₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      (∫ σ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        Φ (fun i ↦ σ₁.val.ofLp i, fun i ↦ σ₂.val.ofLp i) ∂(diagGibbsMeasure lam β)) =
      ∫ d₂, ∫ u₂, ∫ ζ₂,
        Φ (fun i ↦ σ₁.val.ofLp i, sphereOfRadBetaDir (ζ₂, u₂, d₂))
        ∂μζ ∂(μu.tilted (fun u ↦ -(c * β / 2) * (d₂ 0 * u))) ∂μdG := by
    intro σ₁
    exact integral_diagGibbs_eq_spikeDirichletGibbs hlam0 hlam1
      (hΦ_meas.comp (measurable_const.prodMk measurable_id)) C (fun x ↦ hΦ_bdd _)
  simp_rw [hinner_eq]
  let G₁ : (Fin (m + 2) → ℝ) → ℝ := fun x₁ ↦
    ∫ d₂, ∫ u₂, ∫ ζ₂, Φ (x₁, sphereOfRadBetaDir (ζ₂, u₂, d₂))
      ∂μζ ∂(μu.tilted (fun u ↦ -(c * β / 2) * (d₂ 0 * u))) ∂μdG
  have hG₁_eq : ∀ x₁ : Fin (m + 2) → ℝ,
      G₁ x₁ = ∫ σ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        Φ (x₁, fun i ↦ σ₂.val.ofLp i) ∂(diagGibbsMeasure lam β) := by
    intro x₁
    exact (integral_diagGibbs_eq_spikeDirichletGibbs hlam0 hlam1
      (hΦ_meas.comp (measurable_const.prodMk measurable_id)) C (fun x ↦ hΦ_bdd _)).symm
  have hG₁_meas : Measurable G₁ := by
    have hfun : G₁ = fun x₁ ↦ ∫ σ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        Φ (x₁, fun i ↦ σ₂.val.ofLp i) ∂(diagGibbsMeasure lam β) := funext hG₁_eq
    rw [hfun]
    exact ((hΦ_meas.comp (measurable_fst.prodMk
      (hcoord_meas.comp measurable_snd))).stronglyMeasurable.integral_prod_right').measurable
  have hG₁_bdd : ∀ x₁, |G₁ x₁| ≤ max C 0 := by
    intro x₁
    rw [hG₁_eq]
    calc |∫ σ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
            Φ (x₁, fun i ↦ σ₂.val.ofLp i) ∂(diagGibbsMeasure lam β)|
        ≤ ∫ σ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
            |Φ (x₁, fun i ↦ σ₂.val.ofLp i)| ∂(diagGibbsMeasure lam β) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, max C 0
            ∂(diagGibbsMeasure lam β) :=
          integral_mono
            (Integrable.of_bound
              ((hΦ_meas.comp (measurable_const.prodMk hcoord_meas)).aestronglyMeasurable)
              (max C 0) (ae_of_all _ fun σ₂ ↦ (hΦ_bdd _).trans (le_max_left _ _))).abs
            (integrable_const _) (fun σ₂ ↦ (hΦ_bdd _).trans (le_max_left _ _))
      _ = max C 0 := by simp
  change ∫ σ₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      G₁ (fun i ↦ σ₁.val.ofLp i) ∂(diagGibbsMeasure lam β) = _
  rw [integral_diagGibbs_eq_spikeDirichletGibbs (β := β) hlam0 hlam1
    hG₁_meas (max C 0) hG₁_bdd]
  have hint_e_u : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
      Integrable (fun u : ℝ ↦ Real.exp (-(c * β / 2) * (d 0 * u))) μu := by
    intro d
    have heq : (fun u : ℝ ↦ Real.exp (-(c * β / 2) * (d 0 * u))) =
        fun u : ℝ ↦ Real.exp (-(c * β / 2 * d 0) * u) := by
      funext u; ring_nf
    rw [heq]
    exact integrable_exp_neg_betaHalf_mul _
  refine integral_congr_ae (.of_forall fun d₁ ↦ ?_)
  let νu₁ : Measure ℝ := μu.tilted (fun u ↦ -(c * β / 2) * (d₁ 0 * u))
  have _ : IsProbabilityMeasure νu₁ := isProbabilityMeasure_tilted (hint_e_u d₁)
  let H : (ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun q ↦
    ∫ u₂, ∫ ζ₂,
      Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁), sphereOfRadBetaDir (ζ₂, u₂, q.2))
      ∂μζ ∂(μu.tilted (fun u ↦ -(c * β / 2) * (q.2 0 * u)))
  have hH_eq : ∀ q : (ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1)),
      H q =
        (∫ u₂, Real.exp (-(c * β / 2) * (q.2 0 * u₂)) *
          (∫ ζ₂, Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
            sphereOfRadBetaDir (ζ₂, u₂, q.2)) ∂μζ) ∂μu) /
        (∫ u₂, Real.exp (-(c * β / 2) * (q.2 0 * u₂)) ∂μu) := by
    intro q
    let f_inner : ℝ → ℝ := fun u₂ ↦
      ∫ ζ₂, Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁), sphereOfRadBetaDir (ζ₂, u₂, q.2)) ∂μζ
    have hf_meas : Measurable f_inner :=
      ((hΦ_meas.comp (measurable_const.prodMk (measurable_sphereOfRadBetaDir.comp
        (measurable_fst.prodMk (measurable_snd.prodMk
          measurable_const))))).stronglyMeasurable.integral_prod_left').measurable
    have hf_bdd : ∀ u₂, |f_inner u₂| ≤ max C 0 := fun u₂ ↦ by
      calc |f_inner u₂|
          ≤ ∫ ζ₂, |Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
              sphereOfRadBetaDir (ζ₂, u₂, q.2))| ∂μζ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin (m + 2) → ℝ, max C 0 ∂μζ :=
            integral_mono
              (Integrable.of_bound ((hΦ_meas.comp (measurable_const.prodMk
                (measurable_sphereOfRadBetaDir.comp (measurable_id.prodMk
                  (measurable_const.prodMk measurable_const))))).aestronglyMeasurable)
                (max C 0) (ae_of_all _ fun _ ↦ (hΦ_bdd _).trans (le_max_left _ _))).abs
              (integrable_const _) (fun _ ↦ (hΦ_bdd _).trans (le_max_left _ _))
        _ = max C 0 := by simp
    have hint_prod : Integrable (fun u₂ : ℝ ↦
        Real.exp (-(c * β / 2) * (q.2 0 * u₂)) * f_inner u₂) μu :=
      ((hint_e_u q.2).bdd_mul (c := max C 0) hf_meas.aestronglyMeasurable
        (ae_of_all _ fun u₂ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd u₂)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    exact integral_tilted_eq μu (by fun_prop) hint_prod
  have hH_meas : Measurable H := by
    have heq_fun : H = fun q : (ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        (∫ u₂, Real.exp (-(c * β / 2) * (q.2 0 * u₂)) *
          (∫ ζ₂, Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
            sphereOfRadBetaDir (ζ₂, u₂, q.2)) ∂μζ) ∂μu) /
        (∫ u₂, Real.exp (-(c * β / 2) * (q.2 0 * u₂)) ∂μu) := funext hH_eq
    rw [heq_fun]
    have hm_ζ₂ : Measurable (fun r :
        ((ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ ↦
        ∫ ζ₂, Φ (sphereOfRadBetaDir (r.1.1.2, r.1.1.1, d₁),
          sphereOfRadBetaDir (ζ₂, r.2, r.1.2)) ∂μζ) := by
      have hm_all : Measurable (fun z :
          (((ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ) ×
            (Fin (m + 2) → ℝ) ↦
          Φ (sphereOfRadBetaDir (z.1.1.1.2, z.1.1.1.1, d₁),
            sphereOfRadBetaDir (z.2, z.1.2, z.1.1.2))) :=
        hΦ_meas.comp
          ((measurable_sphereOfRadBetaDir.comp
            ((measurable_snd.comp
              (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
              ((measurable_fst.comp
                (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
                measurable_const))).prodMk
            (measurable_sphereOfRadBetaDir.comp
              (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).prodMk
                (measurable_snd.comp (measurable_fst.comp measurable_fst))))))
      exact hm_all.stronglyMeasurable.integral_prod_right'.measurable
    have hm_num : Measurable (fun q :
        (ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        ∫ u₂, Real.exp (-(c * β / 2) * (q.2 0 * u₂)) *
          (∫ ζ₂, Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
            sphereOfRadBetaDir (ζ₂, u₂, q.2)) ∂μζ) ∂μu) := by
      have hm_pair : Measurable (fun r :
          ((ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ ↦
          Real.exp (-(c * β / 2) * (r.1.2 0 * r.2)) *
            (∫ ζ₂, Φ (sphereOfRadBetaDir (r.1.1.2, r.1.1.1, d₁),
              sphereOfRadBetaDir (ζ₂, r.2, r.1.2)) ∂μζ)) := by
        refine Measurable.mul ?_ hm_ζ₂
        refine Real.measurable_exp.comp (measurable_const.mul (Measurable.mul ?_ measurable_snd))
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
          (measurable_snd.comp measurable_fst)
      exact hm_pair.stronglyMeasurable.integral_prod_right'.measurable
    have hm_den : Measurable (fun q :
        (ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        ∫ u₂, Real.exp (-(c * β / 2) * (q.2 0 * u₂)) ∂μu) := by
      have hm_pair : Measurable (fun r :
          ((ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ ↦
          Real.exp (-(c * β / 2) * (r.1.2 0 * r.2))) := by
        refine Real.measurable_exp.comp (measurable_const.mul (Measurable.mul ?_ measurable_snd))
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
          (measurable_snd.comp measurable_fst)
      exact hm_pair.stronglyMeasurable.integral_prod_right'.measurable
    exact hm_num.div hm_den
  have hH_bdd : ∀ q : (ℝ × (Fin (m + 2) → ℝ)) × EuclideanSpace ℝ (Fin (m + 1)),
      |H q| ≤ max C 0 := by
    intro q
    let νu₂ : Measure ℝ := μu.tilted (fun u ↦ -(c * β / 2) * (q.2 0 * u))
    have _ : IsProbabilityMeasure νu₂ := isProbabilityMeasure_tilted (hint_e_u q.2)
    have hb_in : ∀ u₂ : ℝ, |∫ ζ₂, Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
        sphereOfRadBetaDir (ζ₂, u₂, q.2)) ∂μζ| ≤ max C 0 := fun u₂ ↦ by
      calc |∫ ζ₂, Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
              sphereOfRadBetaDir (ζ₂, u₂, q.2)) ∂μζ|
          ≤ ∫ ζ₂, |Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
              sphereOfRadBetaDir (ζ₂, u₂, q.2))| ∂μζ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin (m + 2) → ℝ, max C 0 ∂μζ :=
            integral_mono
              (Integrable.of_bound ((hΦ_meas.comp (measurable_const.prodMk
                (measurable_sphereOfRadBetaDir.comp (measurable_id.prodMk
                  (measurable_const.prodMk measurable_const))))).aestronglyMeasurable)
                (max C 0) (ae_of_all _ fun _ ↦ (hΦ_bdd _).trans (le_max_left _ _))).abs
              (integrable_const _) (fun _ ↦ (hΦ_bdd _).trans (le_max_left _ _))
        _ = max C 0 := by simp
    have hm_in : Measurable (fun u₂ : ℝ ↦ ∫ ζ₂, Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
        sphereOfRadBetaDir (ζ₂, u₂, q.2)) ∂μζ) :=
      ((hΦ_meas.comp (measurable_const.prodMk (measurable_sphereOfRadBetaDir.comp
        (measurable_fst.prodMk (measurable_snd.prodMk
          measurable_const))))).stronglyMeasurable.integral_prod_left').measurable
    calc |H q|
        ≤ ∫ u₂, |∫ ζ₂, Φ (sphereOfRadBetaDir (q.1.2, q.1.1, d₁),
            sphereOfRadBetaDir (ζ₂, u₂, q.2)) ∂μζ| ∂νu₂ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, max C 0 ∂νu₂ :=
          integral_mono
            (Integrable.of_bound hm_in.aestronglyMeasurable (max C 0) (ae_of_all _ hb_in)).abs
            (integrable_const _) hb_in
      _ = max C 0 := by simp
  have hswap_ζ₁_d₂ : ∀ u₁ : ℝ,
      (∫ ζ₁, ∫ d₂, H ((u₁, ζ₁), d₂) ∂μdG ∂μζ) =
        ∫ d₂, ∫ ζ₁, H ((u₁, ζ₁), d₂) ∂μζ ∂μdG := by
    intro u₁
    let H₁ : (Fin (m + 2) → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun r ↦ H ((u₁, r.1), r.2)
    have hH₁_int : Integrable H₁ (μζ.prod μdG) :=
      Integrable.of_bound
        ((hH_meas.comp ((measurable_const.prodMk measurable_fst).prodMk
          measurable_snd)).aestronglyMeasurable)
        (max C 0) (ae_of_all _ fun r ↦ hH_bdd ((u₁, r.1), r.2))
    rw [← integral_prod H₁ hH₁_int, integral_prod_symm H₁ hH₁_int]
  change (∫ u₁, ∫ ζ₁, ∫ d₂, H ((u₁, ζ₁), d₂) ∂μdG ∂μζ ∂νu₁) = _
  simp_rw [hswap_ζ₁_d₂]
  let K₁ : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun p ↦ ∫ ζ₁, H ((p.1, ζ₁), p.2) ∂μζ
  have hK₁_meas : Measurable K₁ := by
    have hm_all : Measurable (fun r : (ℝ × EuclideanSpace ℝ (Fin (m + 1))) × (Fin (m + 2) → ℝ) ↦
        H ((r.1.1, r.2), r.1.2)) :=
      hH_meas.comp
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))
    exact hm_all.stronglyMeasurable.integral_prod_right'.measurable
  have hK₁_int : Integrable K₁ (νu₁.prod μdG) := by
    refine Integrable.of_bound hK₁_meas.aestronglyMeasurable (max C 0) (ae_of_all _ fun p ↦ ?_)
    have hm_ζ₁ : Measurable (fun ζ₁ : Fin (m + 2) → ℝ ↦ H ((p.1, ζ₁), p.2)) :=
      hH_meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    rw [Real.norm_eq_abs]
    calc |K₁ p|
        ≤ ∫ ζ₁, |H ((p.1, ζ₁), p.2)| ∂μζ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin (m + 2) → ℝ, max C 0 ∂μζ :=
          integral_mono
            (Integrable.of_bound hm_ζ₁.aestronglyMeasurable (max C 0)
              (ae_of_all _ fun ζ₁ ↦ hH_bdd ((p.1, ζ₁), p.2))).abs
            (integrable_const _) (fun ζ₁ ↦ hH_bdd ((p.1, ζ₁), p.2))
      _ = max C 0 := by simp
  rw [show (∫ u₁, ∫ d₂, ∫ ζ₁, H ((u₁, ζ₁), d₂) ∂μζ ∂μdG ∂νu₁) =
        ∫ u₁, ∫ d₂, K₁ (u₁, d₂) ∂μdG ∂νu₁ from rfl,
    ← integral_prod K₁ hK₁_int, integral_prod_symm K₁ hK₁_int]
  refine integral_congr_ae (.of_forall fun d₂ ↦ ?_)
  let νu₂ : Measure ℝ := μu.tilted (fun u ↦ -(c * β / 2) * (d₂ 0 * u))
  have _ : IsProbabilityMeasure νu₂ := isProbabilityMeasure_tilted (hint_e_u d₂)
  refine integral_congr_ae (.of_forall fun u₁ ↦ ?_)
  let K₂ : (Fin (m + 2) → ℝ) × ℝ → ℝ := fun q ↦
    ∫ ζ₂, Φ (sphereOfRadBetaDir (q.1, u₁, d₁), sphereOfRadBetaDir (ζ₂, q.2, d₂)) ∂μζ
  have hK₂_meas : Measurable K₂ := by
    have hm : Measurable (fun p : ((Fin (m + 2) → ℝ) × ℝ) × (Fin (m + 2) → ℝ) ↦
        Φ (sphereOfRadBetaDir (p.1.1, u₁, d₁), sphereOfRadBetaDir (p.2, p.1.2, d₂))) :=
      hΦ_meas.comp
        ((measurable_sphereOfRadBetaDir.comp
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_const.prodMk measurable_const))).prodMk
          (measurable_sphereOfRadBetaDir.comp
            (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).prodMk
              measurable_const))))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hK₂_int : Integrable K₂ (μζ.prod νu₂) := by
    refine Integrable.of_bound hK₂_meas.aestronglyMeasurable (max C 0) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |K₂ q|
        ≤ ∫ ζ₂, |Φ (sphereOfRadBetaDir (q.1, u₁, d₁),
            sphereOfRadBetaDir (ζ₂, q.2, d₂))| ∂μζ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin (m + 2) → ℝ, max C 0 ∂μζ :=
          integral_mono
            (Integrable.of_bound ((hΦ_meas.comp (measurable_const.prodMk
              (measurable_sphereOfRadBetaDir.comp (measurable_id.prodMk
                (measurable_const.prodMk measurable_const))))).aestronglyMeasurable)
              (max C 0) (ae_of_all _ fun _ ↦ (hΦ_bdd _).trans (le_max_left _ _))).abs
            (integrable_const _) (fun _ ↦ (hΦ_bdd _).trans (le_max_left _ _))
      _ = max C 0 := by simp
  change (∫ ζ₁, ∫ u₂, K₂ (ζ₁, u₂) ∂νu₂ ∂μζ) = ∫ u₂, ∫ ζ₁, K₂ (ζ₁, u₂) ∂μζ ∂νu₂
  rw [← integral_prod K₂ hK₂_int, integral_prod_symm K₂ hK₂_int]

end TwoReplicaFactorization

end Papers.arxiv_2511_18439
