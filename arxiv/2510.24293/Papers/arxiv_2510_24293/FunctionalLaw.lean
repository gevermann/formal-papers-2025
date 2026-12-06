module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import Papers.arxiv_2510_24293.HawkesL2Convergence

import PaperLib.Probability.PointProcess.HawkesCluster.DyadicBridge
import Papers.arxiv_2510_24293.HawkesThinningMeasurability
import Papers.arxiv_2510_24293.ScalingAsymptotics

/-!
# Functional Law of Large Numbers for Marked Hawkes Counting Processes

Formalizes Section 4.1 (and the Section 4.2–4.3 functional definitions) of `arXiv:2510.24293v1`:
- **Theorem 4.1**: $L^2(\mathbb{P})$ and in-probability functional law of large
  numbers $T^{-1} N(Tv, A) \to v m \mathbb{Q}(A)(\|R\|_{L^1} + 1)$ for general mark spaces.
- **Remark 4.2**: singleton mark space ($\mathcal{X} = \mathrm{Unit}$)
  reduction $J(\cdot, \mathrm{univ}) = M(\cdot, \mathrm{univ})$, maximal $L^2(\mathbb{P})$
  bound, maximal $L^2(\mathbb{P})$ convergence, and uniform-in-$v \in [0, b]$
  $L^2(\mathbb{P})$ convergence.
- **Compound and weighted functionals**: `compoundMarkedCount` ($C^A_t$), `compoundHawkesSurplus`
  ($\mathcal{R}_t$), and `markWeightedCount` ($D^\varphi_t$), whose limit theorems are established
  in `CompoundFunctionalLaw.lean`.

## Main declarations

- `compoundMarkedCount`, `compoundHawkesSurplus`, `markWeightedCount`: compound marked Hawkes
  counting process, Cramér–Lundberg surplus process, and mark-weighted counting process.
- `IsMarkedHawkesThinning.tendsto_integral_sq_inv_mul_count_sub`: Theorem 4.1.
- `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_count_sub`: convergence in probability
  consequence of Theorem 4.1.
- `hawkesInnovation_unit_eq_compensatedCount`,
  `IsMarkedHawkesThinning.integral_sSup_Icc_sq_centeredCount_unit_le`,
  `IsMarkedHawkesThinning.tendsto_integral_sSup_Icc_sq_inv_mul_centeredCount_unit`,
  `IsMarkedHawkesThinning.tendsto_integral_sSup_Icc_sq_inv_mul_count_unit_sub`,
  `IsMarkedHawkesThinning.tendsto_sSup_Icc_integral_sq_inv_mul_count_unit_sub`:
  Remark 4.2.

## Source correspondence

`arXiv:2510.24293v1`, Section 4:
- Theorem 4.1: `tendsto_integral_sq_inv_mul_count_sub`,
  `tendstoInMeasure_inv_mul_count_sub`.
- Remark 4.2: `hawkesInnovation_unit_eq_compensatedCount`,
  `integral_sSup_Icc_sq_centeredCount_unit_le`,
  `tendsto_integral_sSup_Icc_sq_inv_mul_centeredCount_unit`,
  `tendsto_integral_sSup_Icc_sq_inv_mul_count_unit_sub`,
  `tendsto_sSup_Icc_integral_sq_inv_mul_count_unit_sub`.
- Section 4.2–4.3 definitions: `compoundMarkedCount`, `compoundHawkesSurplus`,
  `markWeightedCount`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

section FunctionalLaw

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {Q : Measure 𝒳} {m : ℝ} {f : ℝ × 𝒳 → ℝ}
  {N : MarkedPointProcess Ω 𝒳} {𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))}

/-- Compound marked Hawkes counting process
$C^A_t = \sum_{n=1}^{N(t, A)} Z^A_n$ (`Section 4.2`). -/
def compoundMarkedCount (N : MarkedPointProcess Ω 𝒳) (Z : ℕ → Ω → ℝ)
    (t : ℝ) (A : Set 𝒳) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (N.countNat t A ω), Z n ω

/-- Definitional expansion of `compoundMarkedCount`. -/
theorem compoundMarkedCount_def (N : MarkedPointProcess Ω 𝒳) (Z : ℕ → Ω → ℝ)
    (t : ℝ) (A : Set 𝒳) (ω : Ω) :
    compoundMarkedCount N Z t A ω = ∑ n ∈ Finset.range (N.countNat t A ω), Z n ω := by rfl

/-- Cramér–Lundberg compound marked Hawkes surplus process
$\mathcal{R}_t = r + c t - \sum_{k=1}^K \sum_{n=1}^{N((0, t], \{x_k\})} Z^{(k)}_n$
(`Example 4.4`, `(4.5)`). -/
def compoundHawkesSurplus {K : ℕ} (N : MarkedPointProcess Ω 𝒳)
    (x : Fin K → 𝒳) (Z : Fin K → ℕ → Ω → ℝ) (r c t : ℝ) (ω : Ω) : ℝ :=
  r + c * t - ∑ k : Fin K, compoundMarkedCount N (Z k) t {x k} ω

/-- Definitional expansion of `compoundHawkesSurplus`. -/
theorem compoundHawkesSurplus_def {K : ℕ} (N : MarkedPointProcess Ω 𝒳)
    (x : Fin K → 𝒳) (Z : Fin K → ℕ → Ω → ℝ) (r c t : ℝ) (ω : Ω) :
    compoundHawkesSurplus N x Z r c t ω =
      r + c * t - ∑ k : Fin K, compoundMarkedCount N (Z k) t {x k} ω := by rfl

/-- Mark-weighted marked Hawkes counting functional
$D^\varphi_t = \int_{(0, t]} \int_{\mathcal{X}} \varphi(x)\,N(ds, dx)$ (`Section 4.3`). -/
def markWeightedCount (N : MarkedPointProcess Ω 𝒳) (φ : 𝒳 → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ p in Ioc 0 t ×ˢ univ, φ p.2 ∂(N.pointMeasure ω)

/-- Definitional expansion of `markWeightedCount`. -/
theorem markWeightedCount_def (N : MarkedPointProcess Ω 𝒳) (φ : 𝒳 → ℝ) (t : ℝ) (ω : Ω) :
    markWeightedCount N φ t ω = ∫ p in Ioc 0 t ×ˢ univ, φ p.2 ∂(N.pointMeasure ω) := by
  unfold markWeightedCount; rfl

/-- **Remark 4.2, innovation collapse**: on a singleton mark space
$\mathcal{X} = \mathrm{Unit}$ with $A = \mathrm{univ}$, the innovation process $J(t, \mathrm{univ})$
coincides with the compensated counting martingale $M(t, \mathrm{univ})$. -/
theorem hawkesInnovation_unit_eq_compensatedCount {Q : Measure Unit} [IsProbabilityMeasure Q]
    (m : ℝ) (f : ℝ × Unit → ℝ) (N : MarkedPointProcess Ω Unit) (t : ℝ) (ω : Ω) :
    hawkesInnovation Q m f N t univ ω = compensatedCount Q m f N t univ ω := by
  rw [hawkesInnovation_def]
  have hQ_univ : Q.real univ = 1 := by simp [Measure.real]
  have hind_eq : (univ : Set Unit).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext _; simp
  have h_unit_int (g : Unit → ℝ) : ∫ x : Unit, g x ∂Q = g () := by
    have heq : g = fun _ ↦ g () := funext fun ⟨⟩ ↦ rfl
    rw [heq, integral_const, probReal_univ, one_smul]
  simp only [hQ_univ, one_mul, hind_eq]
  have hint_eq : (∫ p in Ioc 0 t ×ˢ univ,
        (∫ w in Ioc 0 (t - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) =
      ∫ p in Ioc 0 t ×ˢ univ, (∫ s in Ioc 0 (t - p.1), f (s, p.2)) ∂(N.pointMeasure ω) := by
    refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hawkesMeanKernel_of_nonneg Q f hs.1.le, h_unit_int]
  have hint_eq2 : (∫ s in Ioc 0 t,
        (∫ w in Ioc 0 (t - s), hawkesMeanKernel Q f w) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) =
      ∫ u in Ioc 0 t, (∫ x : Unit, (∫ s in Ioc 0 (t - u), f (s, x)) ∂Q) *
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    congr 1; rw [h_unit_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hawkesMeanKernel_of_nonneg Q f hs.1.le, h_unit_int]
  rw [hint_eq, hint_eq2]
  ring

private lemma tendstoInMeasure_of_tendsto_integral_sq {f : ℝ → Ω → ℝ} {c : ℝ}
    (hL2 : Tendsto (fun T : ℝ ↦ ∫ ω, (f T ω - c) ^ 2 ∂P) atTop (𝓝 0))
    (hint : ∀ T > 0, Integrable (fun ω ↦ (f T ω - c) ^ 2) P) :
    TendstoInMeasure P f atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨r, _, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε2).ne' hδ.ne')
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp hr_lt.1
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp hL2) r hr0] with T hT hT_ball
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hT_ball
  have hsub : {ω | ε ≤ ‖f T ω - c‖} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ‖(f T ω - c) ^ 2‖ₑ} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    rw [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs (f T ω - c)))
  have hmarkov := mul_meas_ge_le_lintegral₀
    ((hint T hT).aestronglyMeasurable.eNorm) (ENNReal.ofReal (ε ^ 2))
  have hlint : (∫⁻ ω, ‖(f T ω - c) ^ 2‖ₑ ∂P) = ENNReal.ofReal (∫ ω, (f T ω - c) ^ 2 ∂P) := by
    have hnn : ∀ ω, 0 ≤ (f T ω - c) ^ 2 := fun _ ↦ sq_nonneg _
    simp_rw [Real.eNorm_eq_ofReal (hnn _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hint T hT) (Eventually.of_forall hnn)).symm
  have hle1 : ENNReal.ofReal (ε ^ 2) * P {ω | ε ≤ ‖f T ω - c‖} ≤
      ENNReal.ofReal (∫ ω, (f T ω - c) ^ 2 ∂P) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans_eq hlint)
  have hle2 : ENNReal.ofReal (∫ ω, (f T ω - c) ^ 2 ∂P) < ENNReal.ofReal (ε ^ 2) * δ :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)).mpr
      hT_ball).trans hr_lt.2
  exact (lt_of_mul_lt_mul_left (hle1.trans_lt hle2) zero_le).le

private lemma tendstoInMeasure_const_fun {a : ℝ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInMeasure P (fun T _ ↦ a T) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ _
  filter_upwards [(Metric.tendsto_nhds.mp ha) ε hε] with T hT
  have hemp : {ω : Ω | ε ≤ ‖a T - c‖} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    simpa [Real.dist_eq] using hT
  rw [hemp, measure_empty]
  exact zero_le

namespace IsMarkedHawkesThinning

/-- **Theorem 4.1**: for any $A \in \mathcal{X}$ and $v \ge 0$,
$$T^{-1} N(Tv, A) - v m \mathbb{Q}(A)(\|R\|_{L^1} + 1) \longrightarrow 0
  \quad \text{in } L^2(\mathbb{P}) \text{ as } T \to \infty.$$ -/
theorem tendsto_integral_sq_inv_mul_count_sub [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (htF : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun T : ℝ ↦ ∫ ω,
        (T⁻¹ * N.count (T * v) A ω -
          v * m * Q.real A * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let R1 := ∫ r in Ici 0, hawkesResolvent Q f r
  let ν_v := v * m * Q.real A * (R1 + 1)
  have hR1_nn : 0 ≤ R1 :=
    setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r
  rcases hv.eq_or_lt with rfl | hv_pos
  · have h0 : (fun T : ℝ ↦ ∫ ω,
        (T⁻¹ * N.count (T * 0) A ω -
          0 * m * Q.real A * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2 ∂P) =
        fun _ ↦ 0 := by
      ext T; simp [N.count_of_nonpos le_rfl]
    rw [h0]; exact tendsto_const_nhds
  · have hL2_v : Tendsto (fun T : ℝ ↦ 2 * v ^ 2 *
        ∫ ω, |(T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)| ^ 2 ∂P)
        atTop (𝓝 0) := by
      simpa using ((h.tendsto_integral_sq_inv_mul_centeredCount
        hm hf hf₀ hbdd hf_int hFi hFlt hH_int hA).comp
        (tendsto_id.atTop_mul_const hv_pos)).const_mul (2 * v ^ 2)
    have hbias : Tendsto (fun T : ℝ ↦
        2 * (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v) ^ 2) atTop (𝓝 0) := by
      have hb := h.tendsto_sSup_inv_mul_integral_count_sub
        hm hf hf₀ hbdd hFi hFlt htF hA hv_pos.le
      have h_at_v : Tendsto (fun T : ℝ ↦
          |T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v|) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
        refine le_csSup ?_ ⟨v, ⟨hv_pos.le, le_rfl⟩, rfl⟩
        refine ⟨Q.real A * m * (1 + R1) * v + |ν_v|, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        have hcnt_nn : 0 ≤ ∫ ω', N.count (T * u) A ω' ∂P :=
          integral_nonneg fun ω' ↦ N.count_nonneg _ _ _
        have hcnt_le : ∫ ω', N.count (T * u) A ω' ∂P ≤
            Q.real A * m * (1 + R1) * (T * u) := by
          rw [h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt hA
            (mul_nonneg hT.le hu.1)]
          have hlam_aesm : AEStronglyMeasurable
              (fun s ↦ ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P)
              (volume.restrict (Ioc 0 (T * u))) := by
            have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
              @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
                inferInstance inferInstance inferInstance
                (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun q ↦ (𝒩 q.1, q.2))
                (measurable_hawkesIntensityCfg m hf hf₀)
                (Measurable.prodMk (h.isPoissonRandomMeasure.measurable.comp measurable_fst)
                  measurable_snd)
            exact (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
              |>.restrict.congr
              (Eventually.of_forall fun s ↦ integral_congr_ae
                (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω hω ↦ (hω s).symm))
          have hlam_int : IntegrableOn
              (fun s ↦ ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P)
              (Ioc 0 (T * u)) :=
            (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m * (1 + R1))).mono'
              hlam_aesm ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω' ↦
                  hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
                exact h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s)
          have hint_le :
              ∫ s in Ioc 0 (T * u), (∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P) ≤
                m * (1 + R1) * (T * u) := by
            calc
              ∫ s in Ioc 0 (T * u), (∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P)
                  ≤ ∫ _ in Ioc 0 (T * u), m * (1 + R1) :=
                    setIntegral_mono_on hlam_int
                      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                      fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s
              _ = m * (1 + R1) * (T * u) := by
                    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                      ENNReal.toReal_ofReal (mul_nonneg hT.le hu.1), smul_eq_mul, mul_comm]
          exact (mul_le_mul_of_nonneg_left hint_le measureReal_nonneg).trans_eq (by ring)
        calc
          |T⁻¹ * (∫ ω', N.count (T * u) A ω' ∂P) -
              u * m * Q.real A * (R1 + 1)|
              ≤ |T⁻¹ * (∫ ω', N.count (T * u) A ω' ∂P)| + |u * m * Q.real A * (R1 + 1)| :=
                abs_sub _ _
          _ ≤ Q.real A * m * (1 + R1) * v + |ν_v| := by
                rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hT.le) hcnt_nn),
                  abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu.1 hm) measureReal_nonneg)
                    (add_nonneg hR1_nn zero_le_one))]
                have h1 : T⁻¹ * (∫ ω', N.count (T * u) A ω' ∂P) ≤
                    Q.real A * m * (1 + R1) * v := by
                  calc
                    T⁻¹ * (∫ ω', N.count (T * u) A ω' ∂P)
                        ≤ T⁻¹ * (Q.real A * m * (1 + R1) * (T * u)) :=
                          mul_le_mul_of_nonneg_left hcnt_le (inv_nonneg.mpr hT.le)
                    _ = Q.real A * m * (1 + R1) * u := by field_simp [hT.ne']
                    _ ≤ Q.real A * m * (1 + R1) * v :=
                          mul_le_mul_of_nonneg_left hu.2
                            (mul_nonneg (mul_nonneg measureReal_nonneg hm)
                              (add_nonneg zero_le_one hR1_nn))
                have h2 : u * m * Q.real A * (R1 + 1) ≤ |ν_v| := by
                  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hv_pos.le hm)
                    measureReal_nonneg) (add_nonneg hR1_nn zero_le_one))]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hm)
                      measureReal_nonneg) (add_nonneg hR1_nn zero_le_one)
                linarith
      simpa using (h_at_v.pow 2).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hL2_v.add hbias)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    have hcnt_int : Integrable (fun ω ↦ (centeredCount P N (T * v) A ω) ^ 2) P :=
      h.integrable_sq_centeredCount hm hf hf₀ hbdd hf_int hFi hFlt hH_int hA
        (mul_nonneg hT.le hv_pos.le)
    have hsplit (ω : Ω) :
        (T⁻¹ * N.count (T * v) A ω - ν_v) ^ 2 ≤
          2 * (v ^ 2 * |(T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)| ^ 2) +
            2 * (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v) ^ 2 := by
      have hid : T⁻¹ * N.count (T * v) A ω - ν_v =
          v * ((T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)) +
            (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v) := by
        have hTv : T * v ≠ 0 := mul_ne_zero hT.ne' hv_pos.ne'
        field_simp [hT.ne', hv_pos.ne', hTv]
        ring
      rw [hid, sq_abs]
      have h2 := two_mul_le_add_sq
        (v * ((T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)))
        (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v)
      nlinarith [sq_nonneg
        (v * ((T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)) -
          (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v)), mul_pow v
        ((T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)) 2]
    have h_l_int : Integrable (fun ω ↦ (T⁻¹ * N.count (T * v) A ω - ν_v) ^ 2) P := by
      have h_eq : (fun ω ↦ (T⁻¹ * N.count (T * v) A ω - ν_v) ^ 2) =
          fun ω ↦ (T⁻¹ * centeredCount P N (T * v) A ω +
            (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v)) ^ 2 := by
        ext ω; rw [centeredCount_def]; ring
      rw [h_eq]
      have h1 : Integrable (fun ω ↦ (T⁻¹ * centeredCount P N (T * v) A ω) ^ 2) P := by
        have hmul : (fun ω ↦ (T⁻¹ * centeredCount P N (T * v) A ω) ^ 2) =
            fun ω ↦ (T⁻¹) ^ 2 * (centeredCount P N (T * v) A ω) ^ 2 := by ext ω; ring
        rw [hmul]; exact hcnt_int.const_mul _
      have h2 : Integrable (fun ω ↦ centeredCount P N (T * v) A ω) P := by
        have heq_c : centeredCount P N (T * v) A =
            fun ω ↦ N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P :=
          funext (centeredCount_def P N (T * v) A)
        rw [heq_c]
        exact (h.integrable_count hm hf hf₀ hbdd hFi hFlt hA (mul_nonneg hT.le hv_pos.le)).sub
          (integrable_const _)
      have h3 : (fun ω ↦ (T⁻¹ * centeredCount P N (T * v) A ω +
          (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v)) ^ 2) =
          fun ω ↦ (T⁻¹ * centeredCount P N (T * v) A ω) ^ 2 +
            (2 * T⁻¹ * (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v)) *
              centeredCount P N (T * v) A ω +
            (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v) ^ 2 := by
        ext ω; ring
      rw [h3]
      exact (h1.add (h2.const_mul _)).add (integrable_const _)
    have h_abs_int : Integrable (fun ω ↦
        |(T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)| ^ 2) P := by
      have heq : (fun ω ↦ |(T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)| ^ 2) =
          fun ω ↦ ((T * v)⁻¹) ^ 2 * (centeredCount P N (T * v) A ω) ^ 2 := by
        ext ω; rw [sq_abs, mul_pow, centeredCount_def]
      rw [heq]; exact hcnt_int.const_mul _
    calc
      ∫ ω, (T⁻¹ * N.count (T * v) A ω -
          v * m * Q.real A * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2 ∂P
          ≤ ∫ ω, (2 * (v ^ 2 *
              |(T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)| ^ 2) +
              2 * (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v) ^ 2) ∂P :=
            integral_mono h_l_int
              (((h_abs_int.const_mul (v ^ 2)).const_mul 2).add (integrable_const _))
              fun ω ↦ by dsimp only [ν_v]; exact hsplit ω
      _ = 2 * v ^ 2 *
            (∫ ω, |(T * v)⁻¹ * (N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P)| ^ 2 ∂P) +
            2 * (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v) ^ 2 := by
          rw [integral_add ((h_abs_int.const_mul (v ^ 2)).const_mul 2) (integrable_const _),
            integral_const_mul (2 : ℝ), integral_const_mul (v ^ 2),
            integral_const, probReal_univ, one_smul]
          ring

/-- **Theorem 4.1 (in probability)**: for any $A \in \mathcal{X}$ and $v \ge 0$,
$$T^{-1} N(Tv, A) \longrightarrow v m \mathbb{Q}(A)(\|R\|_{L^1} + 1) \quad \text{in } \mathbb{P}
  \text{ as } T \to \infty.$$ -/
theorem tendstoInMeasure_inv_mul_count_sub [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (htF : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {v : ℝ} (hv : 0 ≤ v) :
    TendstoInMeasure P (fun T ω ↦ T⁻¹ * N.count (T * v) A ω) atTop
      (fun _ ↦ v * m * Q.real A * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) := by
  let ν_v := v * m * Q.real A * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)
  refine tendstoInMeasure_of_tendsto_integral_sq
    (h.tendsto_integral_sq_inv_mul_count_sub hm hf hf₀ hbdd hf_int hFi hFlt htF hH_int hA hv)
    (fun T hT ↦ ?_)
  have hcnt_int : Integrable (fun ω ↦ (centeredCount P N (T * v) A ω) ^ 2) P :=
    h.integrable_sq_centeredCount hm hf hf₀ hbdd hf_int hFi hFlt hH_int hA
      (mul_nonneg hT.le hv)
  have h1 : Integrable (fun ω ↦ (T⁻¹ * centeredCount P N (T * v) A ω) ^ 2) P := by
    have hmul : (fun ω ↦ (T⁻¹ * centeredCount P N (T * v) A ω) ^ 2) =
        fun ω ↦ (T⁻¹) ^ 2 * (centeredCount P N (T * v) A ω) ^ 2 := by ext ω; ring
    rw [hmul]; exact hcnt_int.const_mul _
  have h2 : Integrable (fun ω ↦ centeredCount P N (T * v) A ω) P := by
    have heq_c : centeredCount P N (T * v) A =
        fun ω ↦ N.count (T * v) A ω - ∫ ω', N.count (T * v) A ω' ∂P :=
      funext (centeredCount_def P N (T * v) A)
    rw [heq_c]
    exact (h.integrable_count hm hf hf₀ hbdd hFi hFlt hA (mul_nonneg hT.le hv)).sub
      (integrable_const _)
  have h3 : (fun ω ↦ (T⁻¹ * N.count (T * v) A ω - ν_v) ^ 2) =
      fun ω ↦ (T⁻¹ * centeredCount P N (T * v) A ω) ^ 2 +
        (2 * T⁻¹ * (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v)) *
          centeredCount P N (T * v) A ω +
        (T⁻¹ * (∫ ω', N.count (T * v) A ω' ∂P) - ν_v) ^ 2 := by
    ext ω; rw [centeredCount_def]; ring
  rw [h3]
  exact (h1.add (h2.const_mul _)).add (integrable_const _)

private lemma aestronglyMeasurable_sSup_Icc_sq_of_rightCont {u : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) P)
    (hu_rc : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ContinuousWithinAt (fun s ↦ u s ω) (Ici t) t)
    (hu_bdd : ∀ᵐ ω ∂P, BddAbove ((fun t ↦ (u t ω) ^ 2) '' Icc 0 T)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ (u t ω) ^ 2) '' Icc 0 T)) P := by
  let τ (n j : ℕ) : ℝ := dyadicGrid T n (min j (2 ^ n))
  let S (n : ℕ) (ω : Ω) : ℝ :=
    partialSups (fun j ↦ ‖u (τ n j) ω‖) (2 ^ n) ^ 2
  have hS_sm (n : ℕ) : AEStronglyMeasurable (S n) P := by
    have h1 : AEStronglyMeasurable (fun ω ↦ partialSups (fun j ↦ ‖u (τ n j) ω‖) (2 ^ n)) P := by
      have hrec : ∀ k : ℕ,
          AEStronglyMeasurable (fun ω ↦ partialSups (fun j ↦ ‖u (τ n j) ω‖) k) P := by
        intro k
        induction k with
        | zero =>
          have h0 : (fun ω ↦ partialSups (fun j ↦ ‖u (τ n j) ω‖) 0) = fun ω ↦ ‖u (τ n 0) ω‖ :=
            funext fun _ ↦ partialSups_zero _
          rw [h0]
          exact (hu_meas (τ n 0) (dyadicGrid_mem_Icc hT n (min_le_right 0 (2 ^ n)))).norm
        | succ k ih =>
          have hstep : (fun ω ↦ partialSups (fun j ↦ ‖u (τ n j) ω‖) (k + 1)) =
              (fun ω ↦ partialSups (fun j ↦ ‖u (τ n j) ω‖) k) ⊔
                (fun ω ↦ ‖u (τ n (k + 1)) ω‖) :=
            funext fun _ ↦ partialSups_succ _ k
          rw [hstep]
          exact ih.sup
            (hu_meas (τ n (k + 1)) (dyadicGrid_mem_Icc hT n (min_le_right (k + 1) (2 ^ n)))).norm
      exact hrec (2 ^ n)
    exact h1.pow 2
  have hae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ S n ω) atTop (𝓝 (sSup ((fun t ↦ (u t ω) ^ 2) '' Icc 0 T))) := by
    filter_upwards [hu_rc, hu_bdd] with ω hrc hbdd_ω
    let s (n : ℕ) : ℝ := partialSups (fun j ↦ ‖u (τ n j) ω‖) (2 ^ n)
    let U_sup : ℝ := sSup ((fun t ↦ (u t ω) ^ 2) '' Icc 0 T)
    have hs_nn (n : ℕ) : 0 ≤ s n :=
      (norm_nonneg _).trans (le_partialSups (fun j ↦ ‖u (τ n j) ω‖) (2 ^ n))
    have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
      dsimp only [s]; rw [partialSups_apply, partialSups_apply]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hstep : τ n j = τ (n + 1) (2 * j) := by
        dsimp only [τ]; rw [dyadicGrid_def, dyadicGrid_def, pow_succ' 2 n, Nat.mul_min_mul_left,
          Nat.cast_mul, Nat.cast_ofNat, pow_succ']
        ring
      rw [hstep]
      exact Finset.le_sup' (f := fun i ↦ ‖u (τ (n + 1) i) ω‖)
        (by simp only [Finset.mem_Iic, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
    have hSn_le (n : ℕ) : S n ω ≤ U_sup := by
      change s n ^ 2 ≤ U_sup
      dsimp only [s]; rw [partialSups_apply]
      obtain ⟨j₀, _, hsup_eq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Iic (2 ^ n))
        Finset.nonempty_Iic (fun j ↦ ‖u (τ n j) ω‖)
      rw [hsup_eq, Real.norm_eq_abs, sq_abs]
      exact le_csSup hbdd_ω ⟨τ n j₀, dyadicGrid_mem_Icc hT n (min_le_right j₀ (2 ^ n)), rfl⟩
    have hbdd_seq : BddAbove (range fun n : ℕ ↦ S n ω) :=
      ⟨U_sup, by rintro _ ⟨n, rfl⟩; exact hSn_le n⟩
    have hU_le : U_sup ≤ ⨆ n : ℕ, S n ω := by
      refine csSup_le ⟨(u 0 ω) ^ 2, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with hteq | htT
      · rw [hteq]
        have h1 : ‖u (τ 0 (2 ^ 0)) ω‖ ≤ s 0 := le_partialSups (fun j ↦ ‖u (τ 0 j) ω‖) (2 ^ 0)
        have hlast : τ 0 (2 ^ 0) = T := by dsimp [τ]; rw [min_self, dyadicGrid_def]; simp
        have h2 : (u T ω) ^ 2 = ‖u (τ 0 (2 ^ 0)) ω‖ ^ 2 := by
          rw [hlast, Real.norm_eq_abs, sq_abs]
        exact (h2 ▸ pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_ciSup hbdd_seq 0)
      · have hT_pos : 0 < T := ht.1.trans_lt htT
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp ((hrc t ht).pow 2) ε hε
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hT_pos) (by norm_num : (2 : ℝ)⁻¹ < 1)
        let step : ℝ := (2 : ℝ)⁻¹ ^ n * T
        have hstep_pos : 0 < step := mul_pos (by positivity) hT_pos
        have ht_div_lt : t / step < ((2 ^ n : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ hstep_pos]
          have hprod : (2 : ℝ) ^ n * step = T := by
            dsimp [step]; rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero n (two_ne_zero' ℝ))]
          linarith
        let k : ℕ := ⌊t / step⌋₊ + 1
        have hk_le : k ≤ 2 ^ n :=
          Nat.succ_le_of_lt ((Nat.floor_lt (div_nonneg ht.1 hstep_pos.le)).mpr ht_div_lt)
        have ht_lt_k : t < (k : ℝ) * step := (div_lt_iff₀ hstep_pos).mp
          (by dsimp [k]; push_cast; exact Nat.lt_floor_add_one (t / step))
        have hk_sub : (k : ℝ) * step - t ≤ step := by
          have hle1 := (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg ht.1 hstep_pos.le))
          dsimp [k]; push_cast; linarith
        have hτk : τ n k = (k : ℝ) * step := by
          dsimp [τ, step]; rw [min_eq_left hk_le, dyadicGrid_def]; ring
        have hdist : dist (τ n k) t < δ := by
          rw [Real.dist_eq, hτk, abs_of_nonneg (by linarith)]
          exact hk_sub.trans_lt ((lt_div_iff₀ hT_pos).mp hn)
        have hval := abs_lt.mp (by simpa [Real.dist_eq] using hclose (hτk ▸ ht_lt_k.le) hdist)
        have hk_U : (u (τ n k) ω) ^ 2 ≤ ⨆ m : ℕ, S m ω := by
          have hle_sup : ‖u (τ n k) ω‖ ≤ s n := by
            dsimp only [s]; rw [partialSups_apply]
            exact Finset.le_sup' (f := fun j ↦ ‖u (τ n j) ω‖) (Finset.mem_Iic.mpr hk_le)
          exact ((by simpa [Real.norm_eq_abs, sq_abs] using
            pow_le_pow_left₀ (norm_nonneg _) hle_sup 2 : (u (τ n k) ω) ^ 2 ≤ S n ω)).trans
            (le_ciSup hbdd_seq n)
        linarith [hval.1]
    have hlim_eq : (⨆ n : ℕ, S n ω) = U_sup := le_antisymm (ciSup_le hSn_le) hU_le
    change Tendsto (fun n ↦ S n ω) atTop (𝓝 U_sup)
    rw [← hlim_eq]
    exact tendsto_atTop_ciSup (fun i j hij ↦ pow_le_pow_left₀ (hs_nn i) (hs_mono hij) 2) hbdd_seq
  exact aestronglyMeasurable_of_tendsto_ae atTop hS_sm hae_lim

private lemma integrable_and_integral_sSup_Icc_sq_centeredCount_unit_le [IsProbabilityMeasure P]
    {Q : Measure Unit} [IsProbabilityMeasure Q] {f : ℝ × Unit → ℝ}
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    {N : MarkedPointProcess Ω Unit} {𝒩 : Ω → Measure (ℝ × (Unit × ℝ))}
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω ↦ sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T)) P ∧
    ∫ ω, sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T) ∂P ≤
      4 * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) ^ 3 * m * T := by
  let R := hawkesResolvent Q f
  let R1 := ∫ r in Ici 0, R r
  let M : ℝ → Ω → ℝ := fun t ω ↦ compensatedCount Q m f N t univ ω
  let M_sup : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ (M s ω) ^ 2) '' Icc 0 T)
  have hR₀ : ∀ r ≥ 0, 0 ≤ R r := fun r _ ↦ hawkesResolvent_nonneg Q f r
  have hRi : IntegrableOn R (Ici 0) := integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt
  have hR1_nn : 0 ≤ R1 := setIntegral_nonneg measurableSet_Ici hR₀
  have hQ_univ : Q.real univ = 1 := by simp [Measure.real]
  rcases hbdd with ⟨B, hB⟩
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ t x, f (t, x) ≤ B₀ := fun t x ↦ (hB t x).trans (le_max_left B 0)
  have hR_bdd : ∀ s : ℝ, R s ≤ B₀ / (1 - ∫ r in Ici 0, hawkesMeanKernel Q f r) :=
    hawkesResolvent_le_of_bdd hf hf₀ hFi hFlt hB'
  -- Continuity of the deterministic mean count `t ↦ ∫ ω', N.count t univ ω' ∂P` on `[0, T + 1]`
  have hmean_cont : ContinuousOn (fun t : ℝ ↦ ∫ ω', N.count t univ ω' ∂P) (Icc 0 (T + 1)) := by
    let g_mean : ℝ → ℝ := fun s ↦ m * (1 + ∫ r in Icc 0 s, R (s - r))
    have hT1 : 0 ≤ T + 1 := by linarith
    have hg_meas : Measurable g_mean := by
      have hconv_eq : (fun s : ℝ ↦ ∫ r in Icc 0 s, R (s - r)) =
          fun s ↦ ∫ r, (if 0 ≤ r ∧ r ≤ s then R (s - r) else 0) ∂volume := by
        ext s; rw [← integral_indicator measurableSet_Icc]; congr 1; ext r
        simp [indicator_apply, mem_Icc]
      have hind : Measurable (fun q : ℝ × ℝ ↦ if 0 ≤ q.1 ∧ q.1 ≤ q.2 then R (q.2 - q.1) else 0) :=
        Measurable.ite
          ((measurableSet_Ici.preimage measurable_fst).inter
            (measurableSet_le measurable_fst measurable_snd))
          ((measurable_hawkesResolvent hf).comp (measurable_snd.sub measurable_fst))
          measurable_const
      change Measurable (fun s ↦ m * (1 + (fun s ↦ ∫ r in Icc 0 s, R (s - r)) s))
      rw [hconv_eq]
      exact measurable_const.mul
        (measurable_const.add hind.stronglyMeasurable.integral_prod_left'.measurable)
    have hg_bdd : ∀ s ∈ uIcc (0 : ℝ) (T + 1), ‖g_mean s‖ ≤ m * (1 + R1) := by
      intro s hs
      rw [uIcc_of_le hT1] at hs
      have hnn : 0 ≤ g_mean s := mul_nonneg hm
        (add_nonneg zero_le_one
          (setIntegral_nonneg measurableSet_Icc fun r hr ↦ hR₀ _ (sub_nonneg.mpr hr.2)))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hm
      dsimp only [R1]
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ici,
        ← integral_sub_left_eq_self _ volume s]
      refine integral_mono_of_nonneg (Eventually.of_forall fun r ↦ by
          dsimp only
          by_cases hr : s - r ∈ Icc 0 s
          · rw [indicator_of_mem hr, sub_sub_cancel]; exact hR₀ r (by linarith [hr.2])
          · simp [indicator_of_notMem hr])
        (hRi.integrable_indicator measurableSet_Ici) (Eventually.of_forall fun r ↦ ?_)
      dsimp only
      by_cases hr : s - r ∈ Icc 0 s
      · rw [indicator_of_mem hr,
          indicator_of_mem (show r ∈ Ici 0 by simp only [mem_Ici]; linarith [hr.2]),
          sub_sub_cancel]
      · rw [indicator_of_notMem hr]
        exact indicator_nonneg (fun x hx ↦ hR₀ x hx) r
    have hg_int_ioc : IntegrableOn g_mean (Ioc 0 (T + 1)) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m * (1 + R1))).mono'
        hg_meas.aestronglyMeasurable.restrict
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          hg_bdd s (uIcc_of_le hT1 ▸ Ioc_subset_Icc_self hs))
    have hg_int : IntervalIntegrable g_mean volume 0 (T + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT1).mpr hg_int_ioc
    have hprim := intervalIntegral.continuousOn_primitive_interval' hg_int
      (left_mem_uIcc (a := (0 : ℝ)) (b := T + 1))
    rw [uIcc_of_le hT1] at hprim
    refine hprim.congr fun t ht ↦ ?_
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1,
      h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt
        MeasurableSet.univ ht.1, hQ_univ, one_mul, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦
      h.integral_hawkesIntensity_eq_resolvent hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt hs.1
  -- Samplewise bound and regularity on `[0, T]`
  have hae_pw : ∀ᵐ ω ∂P,
      0 ≤ M_sup ω ∧
      sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T) ≤ (1 + R1) ^ 2 * M_sup ω ∧
      (∀ t ∈ Icc 0 T, ContinuousWithinAt (fun s ↦ centeredCount P N s univ ω) (Ici t) t) ∧
      BddAbove ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T) := by
    filter_upwards [h.ae_explosionTime_eq_top] with ω hexp
    have hlam_bdd {s : ℝ} (hs : s ∈ Icc 0 T) :
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ≤ m + B₀ * N.count T univ ω := by
      rw [hawkesIntensityOfMeasure_of_nonneg m f _ hs.1]
      refine add_le_add le_rfl ?_
      have hsub_s : Ioo 0 s ×ˢ (univ : Set Unit) ⊆ Ioc 0 T ×ˢ univ :=
        prod_mono (fun u hu ↦ ⟨hu.1, hu.2.le.trans hs.2⟩) Subset.rfl
      have hfin_T : (N.pointMeasure ω) (Ioc 0 T ×ˢ univ) < ⊤ :=
        N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top T univ hexp
      have hfin_s : (N.pointMeasure ω) (Ioo 0 s ×ˢ univ) < ⊤ :=
        (measure_mono hsub_s).trans_lt hfin_T
      have hint_s : IntegrableOn (fun p : ℝ × Unit ↦ f (s - p.1, p.2))
          (Ioo 0 s ×ˢ univ) (N.pointMeasure ω) :=
        (integrableOn_const (hs := hfin_s.ne) (C := B₀)).mono'
          (hf.comp ((measurable_const.sub measurable_fst).prodMk
            measurable_snd)).aestronglyMeasurable.restrict
          ((ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun p _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ _ _)]; exact hB' _ _)
      calc
        ∫ p in Ioo 0 s ×ˢ univ, f (s - p.1, p.2) ∂(N.pointMeasure ω)
            ≤ ∫ _ in Ioo 0 s ×ˢ univ, B₀ ∂(N.pointMeasure ω) :=
              setIntegral_mono_on hint_s (integrableOn_const (hs := hfin_s.ne))
                (measurableSet_Ioo.prod MeasurableSet.univ) fun p _ ↦ hB' _ _
        _ = B₀ * (N.pointMeasure ω).real (Ioo 0 s ×ˢ univ) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ B₀ * N.count T univ ω :=
              mul_le_mul_of_nonneg_left
                (by rw [MarkedPointProcess.count_def]; exact measureReal_mono hsub_s hfin_T.ne) hB₀
    let B_M : ℝ := N.count T univ ω + (m + B₀ * N.count T univ ω) * T
    have hBM_nn : 0 ≤ B_M := by
      dsimp only [B_M]
      exact add_nonneg (N.count_nonneg T univ ω)
        (mul_nonneg (add_nonneg hm (mul_nonneg hB₀ (N.count_nonneg T univ ω))) hT)
    have hM_bdd : BddAbove ((fun s ↦ (M s ω) ^ 2) '' Icc 0 T) := by
      refine ⟨B_M ^ 2, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hcnt_le : N.count s univ ω ≤ N.count T univ ω := by
        rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
        exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right hs.2) Subset.rfl)
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top T univ hexp).ne
      have hint_lam_le : ∫ u in Ioc 0 s, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u ≤
          (m + B₀ * N.count T univ ω) * T := by
        have hlam_m : Measurable (hawkesIntensityOfMeasure m f (N.pointMeasure ω)) := by
          have : SFinite (N.pointMeasure ω) := ⟨⟨_, fun n ↦ by
            cases N.mark n ω <;> dsimp <;> first | infer_instance | split_ifs <;> infer_instance,
            N.pointMeasure_def ω⟩⟩
          exact (measurable_hawkesIntensityOfKernel m hf hf₀
            (ProbabilityTheory.Kernel.const Unit (N.pointMeasure ω))).comp
            ((measurable_const (a := ())).prodMk measurable_id)
        have hlam_i : IntegrableOn (hawkesIntensityOfMeasure m f (N.pointMeasure ω)) (Ioc 0 s) :=
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m + B₀ * N.count T univ ω)).mono'
            hlam_m.aestronglyMeasurable.restrict
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hawkesIntensityOfMeasure_nonneg hm hf₀ _ u)]
              exact hlam_bdd ⟨hu.1.le, hu.2.trans hs.2⟩)
        calc
          ∫ u in Ioc 0 s, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u
              ≤ ∫ _ in Ioc 0 s, (m + B₀ * N.count T univ ω) :=
                setIntegral_mono_on hlam_i (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  measurableSet_Ioc fun u hu ↦ hlam_bdd ⟨hu.1.le, hu.2.trans hs.2⟩
          _ = (m + B₀ * N.count T univ ω) * s := by
                rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                  ENNReal.toReal_ofReal hs.1, smul_eq_mul, mul_comm]
          _ ≤ (m + B₀ * N.count T univ ω) * T :=
                mul_le_mul_of_nonneg_left hs.2
                  (add_nonneg hm (mul_nonneg hB₀ (N.count_nonneg T univ ω)))
      have habs : |M s ω| ≤ B_M := by
        dsimp only [M]; rw [compensatedCount_def, hQ_univ, one_mul]
        calc
          |N.count s univ ω - ∫ u in Ioc 0 s, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u|
              ≤ |N.count s univ ω| +
                  |∫ u in Ioc 0 s, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u| :=
                abs_sub _ _
          _ ≤ B_M := by
                rw [abs_of_nonneg (N.count_nonneg s univ ω),
                  abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun u _ ↦
                    hawkesIntensityOfMeasure_nonneg hm hf₀ _ u)]
                dsimp only [B_M]; linarith
      dsimp only
      exact (sq_abs (M s ω)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hMsup_nn : 0 ≤ M_sup ω := by
      have h0 : (M 0 ω) ^ 2 ≤ M_sup ω := le_csSup hM_bdd ⟨0, ⟨le_rfl, hT⟩, rfl⟩
      exact (sq_nonneg _).trans h0
    have hM_m : Measurable (fun s ↦ M s ω) := by
      dsimp only [M]; simp_rw [compensatedCount_def, hQ_univ, one_mul]
      have hcnt_m : Measurable (fun s ↦ N.count s univ ω) :=
        (Monotone.measurable fun a b hab ↦ by
          rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
          exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right hab) Subset.rfl)
            ((measure_mono (prod_mono (Ioc_subset_Ioc_right (le_max_left b 0))
              Subset.rfl)).trans_lt
              (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top
                (max b 0) univ hexp)).ne)
      have hlam_m : Measurable (hawkesIntensityOfMeasure m f (N.pointMeasure ω)) := by
        have : SFinite (N.pointMeasure ω) := ⟨⟨_, fun n ↦ by
          cases N.mark n ω <;> dsimp <;>
            first | infer_instance | split_ifs <;> infer_instance,
          N.pointMeasure_def ω⟩⟩
        exact (measurable_hawkesIntensityOfKernel m hf hf₀
          (ProbabilityTheory.Kernel.const Unit (N.pointMeasure ω))).comp
          ((measurable_const (a := ())).prodMk measurable_id)
      have hint_m : Measurable (fun s ↦
          ∫ u in Ioc 0 s, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) := by
        have heq : (fun s ↦ ∫ u in Ioc 0 s,
            hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) =
            fun s ↦ ∫ u, (if 0 < u ∧ u ≤ s then
              hawkesIntensityOfMeasure m f (N.pointMeasure ω) u else 0) ∂volume := by
          ext s; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext u
          simp [indicator_apply, mem_Ioc]
        have hind : Measurable (fun q : ℝ × ℝ ↦ if 0 < q.1 ∧ q.1 ≤ q.2 then
            hawkesIntensityOfMeasure m f (N.pointMeasure ω) q.1 else 0) :=
          Measurable.ite
            ((measurableSet_Ioi.preimage measurable_fst).inter
              (measurableSet_le measurable_fst measurable_snd))
            (hlam_m.comp measurable_fst) measurable_const
        rw [heq]; exact hind.stronglyMeasurable.integral_prod_left'.measurable
      exact hcnt_m.sub hint_m
    have hpt_n_le (t : ℝ) (ht : t ∈ Icc 0 T) :
        (centeredCount P N t univ ω) ^ 2 ≤ (1 + R1) ^ 2 * M_sup ω := by
      have hres := centeredCount_eq_innovation_add_resolvent hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt
        h MeasurableSet.univ ht.1 hexp
      have hres_M : centeredCount P N t univ ω = M t ω + halfLineConv R (fun s ↦ M s ω) t := by
        rw [hres, hawkesInnovation_unit_eq_compensatedCount, halfLineConv_apply, halfLineConv_apply]
        congr 1; refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        rw [hawkesInnovation_unit_eq_compensatedCount]
      have hM_s_le (s : ℝ) (hs : s ∈ Icc 0 T) : |M s ω| ≤ Real.sqrt (M_sup ω) := by
        have hsq : (M s ω) ^ 2 ≤ M_sup ω := le_csSup hM_bdd ⟨s, hs, rfl⟩
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
      have habs_n : |centeredCount P N t univ ω| ≤ (1 + R1) * Real.sqrt (M_sup ω) := by
        calc
          |centeredCount P N t univ ω|
              ≤ |M t ω| + ∫ y in Icc 0 t, R y * |M (t - y) ω| := by
                rw [hres_M, halfLineConv_apply]
                calc
                  |M t ω + ∫ y in Icc 0 t, R y * M (t - y) ω|
                      ≤ |M t ω| + |∫ y in Icc 0 t, R y * M (t - y) ω| := abs_add_le _ _
                  _ ≤ |M t ω| + ∫ y in Icc 0 t, ‖R y * M (t - y) ω‖ :=
                        add_le_add le_rfl
                          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _))
                  _ = |M t ω| + ∫ y in Icc 0 t, R y * |M (t - y) ω| := by
                        congr 1; refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
                        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR₀ y hy.1)]
          _ ≤ Real.sqrt (M_sup ω) + (∫ y in Icc 0 t, R y) * Real.sqrt (M_sup ω) := by
                refine add_le_add (hM_s_le t ht) ?_
                have hconst_i : IntegrableOn (fun y ↦ R y * Real.sqrt (M_sup ω)) (Icc 0 t) :=
                  (hRi.mono_set Icc_subset_Ici_self).mul_const _
                have hint_y : IntegrableOn (fun y ↦ R y * |M (t - y) ω|) (Icc 0 t) :=
                  hconst_i.mono'
                    (((measurable_hawkesResolvent hf).mul
                      ((hM_m.comp (measurable_const.sub measurable_id)).norm)).aestronglyMeasurable
                      |>.restrict)
                    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
                      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR₀ y hy.1), abs_abs]
                      exact mul_le_mul_of_nonneg_left
                        (hM_s_le (t - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, ht.2]⟩)
                        (hR₀ y hy.1))
                calc
                  ∫ y in Icc 0 t, R y * |M (t - y) ω|
                      ≤ ∫ y in Icc 0 t, R y * Real.sqrt (M_sup ω) :=
                        setIntegral_mono_on hint_y hconst_i measurableSet_Icc fun y hy ↦
                          mul_le_mul_of_nonneg_left
                            (hM_s_le (t - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, ht.2]⟩)
                            (hR₀ y hy.1)
                  _ = (∫ y in Icc 0 t, R y) * Real.sqrt (M_sup ω) := integral_mul_const _ _
          _ ≤ (1 + R1) * Real.sqrt (M_sup ω) := by
                have hR_le : ∫ y in Icc 0 t, R y ≤ R1 :=
                  setIntegral_mono_set hRi
                    ((ae_restrict_mem measurableSet_Ici).mono fun y hy ↦ hR₀ y hy)
                    (Eventually.of_forall fun y hy ↦ hy.1)
                nlinarith [Real.sqrt_nonneg (M_sup ω)]
      calc
        (centeredCount P N t univ ω) ^ 2
            ≤ ((1 + R1) * Real.sqrt (M_sup ω)) ^ 2 :=
              (sq_abs (centeredCount P N t univ ω)).symm.trans_le
                (pow_le_pow_left₀ (abs_nonneg _) habs_n 2)
        _ = (1 + R1) ^ 2 * M_sup ω := by rw [mul_pow, Real.sq_sqrt hMsup_nn]
    refine ⟨hMsup_nn, csSup_le ⟨(centeredCount P N 0 univ ω) ^ 2, 0, ⟨le_rfl, hT⟩, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hpt_n_le t ht), ?_, ?_⟩
    · intro t ht
      have hcnt_rc : ContinuousWithinAt (fun s ↦ N.count s univ ω) (Ici t) t :=
        N.continuousWithinAt_Ici_count t univ hexp
      have hm_rc : ContinuousWithinAt (fun s ↦ ∫ ω', N.count s univ ω' ∂P) (Ici t) t :=
        (hmean_cont.continuousWithinAt ⟨ht.1, by linarith [ht.2]⟩).mono_left
          (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr ⟨Ioo (-1) (T + 1), isOpen_Ioo,
            ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            fun u hu ↦ ⟨ht.1.trans hu.2, hu.1.2.le⟩⟩))
      have heq_s : (fun s ↦ centeredCount P N s univ ω) =
          fun s ↦ N.count s univ ω - ∫ ω', N.count s univ ω' ∂P :=
        funext fun s ↦ centeredCount_def P N s univ ω
      rw [heq_s]; exact hcnt_rc.sub hm_rc
    · refine ⟨(1 + R1) ^ 2 * M_sup ω, ?_⟩
      rintro _ ⟨t, ht, rfl⟩; exact hpt_n_le t ht
  have hn_sup_aesm : AEStronglyMeasurable
      (fun ω ↦ sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T)) P :=
    aestronglyMeasurable_sSup_Icc_sq_of_rightCont hT
      (fun t ht ↦ by
        have heq_c : centeredCount P N t univ =
            fun ω ↦ N.count t univ ω - ∫ ω', N.count t univ ω' ∂P :=
          funext (centeredCount_def P N t univ)
        rw [heq_c]
        exact ((h.integrable_count hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt
          MeasurableSet.univ ht.1).sub (integrable_const _)).aestronglyMeasurable)
      (hae_pw.mono fun _ hω ↦ hω.2.2.1) (hae_pw.mono fun _ hω ↦ hω.2.2.2)
  have hMsup_int : Integrable M_sup P :=
    (h.integrable_and_integral_sSup_Icc_sq_compensatedCount_le hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt
      MeasurableSet.univ hT).1
  have hn_sup_int : Integrable
      (fun ω ↦ sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T)) P :=
    (hMsup_int.const_mul ((1 + R1) ^ 2)).mono' hn_sup_aesm
      (hae_pw.mono fun ω hω ↦ by
        have hnn : 0 ≤ sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T) :=
          (sq_nonneg _).trans (le_csSup hω.2.2.2 ⟨0, ⟨le_rfl, hT⟩, rfl⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hω.2.1)
  refine ⟨hn_sup_int, ?_⟩
  calc
    ∫ ω, sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T) ∂P
        ≤ ∫ ω, (1 + R1) ^ 2 * M_sup ω ∂P :=
          integral_mono_ae hn_sup_int (hMsup_int.const_mul _) (hae_pw.mono fun _ hω ↦ hω.2.1)
    _ = (1 + R1) ^ 2 * ∫ ω, M_sup ω ∂P := integral_const_mul _ _
    _ ≤ (1 + R1) ^ 2 * (4 * (Q.real univ * m * (1 + R1) * T)) :=
          mul_le_mul_of_nonneg_left
            (h.integral_sSup_Icc_sq_compensatedCount_le hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt
              MeasurableSet.univ hT) (sq_nonneg _)
    _ = 4 * (1 + R1) ^ 3 * m * T := by rw [hQ_univ]; ring

/-- **Remark 4.2, maximal $L^2$ bound on a singleton mark space**:
when $\mathcal{X} = \mathrm{Unit}$, $J(\cdot, \mathrm{univ}) = M(\cdot, \mathrm{univ})$ so
$$\mathbb{E}\left[\sup_{t \in [0, T]} |n(t, \mathrm{univ})|^2\right] \le
  4 (1 + \|R\|_{L^1})^3 m T.$$ -/
theorem integral_sSup_Icc_sq_centeredCount_unit_le [IsProbabilityMeasure P]
    {Q : Measure Unit} [IsProbabilityMeasure Q] {f : ℝ × Unit → ℝ}
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    {N : MarkedPointProcess Ω Unit} {𝒩 : Ω → Measure (ℝ × (Unit × ℝ))}
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 T) ∂P ≤
      4 * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) ^ 3 * m * T :=
  (h.integrable_and_integral_sSup_Icc_sq_centeredCount_unit_le hm hf hf₀ hbdd hFi hFlt hT).2

/-- **Remark 4.2 (`(4.3)`), maximal $L^2(\mathbb{P})$ convergence of centered counts on a
singleton mark space**: when $\mathcal{X} = \mathrm{Unit}$, for every $b \ge 0$,
$$\mathbb{E}\left[\sup_{v \in [0, b]}
  \left(T^{-1}\left|N(Tv, \mathrm{univ}) - \mathbb{E}[N(Tv, \mathrm{univ})]\right|\right)^2\right]
  \longrightarrow 0 \quad \text{as } T \to \infty.$$ -/
theorem tendsto_integral_sSup_Icc_sq_inv_mul_centeredCount_unit [IsProbabilityMeasure P]
    {Q : Measure Unit} [IsProbabilityMeasure Q] {f : ℝ × Unit → ℝ}
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    {N : MarkedPointProcess Ω Unit} {𝒩 : Ω → Measure (ℝ × (Unit × ℝ))}
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun T : ℝ ↦ ∫ ω, sSup ((fun v ↦
        (T⁻¹ * centeredCount P N (T * v) univ ω) ^ 2) '' Icc 0 b) ∂P)
      atTop (𝓝 0) := by
  let R1 := ∫ r in Ici 0, hawkesResolvent Q f r
  let C_max : ℝ := 4 * (1 + R1) ^ 3 * m * b
  have hupper_lim : Tendsto (fun T : ℝ ↦ C_max * T⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hae_eq {T : ℝ} (hT : 0 < T) :
      (fun ω ↦ sSup ((fun v ↦ (T⁻¹ * centeredCount P N (T * v) univ ω) ^ 2) '' Icc 0 b)) =ᵐ[P]
        fun ω ↦ (T⁻¹) ^ 2 *
          sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 (T * b)) := by
    filter_upwards [h.ae_explosionTime_eq_top] with ω hexp
    let S : Set ℝ := (fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 (T * b)
    have hS_ne : S.Nonempty := ⟨(centeredCount P N 0 univ ω) ^ 2, 0, ⟨le_rfl, mul_nonneg hT.le hb⟩,
      rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨(N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P) ^ 2, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hcnt_le : N.count t univ ω ≤ N.count (T * b) univ ω := by
        rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
        exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl)
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (T * b) univ hexp).ne
      have hint_le : ∫ ω', N.count t univ ω' ∂P ≤ ∫ ω', N.count (T * b) univ ω' ∂P := by
        refine integral_mono_ae
          (h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ ht.1)
          (h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ (mul_nonneg hT.le hb)) ?_
        filter_upwards [h.ae_explosionTime_eq_top] with ω' hexp'
        rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
        exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl)
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (T * b) univ hexp').ne
      have habs : |centeredCount P N t univ ω| ≤
          N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P := by
        rw [centeredCount_def]
        calc
          |N.count t univ ω - ∫ ω', N.count t univ ω' ∂P|
              ≤ |N.count t univ ω| + |∫ ω', N.count t univ ω' ∂P| := abs_sub _ _
          _ ≤ N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P := by
                rw [abs_of_nonneg (N.count_nonneg t univ ω),
                  abs_of_nonneg (integral_nonneg fun ω' ↦ N.count_nonneg t univ ω')]
                exact add_le_add hcnt_le hint_le
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have himg_eq :
        ((fun v ↦ (T⁻¹ * centeredCount P N (T * v) univ ω) ^ 2) '' Icc 0 b) =
          ((fun y ↦ (T⁻¹) ^ 2 * y) '' S) := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(centeredCount P N (T * v) univ ω) ^ 2,
          ⟨T * v, ⟨mul_nonneg hT.le hv.1, mul_le_mul_of_nonneg_left hv.2 hT.le⟩, rfl⟩,
          by ring⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨T⁻¹ * t, ⟨mul_nonneg (inv_nonneg.mpr hT.le) ht.1, ?_⟩, ?_⟩
        · rw [inv_mul_le_iff₀ hT]; exact ht.2
        · dsimp only; rw [mul_inv_cancel_left₀ hT.ne']; ring
    rw [himg_eq]
    have hc : 0 < (T⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hT)
    have ⟨B_S, hB_S⟩ := hS_bdd
    have himg_bdd : BddAbove ((fun y ↦ (T⁻¹) ^ 2 * y) '' S) :=
      ⟨(T⁻¹) ^ 2 * B_S, by
        rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hB_S hy) hc.le⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd hy) hc.le
    · rw [← le_div_iff₀' hc]
      refine csSup_le hS_ne fun y hy ↦ ?_
      rw [le_div_iff₀' hc]
      exact le_csSup himg_bdd ⟨y, hy, rfl⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hae_eq hT, h.ae_explosionTime_eq_top] with ω hω_eq hexp
    rw [hω_eq]
    have h0 : (centeredCount P N 0 univ ω) ^ 2 ≤
        sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 (T * b)) := by
      refine le_csSup ?_ ⟨0, ⟨le_rfl, mul_nonneg hT.le hb⟩, rfl⟩
      refine ⟨(N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P) ^ 2, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hcnt_le : N.count t univ ω ≤ N.count (T * b) univ ω := by
        rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
        exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl)
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (T * b) univ hexp).ne
      have hint_le : ∫ ω', N.count t univ ω' ∂P ≤ ∫ ω', N.count (T * b) univ ω' ∂P := by
        refine integral_mono_ae
          (h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ ht.1)
          (h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ (mul_nonneg hT.le hb)) ?_
        filter_upwards [h.ae_explosionTime_eq_top] with ω' hexp'
        rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
        exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl)
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (T * b) univ hexp').ne
      have habs : |centeredCount P N t univ ω| ≤
          N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P := by
        rw [centeredCount_def]
        calc
          |N.count t univ ω - ∫ ω', N.count t univ ω' ∂P|
              ≤ |N.count t univ ω| + |∫ ω', N.count t univ ω' ∂P| := abs_sub _ _
          _ ≤ N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P := by
                rw [abs_of_nonneg (N.count_nonneg t univ ω),
                  abs_of_nonneg (integral_nonneg fun ω' ↦ N.count_nonneg t univ ω')]
                exact add_le_add hcnt_le hint_le
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    exact mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans h0)
  · calc
      ∫ ω, sSup ((fun v ↦ (T⁻¹ * centeredCount P N (T * v) univ ω) ^ 2) '' Icc 0 b) ∂P
          = ∫ ω, (T⁻¹) ^ 2 *
              sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 (T * b)) ∂P :=
            integral_congr_ae (hae_eq hT)
      _ = (T⁻¹) ^ 2 *
            ∫ ω, sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 (T * b)) ∂P :=
          integral_const_mul _ _
      _ ≤ (T⁻¹) ^ 2 * (4 * (1 + R1) ^ 3 * m * (T * b)) :=
          mul_le_mul_of_nonneg_left
            (h.integral_sSup_Icc_sq_centeredCount_unit_le hm hf hf₀ hbdd hFi hFlt
              (mul_nonneg hT.le hb)) (sq_nonneg _)
      _ = C_max * T⁻¹ := by dsimp only [C_max]; field_simp [hT.ne']

private lemma abs_inv_mul_integral_count_unit_sub_le [IsProbabilityMeasure P]
    {Q : Measure Unit} [IsProbabilityMeasure Q] {f : ℝ × Unit → ℝ}
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    {N : MarkedPointProcess Ω Unit} {𝒩 : Ω → Measure (ℝ × (Unit × ℝ))}
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {b : ℝ} (hb : 0 ≤ b)
    {T : ℝ} (hT : 0 < T) {v : ℝ} (hv : v ∈ Icc 0 b) :
    |T⁻¹ * (∫ ω, N.count (T * v) univ ω ∂P) -
        v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)| ≤
      sSup ((fun u ↦ |T⁻¹ * (∫ ω, N.count (T * u) univ ω ∂P) -
        u * m * Q.real univ * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)|) '' Icc 0 b) := by
  let R1 := ∫ r in Ici 0, hawkesResolvent Q f r
  have hR1_nn : 0 ≤ R1 :=
    setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r
  have hQ_univ : Q.real univ = 1 := by simp [Measure.real]
  have hv_eq : v * m * (R1 + 1) = v * m * Q.real univ * (R1 + 1) := by rw [hQ_univ]; ring
  rw [show ∫ r in Ici 0, hawkesResolvent Q f r = R1 from rfl, hv_eq]
  refine le_csSup ?_ ⟨v, hv, rfl⟩
  refine ⟨Q.real univ * m * (1 + R1) * b + |b * m * Q.real univ * (R1 + 1)|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hcnt_nn : 0 ≤ ∫ ω, N.count (T * u) univ ω ∂P :=
    integral_nonneg fun ω ↦ N.count_nonneg _ _ _
  have hcnt_le : ∫ ω, N.count (T * u) univ ω ∂P ≤ Q.real univ * m * (1 + R1) * (T * u) := by
    rw [h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt
      MeasurableSet.univ (mul_nonneg hT.le hu.1)]
    have hlam_aesm : AEStronglyMeasurable
        (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P)
        (volume.restrict (Ioc 0 (T * u))) := by
      have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
        @Measurable.comp (Ω × ℝ) (Measure (ℝ × (Unit × ℝ)) × ℝ) ℝ
          inferInstance inferInstance inferInstance
          (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun q ↦ (𝒩 q.1, q.2))
          (measurable_hawkesIntensityCfg m hf hf₀)
          (Measurable.prodMk (h.isPoissonRandomMeasure.measurable.comp measurable_fst)
            measurable_snd)
      exact (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
        |>.restrict.congr
        (Eventually.of_forall fun s ↦ integral_congr_ae
          (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω hω ↦ (hω s).symm))
    have hlam_int : IntegrableOn
        (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P)
        (Ioc 0 (T * u)) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m * (1 + R1))).mono'
        hlam_aesm ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦
            hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
          exact h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s)
    have hint_le :
        ∫ s in Ioc 0 (T * u), (∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) ≤
          m * (1 + R1) * (T * u) := by
      calc
        ∫ s in Ioc 0 (T * u), (∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P)
            ≤ ∫ _ in Ioc 0 (T * u), m * (1 + R1) :=
              setIntegral_mono_on hlam_int
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s
        _ = m * (1 + R1) * (T * u) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal (mul_nonneg hT.le hu.1), smul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hint_le measureReal_nonneg).trans_eq (by ring)
  calc
    |T⁻¹ * (∫ ω, N.count (T * u) univ ω ∂P) - u * m * Q.real univ * (R1 + 1)|
        ≤ |T⁻¹ * (∫ ω, N.count (T * u) univ ω ∂P)| + |u * m * Q.real univ * (R1 + 1)| :=
          abs_sub _ _
    _ ≤ Q.real univ * m * (1 + R1) * b + |b * m * Q.real univ * (R1 + 1)| := by
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hT.le) hcnt_nn),
            abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu.1 hm) measureReal_nonneg)
              (add_nonneg hR1_nn zero_le_one)),
            abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hm) measureReal_nonneg)
              (add_nonneg hR1_nn zero_le_one))]
          have h1 : T⁻¹ * (∫ ω, N.count (T * u) univ ω ∂P) ≤
              Q.real univ * m * (1 + R1) * b := by
            calc
              T⁻¹ * (∫ ω, N.count (T * u) univ ω ∂P)
                  ≤ T⁻¹ * (Q.real univ * m * (1 + R1) * (T * u)) :=
                    mul_le_mul_of_nonneg_left hcnt_le (inv_nonneg.mpr hT.le)
              _ = Q.real univ * m * (1 + R1) * u := by field_simp [hT.ne']
              _ ≤ Q.real univ * m * (1 + R1) * b :=
                    mul_le_mul_of_nonneg_left hu.2
                      (mul_nonneg (mul_nonneg measureReal_nonneg hm)
                        (add_nonneg zero_le_one hR1_nn))
          have h2 : u * m * Q.real univ * (R1 + 1) ≤ b * m * Q.real univ * (R1 + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hm)
                measureReal_nonneg) (add_nonneg hR1_nn zero_le_one)
          linarith

private lemma integrable_and_sSup_Icc_sq_inv_mul_count_unit_sub_le [IsProbabilityMeasure P]
    {Q : Measure Unit} [IsProbabilityMeasure Q] {f : ℝ × Unit → ℝ}
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    {N : MarkedPointProcess Ω Unit} {𝒩 : Ω → Measure (ℝ × (Unit × ℝ))}
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {b : ℝ} (hb : 0 ≤ b)
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun ω ↦ sSup ((fun v ↦
        (T⁻¹ * N.count (T * v) univ ω -
          v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2) '' Icc 0 b)) P ∧
    (∀ v ∈ Icc 0 b,
      AEStronglyMeasurable (fun ω ↦
        (T⁻¹ * N.count (T * v) univ ω -
          v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2) P ∧
      ∀ᵐ ω ∂P,
        (T⁻¹ * N.count (T * v) univ ω -
          v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2 ≤
          sSup ((fun v ↦ (T⁻¹ * N.count (T * v) univ ω -
            v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2) '' Icc 0 b)) ∧
    0 ≤ ∫ ω, sSup ((fun v ↦
        (T⁻¹ * N.count (T * v) univ ω -
          v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2) '' Icc 0 b) ∂P ∧
    ∫ ω, sSup ((fun v ↦
        (T⁻¹ * N.count (T * v) univ ω -
          v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2) '' Icc 0 b) ∂P ≤
      8 * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) ^ 3 * m * b * T⁻¹ +
        2 * (sSup ((fun v ↦ |T⁻¹ * (∫ ω, N.count (T * v) univ ω ∂P) -
          v * m * Q.real univ * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)|) '' Icc 0 b)) ^ 2 := by
  let R1 := ∫ r in Ici 0, hawkesResolvent Q f r
  let biasSup : ℝ := sSup ((fun v ↦
    |T⁻¹ * (∫ ω, N.count (T * v) univ ω ∂P) - v * m * Q.real univ * (R1 + 1)|) '' Icc 0 b)
  let u : ℝ → Ω → ℝ := fun v ω ↦ T⁻¹ * N.count (T * v) univ ω - v * m * (R1 + 1)
  let S_u : Ω → ℝ := fun ω ↦ sSup ((fun v ↦ (u v ω) ^ 2) '' Icc 0 b)
  let Z : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 (T * b))
  have hR1_nn : 0 ≤ R1 :=
    setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r
  have hu_meas : ∀ v ∈ Icc 0 b, AEStronglyMeasurable (u v) P := fun v hv ↦
    ((h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ
      (mul_nonneg hT.le hv.1)).aestronglyMeasurable.const_mul T⁻¹).sub
      aestronglyMeasurable_const
  have hae_bdd : ∀ᵐ ω ∂P,
      (∀ v ∈ Icc 0 b, ContinuousWithinAt (fun s ↦ u s ω) (Ici v) v) ∧
      BddAbove ((fun v ↦ (u v ω) ^ 2) '' Icc 0 b) ∧
      S_u ω ≤ 2 * (T⁻¹) ^ 2 * Z ω + 2 * biasSup ^ 2 ∧
      0 ≤ S_u ω := by
    filter_upwards [h.ae_explosionTime_eq_top] with ω hexp
    have hu_rc : ∀ v ∈ Icc 0 b, ContinuousWithinAt (fun s ↦ u s ω) (Ici v) v := by
      intro v _
      have hcnt_rc : ContinuousWithinAt (fun s ↦ N.count (T * s) univ ω) (Ici v) v := by
        have h1 := N.continuousWithinAt_Ici_count (T * v) univ hexp
        have hmul : ContinuousWithinAt (fun s : ℝ ↦ T * s) (Ici v) v :=
          (continuousAt_const.mul continuousAt_id).continuousWithinAt
        have hmap : MapsTo (fun s : ℝ ↦ T * s) (Ici v) (Ici (T * v)) := fun s hs ↦
          mul_le_mul_of_nonneg_left hs hT.le
        exact h1.comp hmul hmap
      have hlin : ContinuousWithinAt (fun s : ℝ ↦ s * m * (R1 + 1)) (Ici v) v :=
        ((continuousAt_id.mul continuousAt_const).mul continuousAt_const).continuousWithinAt
      exact (continuousWithinAt_const.mul hcnt_rc).sub hlin
    have hu_bdd : BddAbove ((fun v ↦ (u v ω) ^ 2) '' Icc 0 b) := by
      refine ⟨(T⁻¹ * N.count (T * b) univ ω + b * m * (R1 + 1)) ^ 2, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hcnt_le : N.count (T * v) univ ω ≤ N.count (T * b) univ ω := by
        rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
        exact measureReal_mono
          (prod_mono (Ioc_subset_Ioc_right (mul_le_mul_of_nonneg_left hv.2 hT.le)) Subset.rfl)
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (T * b) univ hexp).ne
      have habs : |u v ω| ≤ T⁻¹ * N.count (T * b) univ ω + b * m * (R1 + 1) := by
        dsimp only [u]
        calc
          |T⁻¹ * N.count (T * v) univ ω - v * m * (R1 + 1)|
              ≤ |T⁻¹ * N.count (T * v) univ ω| + |v * m * (R1 + 1)| := abs_sub _ _
          _ ≤ T⁻¹ * N.count (T * b) univ ω + b * m * (R1 + 1) := by
                rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hT.le) (N.count_nonneg _ _ _)),
                  abs_of_nonneg (mul_nonneg (mul_nonneg hv.1 hm) (add_nonneg hR1_nn zero_le_one))]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hcnt_le (inv_nonneg.mpr hT.le))
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv.2 hm)
                    (add_nonneg hR1_nn zero_le_one))
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hZ_bdd : BddAbove ((fun t ↦ (centeredCount P N t univ ω) ^ 2) '' Icc 0 (T * b)) := by
      refine ⟨(N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P) ^ 2, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hcnt_le : N.count t univ ω ≤ N.count (T * b) univ ω := by
        rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
        exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl)
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (T * b) univ hexp).ne
      have hint_le : ∫ ω', N.count t univ ω' ∂P ≤ ∫ ω', N.count (T * b) univ ω' ∂P := by
        refine integral_mono_ae
          (h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ ht.1)
          (h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ (mul_nonneg hT.le hb)) ?_
        filter_upwards [h.ae_explosionTime_eq_top] with ω' hexp'
        rw [MarkedPointProcess.count_def, MarkedPointProcess.count_def]
        exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl)
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (T * b) univ hexp').ne
      have habs : |centeredCount P N t univ ω| ≤
          N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P := by
        rw [centeredCount_def]
        calc
          |N.count t univ ω - ∫ ω', N.count t univ ω' ∂P|
              ≤ |N.count t univ ω| + |∫ ω', N.count t univ ω' ∂P| := abs_sub _ _
          _ ≤ N.count (T * b) univ ω + ∫ ω', N.count (T * b) univ ω' ∂P := by
                rw [abs_of_nonneg (N.count_nonneg t univ ω),
                  abs_of_nonneg (integral_nonneg fun ω' ↦ N.count_nonneg t univ ω')]
                exact add_le_add hcnt_le hint_le
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hSu_le : S_u ω ≤ 2 * (T⁻¹) ^ 2 * Z ω + 2 * biasSup ^ 2 := by
      refine csSup_le ⟨(u 0 ω) ^ 2, 0, ⟨le_rfl, hb⟩, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      have h_eq : u v ω = T⁻¹ * centeredCount P N (T * v) univ ω +
          (T⁻¹ * (∫ ω', N.count (T * v) univ ω' ∂P) - v * m * (R1 + 1)) := by
        dsimp only [u]; rw [centeredCount_def]; ring
      have hsq : (u v ω) ^ 2 ≤ 2 * (T⁻¹) ^ 2 * (centeredCount P N (T * v) univ ω) ^ 2 +
          2 * (T⁻¹ * (∫ ω', N.count (T * v) univ ω' ∂P) - v * m * (R1 + 1)) ^ 2 := by
        rw [h_eq]
        have h2 := two_mul_le_add_sq (T⁻¹ * centeredCount P N (T * v) univ ω)
          (T⁻¹ * (∫ ω', N.count (T * v) univ ω' ∂P) - v * m * (R1 + 1))
        nlinarith [sq_nonneg (T⁻¹ * centeredCount P N (T * v) univ ω -
          (T⁻¹ * (∫ ω', N.count (T * v) univ ω' ∂P) - v * m * (R1 + 1))),
          mul_pow T⁻¹ (centeredCount P N (T * v) univ ω) 2]
      have hZ_v : (centeredCount P N (T * v) univ ω) ^ 2 ≤ Z ω :=
        le_csSup hZ_bdd ⟨T * v, ⟨mul_nonneg hT.le hv.1, mul_le_mul_of_nonneg_left hv.2 hT.le⟩, rfl⟩
      have hbias_v := h.abs_inv_mul_integral_count_unit_sub_le hm hf hf₀ hbdd hFi hFlt hb hT hv
      have hbias_sq :
          (T⁻¹ * (∫ ω', N.count (T * v) univ ω' ∂P) - v * m * (R1 + 1)) ^ 2 ≤ biasSup ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hbias_v 2)
      exact hsq.trans (add_le_add
        (mul_le_mul_of_nonneg_left hZ_v (by positivity))
        (mul_le_mul_of_nonneg_left hbias_sq (by norm_num)))
    have hSu_nn : 0 ≤ S_u ω := (sq_nonneg _).trans (le_csSup hu_bdd ⟨0, ⟨le_rfl, hb⟩, rfl⟩)
    exact ⟨hu_rc, hu_bdd, hSu_le, hSu_nn⟩
  have hSu_aesm : AEStronglyMeasurable S_u P :=
    aestronglyMeasurable_sSup_Icc_sq_of_rightCont hb hu_meas
      (hae_bdd.mono fun _ hω ↦ hω.1) (hae_bdd.mono fun _ hω ↦ hω.2.1)
  have hZ := h.integrable_and_integral_sSup_Icc_sq_centeredCount_unit_le
    hm hf hf₀ hbdd hFi hFlt (mul_nonneg hT.le hb)
  have hSu_int : Integrable S_u P :=
    ((hZ.1.const_mul (2 * (T⁻¹) ^ 2)).add (integrable_const (2 * biasSup ^ 2))).mono' hSu_aesm
      (hae_bdd.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg hω.2.2.2]
        exact hω.2.2.1)
  refine ⟨hSu_int, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨(hu_meas v hv).pow 2, ?_⟩
    filter_upwards [hae_bdd] with ω hω
    exact le_csSup hω.2.1 ⟨v, hv, rfl⟩
  · exact integral_nonneg_of_ae (hae_bdd.mono fun _ hω ↦ hω.2.2.2)
  · calc
      ∫ ω, S_u ω ∂P
          ≤ ∫ ω, (2 * (T⁻¹) ^ 2 * Z ω + 2 * biasSup ^ 2) ∂P :=
            integral_mono_ae hSu_int
              ((hZ.1.const_mul (2 * (T⁻¹) ^ 2)).add (integrable_const (2 * biasSup ^ 2)))
              (hae_bdd.mono fun _ hω ↦ hω.2.2.1)
      _ = 2 * (T⁻¹) ^ 2 * ∫ ω, Z ω ∂P + 2 * biasSup ^ 2 := by
            rw [integral_add (hZ.1.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, one_smul]
      _ ≤ 2 * (T⁻¹) ^ 2 * (4 * (1 + R1) ^ 3 * m * (T * b)) + 2 * biasSup ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hZ.2 (by positivity)) le_rfl
      _ = 8 * (1 + R1) ^ 3 * m * b * T⁻¹ + 2 * biasSup ^ 2 := by
            field_simp [hT.ne']; ring

/-- **Remark 4.2, maximal $L^2(\mathbb{P})$ LLN on a singleton mark space**:
when $\mathcal{X} = \mathrm{Unit}$, for every $b \ge 0$,
$$\mathbb{E}\left[\sup_{v \in [0, b]}
  \left(T^{-1} N(Tv, \mathrm{univ}) - v m (\|R\|_{L^1} + 1)\right)^2\right]
  \longrightarrow 0 \quad \text{as } T \to \infty.$$ -/
theorem tendsto_integral_sSup_Icc_sq_inv_mul_count_unit_sub [IsProbabilityMeasure P]
    {Q : Measure Unit} [IsProbabilityMeasure Q] {f : ℝ × Unit → ℝ}
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (htF : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    {N : MarkedPointProcess Ω Unit} {𝒩 : Ω → Measure (ℝ × (Unit × ℝ))}
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun T : ℝ ↦ ∫ ω, sSup ((fun v ↦
        (T⁻¹ * N.count (T * v) univ ω -
          v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2) '' Icc 0 b) ∂P)
      atTop (𝓝 0) := by
  let R1 := ∫ r in Ici 0, hawkesResolvent Q f r
  let biasSup (T : ℝ) : ℝ := sSup ((fun v ↦
    |T⁻¹ * (∫ ω, N.count (T * v) univ ω ∂P) - v * m * Q.real univ * (R1 + 1)|) '' Icc 0 b)
  have hbias_lim : Tendsto biasSup atTop (𝓝 0) :=
    h.tendsto_sSup_inv_mul_integral_count_sub hm hf hf₀ hbdd hFi hFlt htF MeasurableSet.univ hb
  let C_max : ℝ := 8 * (1 + R1) ^ 3 * m * b
  have hupper_lim : Tendsto (fun T : ℝ ↦ C_max * T⁻¹ + 2 * (biasSup T) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ C_max * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h2 : Tendsto (fun T : ℝ ↦ 2 * (biasSup T) ^ 2) atTop (𝓝 0) := by
      simpa using (hbias_lim.pow 2).const_mul 2
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
      (h.integrable_and_sSup_Icc_sq_inv_mul_count_unit_sub_le hm hf hf₀ hbdd hFi hFlt hb hT).2.2.1)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
      (h.integrable_and_sSup_Icc_sq_inv_mul_count_unit_sub_le hm hf hf₀ hbdd hFi hFlt hb hT).2.2.2)

/-- **Remark 4.2, uniform-in-$v \in [0, b]$ $L^2(\mathbb{P})$ LLN on a
singleton mark space**: when $\mathcal{X} = \mathrm{Unit}$, for every $b \ge 0$,
$$\sup_{v \in [0, b]} \mathbb{E}\left[
  \left(T^{-1} N(Tv, \mathrm{univ}) - v m (\|R\|_{L^1} + 1)\right)^2\right]
  \longrightarrow 0 \quad \text{as } T \to \infty.$$ -/
theorem tendsto_sSup_Icc_integral_sq_inv_mul_count_unit_sub [IsProbabilityMeasure P]
    {Q : Measure Unit} [IsProbabilityMeasure Q] {f : ℝ × Unit → ℝ}
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (htF : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    {N : MarkedPointProcess Ω Unit} {𝒩 : Ω → Measure (ℝ × (Unit × ℝ))}
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun T : ℝ ↦ sSup ((fun v ↦ ∫ ω,
        (T⁻¹ * N.count (T * v) univ ω -
          v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2 ∂P) '' Icc 0 b))
      atTop (𝓝 0) := by
  have hmax := h.tendsto_integral_sSup_Icc_sq_inv_mul_count_unit_sub
    hm hf hf₀ hbdd hFi hFlt htF hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  · have hstep :=
      h.integrable_and_sSup_Icc_sq_inv_mul_count_unit_sub_le hm hf hf₀ hbdd hFi hFlt hb hT
    refine le_csSup_of_le ?_ ⟨0, ⟨le_rfl, hb⟩, rfl⟩ (integral_nonneg fun _ ↦ sq_nonneg _)
    refine ⟨∫ ω, sSup ((fun v ↦ (T⁻¹ * N.count (T * v) univ ω -
        v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2) '' Icc 0 b) ∂P, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hv_prop := hstep.2.1 v hv
    exact integral_mono_ae (hstep.1.mono' hv_prop.1
      (hv_prop.2.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω))
      hstep.1 hv_prop.2
  · have hstep :=
      h.integrable_and_sSup_Icc_sq_inv_mul_count_unit_sub_le hm hf hf₀ hbdd hFi hFlt hb hT
    refine csSup_le ⟨∫ ω, (T⁻¹ * N.count (T * 0) univ ω -
        0 * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) ^ 2 ∂P,
      0, ⟨le_rfl, hb⟩, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv_prop := hstep.2.1 v hv
    exact integral_mono_ae (hstep.1.mono' hv_prop.1
      (hv_prop.2.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω))
      hstep.1 hv_prop.2

end IsMarkedHawkesThinning

end FunctionalLaw

end Papers.arxiv_2510_24293
