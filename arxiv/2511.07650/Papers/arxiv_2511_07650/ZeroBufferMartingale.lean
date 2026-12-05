module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2511_07650.ZeroBufferQueue

import Papers.arxiv_2511_07650.CountingMartingale
import Papers.arxiv_2511_07650.EmpiricalSurvival
import Papers.arxiv_2511_07650.Volterra
import Papers.arxiv_2511_07650.ZeroBufferMeasurability
import TauCeti.Probability.Cdf

/-!
# Zero-Buffer Loss Queue Compensated Martingale Limits

Proves uniform almost-sure convergence to zero of the three compensated martingale errors for the
zero-buffer $M_t/G/c_n/c_n$ queue (`arXiv:2511.07650v2`):

- `B^n / n - ∫ H λ`, `C^n / n - ∫ H G(t - ·) λ`, and `L^n / n - ∫ (1 - H) λ`
  (`zeroBuffer_compensated_tendsto_zero_ae`, `\label{eq:Xto0U}`, `\label{eq:L*-a.s.}`).

## Main declarations

- `Papers.«arxiv-2511.07650».zeroBuffer_compensated_tendsto_zero_ae`

## Source correspondence

- `queue_loss_v2.tex` (`arXiv:2511.07650v2`):
  - `\label{eq:Xto0U}`, `\label{eq:L*-a.s.}`: `zeroBuffer_compensated_tendsto_zero_ae`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section MartingaleUniformConvergence

private lemma nullSingletonClass_withDensity_volume {f : ℝ → ℝ≥0∞} :
    NullSingletonClass (volume.withDensity f) :=
  ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure]⟩

private lemma uniformContinuous_measureReal_Iic_of_nullSingleton {G : Measure ℝ}
    [IsProbabilityMeasure G] [NullSingletonClass G] :
    UniformContinuous (fun x : ℝ ↦ G.real (Iic x)) := by
  have hcdf_eq (x : ℝ) : G.real (Iic x) = cdf G x := by
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
    ring
  simp_rw [hcdf_eq]
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hbot : Tendsto (fun n : ℕ ↦ G (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
    have hi : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    rw [← measure_empty (μ := G), ← hi]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun m n hmn x hx ↦ hx.trans (by gcongr)) ⟨0, measure_ne_top G _⟩
  have htop : Tendsto (fun n : ℕ ↦ G (Iic (n : ℝ))) atTop (𝓝 1) := by
    have hu : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge x
    rw [← measure_univ (μ := G), ← hu]
    exact tendsto_measure_iUnion_atTop fun m n hmn x hx ↦ hx.trans (by gcongr)
  have hbot_r : Tendsto (fun n : ℕ ↦ cdf G (-(n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (G (Iic (-(n : ℝ)))).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hbot
    simpa only [← hcdf_eq, measureReal_def, ENNReal.toReal_zero] using h0
  have htop_r : Tendsto (fun n : ℕ ↦ cdf G (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (G (Iic (n : ℝ))).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htop
    simpa only [← hcdf_eq, measureReal_def, ENNReal.toReal_one] using h1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hbot_r (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (htop_r (Ioi_mem_nhds (by linarith : 1 - ε / 3 < 1)))
  let N : ℕ := max N₁ N₂
  have hlo : cdf G (-(N : ℝ)) < ε / 3 := hN₁ N (le_max_left _ _)
  have hhi : 1 - ε / 3 < cdf G (N : ℝ) := hN₂ N (le_max_right _ _)
  have hunif : UniformContinuousOn (cdf G) (Icc (-(N : ℝ) - 1) ((N : ℝ) + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Measure.continuous_cdf_of_noAtoms G).continuousOn
  obtain ⟨δ₀, hδ₀, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 3) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {x y} hxy ↦ ?_⟩
  wlog hle : x ≤ y generalizing x y
  · rw [dist_comm] at hxy ⊢
    exact this hxy (le_of_not_ge hle)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
  have hmono : cdf G x ≤ cdf G y := monotone_cdf G hle
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
  by_cases hy_lo : y ≤ -(N : ℝ)
  · have hx0 : 0 ≤ cdf G x := cdf_nonneg G x
    have hyN : cdf G y ≤ cdf G (-(N : ℝ)) := monotone_cdf G hy_lo
    linarith
  · by_cases hx_hi : (N : ℝ) ≤ x
    · have hy1 : cdf G y ≤ 1 := cdf_le_one G y
      have hNx : cdf G (N : ℝ) ≤ cdf G x := monotone_cdf G hx_hi
      linarith
    · push Not at hy_lo hx_hi
      have hx_mem : x ∈ Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) :=
        ⟨by linarith [hxy.trans_le (min_le_right _ _)], hx_hi.le.trans (by linarith)⟩
      have hy_mem : y ∈ Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) :=
        ⟨(by linarith : -(N : ℝ) - 1 ≤ -(N : ℝ)).trans hy_lo.le,
          by linarith [hxy.trans_le (min_le_right _ _)]⟩
      have hd := hδ_uc y hy_mem x hx_mem (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hxy.trans_le (min_le_left _ _))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)] at hd
      exact hd.trans (by linarith)

/-- Uniform almost-sure convergence to zero of the compensated martingale errors `X^n_B`, `X^n_C`,
and `L^{n,*}` for the zero-buffer queue (`\label{eq:Xto0U}`, `\label{eq:L*-a.s.}`). -/
theorem zeroBuffer_compensated_tendsto_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] {cap : ℕ → ℕ}
    {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
    {V0 : ℕ → ℕ → Ω → ℝ} (hV0_meas : ∀ n k, Measurable (V0 n k))
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hInitA : ∀ n, IndepFun (fun ω ↦ (N0 n ω, fun k ↦ V0 n k ω)) (A n) P)
    (hInitA_V : ∀ n, IndepFun (fun ω ↦ ((N0 n ω, fun k ↦ V0 n k ω), A n ω))
      (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    let H (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
      if zeroBufferLeftCount (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
          (fun i ↦ V n i ω) u < cap n
      then 1 else 0
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (zeroBufferAdmitted (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
          (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, H n u ω * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ (zeroBufferDepartedNew (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, H n u ω * G.real (Iic (t - u)) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ (zeroBufferBlocked (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, (1 - H n u ω) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T)) := by
  intro H
  let Λ : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))
  have hΛ_null (n : ℕ) : NullSingletonClass (Λ n) := nullSingletonClass_withDensity_volume
  have hΛ_fin (n : ℕ) : ∀ S ≥ 0, Λ n (Ioc 0 S) < ∞ := fun S hS ↦ by
    rw [withDensity_apply _ measurableSet_Ioc]
    have hint := (hlam_int S hS).const_mul (n : ℝ)
    have heq : (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) = fun u ↦ ‖(n : ℝ) * lam u‖ₑ := by
      ext u; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    rw [heq]
    exact hint.2
  have hA_ord (n : ℕ) : IsOrderlyCountingMeasure (A n) P :=
    @isOrderlyCountingMeasure_of_isPoissonRandomMeasure Ω _ P (A n) (Λ n) (hA_prm n)
      (hΛ_null n) (hΛ_fin n)
  have hA_ord_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ((A n ω).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ x > 0, A n ω {x} ≤ 1) ∧ (∀ S ≥ 0, A n ω (Ioc 0 S) < ∞) :=
    ae_all_iff.mpr hA_ord
  let Λ_real_T : ℝ := ∫ u in Ioc 0 T, lam u
  have hΛT_nn : 0 ≤ Λ_real_T := setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hlam_nn u
  let C : ℝ := discreteBdgConst 4 * (40 * Λ_real_T ^ 2 + 120 * Λ_real_T)
  have hC_nn : 0 ≤ C := mul_nonneg (discreteBdgConst_pos 4).le (by positivity)
  have hΛn_real (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (Λ n).real (Ioc 0 t) ≤ (n : ℝ) * Λ_real_T := by
    rw [measureReal_def, withDensity_apply _ measurableSet_Ioc]
    have hint : IntegrableOn (fun u ↦ (n : ℝ) * lam u) (Ioc 0 t) volume :=
      ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2)).const_mul n
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun u ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun u _ ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    calc ∫ u in Ioc 0 t, (n : ℝ) * lam u
        = (n : ℝ) * ∫ u in Ioc 0 t, lam u := integral_const_mul _ _
      _ ≤ (n : ℝ) * Λ_real_T := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (hlam_int T hT)
            (ae_of_all _ fun u ↦ hlam_nn u) (Ioc_subset_Ioc_right ht.2).eventuallySubset)
          (Nat.cast_nonneg n)
  have h_adapt (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      ∃ H' : Ω → ℝ,
        Measurable[(MeasurableSpace.comap
          (fun ω ↦ ((N0 n ω, fun k ↦ V0 n k ω), (A n ω).restrict (Ioc 0 u),
            fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0))
          inferInstance)] H' ∧
        (∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1) ∧ H n u =ᵐ[P] H' := by
    let φ : (ℕ × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) → ℝ := fun q ↦
      if zeroBufferLeftCount (cap n) q.1.1 q.1.2 q.2.1 q.2.2 u < cap n then 1 else 0
    have hφ_m : Measurable φ := by
      have hcnt : Measurable fun q : (ℕ × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) ↦
          zeroBufferLeftCount (cap n) q.1.1 q.1.2 q.2.1 q.2.2 u :=
        (measurable_zeroBufferLeftCount_at (cap n) u).comp
          (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
            (measurable_snd.fst.prodMk measurable_snd.snd)))
      exact Measurable.ite (measurableSet_lt hcnt measurable_const)
        measurable_const measurable_const
    let past : Ω → (ℕ × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) := fun ω ↦
      ((N0 n ω, fun k ↦ V0 n k ω), (A n ω).restrict (Ioc 0 u),
        fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0)
    refine ⟨φ ∘ past, fun s hs ↦ ⟨φ ⁻¹' s, hφ_m hs, rfl⟩, fun ω ↦ ?_, ?_⟩
    · dsimp only [Function.comp_apply, φ]
      split_ifs <;> norm_num
    · filter_upwards [hA_ord n] with ω hω
      dsimp only [H, Function.comp_apply, φ, past]
      rw [zeroBufferLeftCount_eq_restrict (cap n) (N0 n ω) (fun k ↦ V0 n k ω) hω.1 hω.2.2
        (fun i ↦ V n i ω) hu]
  have hfixed_comp {t : ℝ} (ht : t ∈ Icc 0 T) (out : ℕ → Ω → ℝ)
      (hout_m : ∀ n, Measurable (out n)) (flip : Bool)
      {ψ : ℝ → ℝ → ℝ} (hψ_meas : Measurable (Function.uncurry ψ))
      (hψ_bd : ∀ u x, 0 ≤ ψ u x ∧ ψ u x ≤ 1)
      {Ψ : ℝ → ℝ} (hΨ_meas : Measurable Ψ) (hΨ_def : ∀ u, Ψ u = ∫ x, ψ u x ∂G)
      (hout_int : ∀ n, ∀ᵐ ω ∂P, out n ω =
        ∫ p in Ioc 0 t ×ˢ univ,
          (if flip then 1 - H n p.1 ω else H n p.1 ω) * ψ p.1 p.2
          ∂(markedCountingMeasure (A n) (V n) ω)) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ out n ω / n -
        ∫ u in Ioc 0 t, (if flip then 1 - H n u ω else H n u ω) * Ψ u * lam u)
        atTop (𝓝 0) := by
    let Hfn (n : ℕ) (u : ℝ) (ω : Ω) : ℝ := if flip then 1 - H n u ω else H n u ω
    let H_tr (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
      if zeroBufferLeftCountIic (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
          (fun i ↦ V n i ω) t u < cap n
      then 1 else 0
    let Hfn_tr (n : ℕ) (u : ℝ) (ω : Ω) : ℝ := if flip then 1 - H_tr n u ω else H_tr n u ω
    let Z_tr (n : ℕ) (ω : Ω) : ℝ :=
      out n ω - (n : ℝ) * ∫ u in Ioc 0 t, Hfn_tr n u ω * Ψ u * lam u
    let X (n : ℕ) (ω : Ω) : ℝ := Z_tr n ω / (n : ℝ)
    have hH_bd (n : ℕ) (u : ℝ) (ω : Ω) : 0 ≤ H n u ω ∧ H n u ω ≤ 1 := by
      dsimp only [H]; split_ifs <;> norm_num
    have hHfn_bd (n : ℕ) (u : ℝ) (ω : Ω) : 0 ≤ Hfn n u ω ∧ Hfn n u ω ≤ 1 := by
      dsimp only [Hfn]; cases flip
      · exact hH_bd n u ω
      · simp only [↓reduceIte]
        have := hH_bd n u ω
        exact ⟨by linarith, by linarith⟩
    have hH_tr_m (n : ℕ) : Measurable fun q : ℝ × Ω ↦ H_tr n q.1 q.2 := by
      have hm := measurable_zeroBufferLeftCountIic_prod (cap n) (hN0_meas n) (hV0_meas n)
        (hA_prm n).measurable (hV_meas n) t
      exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
    have hHfn_tr_m (n : ℕ) : Measurable fun q : ℝ × Ω ↦ Hfn_tr n q.1 q.2 := by
      dsimp only [Hfn_tr]; cases flip
      · exact hH_tr_m n
      · exact measurable_const.sub (hH_tr_m n)
    have hZ_tr_m (n : ℕ) : Measurable (Z_tr n) := by
      have hint_m : Measurable fun ω ↦ ∫ u in Ioc 0 t, Hfn_tr n u ω * Ψ u * lam u := by
        have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
        have hprod_m : Measurable fun q : ℝ × Ω ↦ Hfn_tr n q.1 q.2 * Ψ q.1 * lam q.1 :=
          ((hHfn_tr_m n).mul (hΨ_meas.comp measurable_fst)).mul (hlam_meas.comp measurable_fst)
        exact hprod_m.stronglyMeasurable.integral_prod_left.measurable
      exact (hout_m n).sub (hint_m.const_mul (n : ℝ))
    have hX_m (n : ℕ) : Measurable (X n) := (hZ_tr_m n).div_const (n : ℝ)
    have hHfn_tr_ae (n : ℕ) : ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t, Hfn_tr n u ω = Hfn n u ω := by
      filter_upwards [hA_ord n] with ω hω u hu
      have hcnt : zeroBufferLeftCount (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
          (fun i ↦ V n i ω) u =
          zeroBufferLeftCountIic (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
            (fun i ↦ V n i ω) t u :=
        zeroBufferLeftCount_eq_Iic (cap n) (N0 n ω) (fun k ↦ V0 n k ω) hω.1 hω.2.2
          (fun i ↦ V n i ω) ht.1 hu.2
      dsimp only [Hfn_tr, Hfn, H_tr, H]
      rw [hcnt]
    have hX_bd (n : ℕ) (hn : 1 ≤ n) :
        Integrable (fun ω ↦ |X n ω| ^ (4 : ℕ)) P ∧
          ∫ ω, |X n ω| ^ (4 : ℕ) ∂P ≤ C / (n : ℝ) ^ 2 := by
      have hHfn_ae_m : ∀ᵐ ω ∂P, Measurable (fun u ↦ Hfn n u ω) := by
        filter_upwards [hA_ord n] with ω hω
        have hHm := measurable_zeroBufferLeftCount_time (cap n) (N0 n ω) (fun k ↦ V0 n k ω)
          hω.1 hω.2.2 (fun i ↦ V n i ω)
        have hHm' : Measurable (fun u ↦ H n u ω) :=
          Measurable.ite (measurableSet_lt hHm measurable_const) measurable_const measurable_const
        dsimp only [Hfn]; cases flip
        · exact hHm'
        · exact measurable_const.sub hHm'
      have hHfn_left : ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t,
          Tendsto (fun s ↦ Hfn n s ω) (𝓝[<] u) (𝓝 (Hfn n u ω)) := by
        filter_upwards [hA_ord n] with ω hω u hu
        have hlt := (zeroBufferLeftCount_tendsto_nhdsWithin_lt (cap n) (N0 n ω)
          (fun k ↦ V0 n k ω) hω.1 hω.2.2 (fun i ↦ V n i ω) hu.1).2
        dsimp only [Hfn, H]; cases flip
        · exact hlt
        · exact tendsto_const_nhds.sub hlt
      have hHfn_adapt (u : ℝ) (hu : 0 ≤ u) :
          ∃ H' : Ω → ℝ,
            Measurable[(MeasurableSpace.comap
              (fun ω ↦ ((N0 n ω, fun k ↦ V0 n k ω), (A n ω).restrict (Ioc 0 u),
                fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0))
              inferInstance)] H' ∧
            (∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1) ∧ Hfn n u =ᵐ[P] H' := by
        obtain ⟨H', hH'm, hH'bd, hH'ae⟩ := h_adapt n u hu
        dsimp only [Hfn]; cases flip
        · exact ⟨H', hH'm, hH'bd, hH'ae⟩
        · exact ⟨fun ω ↦ 1 - H' ω, measurable_const.sub hH'm,
            fun ω ↦ ⟨by linarith [(hH'bd ω).2], by linarith [(hH'bd ω).1]⟩,
            hH'ae.mono fun ω hω ↦ by simp [hω]⟩
      have hZ_eq : Z_tr n =ᵐ[P] fun ω ↦
          ∫ p in Ioc 0 t ×ˢ univ, Hfn n p.1 ω * ψ p.1 p.2
            ∂(markedCountingMeasure (A n) (V n) ω) -
          ∫ u in Ioc 0 t, Hfn n u ω * (∫ x, ψ u x ∂G) ∂(Λ n) := by
        filter_upwards [hout_int n, hHfn_tr_ae n] with ω hω_out hω_tr
        have hint_sub : (∫ u in Ioc 0 t, Hfn_tr n u ω * Ψ u * lam u) =
            ∫ u in Ioc 0 t, Hfn n u ω * Ψ u * lam u :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hω_tr u hu]
        have hΛ_eq : ∫ u in Ioc 0 t, Hfn n u ω * (∫ x, ψ u x ∂G) ∂(Λ n) =
            (n : ℝ) * ∫ u in Ioc 0 t, Hfn n u ω * Ψ u * lam u := by
          have hres : (Λ n).restrict (Ioc 0 t) =
              (volume.restrict (Ioc 0 t)).withDensity
                (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) :=
            restrict_withDensity measurableSet_Ioc _
          change ∫ u, Hfn n u ω * (∫ x, ψ u x ∂G) ∂((Λ n).restrict (Ioc 0 t)) = _
          rw [hres, integral_withDensity_eq_integral_toReal_smul₀
            (hlam_meas.const_mul (n : ℝ)).ennreal_ofReal.aemeasurable
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only
          rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
            ← hΨ_def u]
          ring
        dsimp only [Z_tr]
        rw [hω_out, hint_sub, hΛ_eq]
      have hbdg := @integral_pow_four_marked_sub_intensity_le Ω (ℕ × (ℕ → ℝ)) _ _ P _
        (fun ω ↦ (N0 n ω, fun k ↦ V0 n k ω))
        ((hN0_meas n).prodMk (measurable_pi_iff.mpr (hV0_meas n)))
        (A n) (Λ n) (hA_prm n) (hΛ_null n) (hΛ_fin n)
        (V n) (hV_meas n) (hV_indep n) G _ (hV_law n)
        (hInitA n) (hInitA_V n) t ht.1 (Hfn n) (hHfn_bd n)
        hHfn_ae_m hHfn_left hHfn_adapt ψ hψ_meas hψ_bd (Z_tr n) hZ_eq (hZ_tr_m n)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hpow4_eq (ω : Ω) : |X n ω| ^ (4 : ℕ) = ((n : ℝ) ^ 4)⁻¹ * |Z_tr n ω| ^ (4 : ℕ) := by
        dsimp only [X]
        rw [abs_div, abs_of_pos hn_pos, div_pow, div_eq_mul_inv, mul_comm]
      simp_rw [hpow4_eq]
      refine ⟨hbdg.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      have hΛn_bd := hΛn_real n ht
      have hΛn_nn : 0 ≤ (Λ n).real (Ioc 0 t) := ENNReal.toReal_nonneg
      have hquad : 40 * ((Λ n).real (Ioc 0 t)) ^ 2 + 120 * (Λ n).real (Ioc 0 t) ≤
          (n : ℝ) ^ 2 * (40 * Λ_real_T ^ 2 + 120 * Λ_real_T) := by
        have hsq : ((Λ n).real (Ioc 0 t)) ^ 2 ≤ ((n : ℝ) * Λ_real_T) ^ 2 :=
          pow_le_pow_left₀ hΛn_nn hΛn_bd 2
        have hlin : (Λ n).real (Ioc 0 t) ≤ (n : ℝ) ^ 2 * Λ_real_T := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact hΛn_bd.trans (mul_le_mul_of_nonneg_right (by nlinarith) hΛT_nn)
        nlinarith
      calc ((n : ℝ) ^ 4)⁻¹ * ∫ ω, |Z_tr n ω| ^ (4 : ℕ) ∂P
          ≤ ((n : ℝ) ^ 4)⁻¹ * (discreteBdgConst 4 *
              (40 * ((Λ n).real (Ioc 0 t)) ^ 2 + 120 * (Λ n).real (Ioc 0 t))) :=
            mul_le_mul_of_nonneg_left hbdg.2 (by positivity)
        _ ≤ ((n : ℝ) ^ 4)⁻¹ * (discreteBdgConst 4 *
              ((n : ℝ) ^ 2 * (40 * Λ_real_T ^ 2 + 120 * Λ_real_T))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hquad (discreteBdgConst_pos 4).le) (by positivity)
        _ = C / (n : ℝ) ^ 2 := by dsimp only [C]; field_simp
    have hX_ae := tendsto_zero_ae_of_integral_pow_four_le hX_m hX_bd
    have hHfn_tr_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ u ∈ Ioc 0 t, Hfn_tr n u ω = Hfn n u ω :=
      ae_all_iff.mpr hHfn_tr_ae
    filter_upwards [hX_ae, hHfn_tr_all] with ω hω_lim hω_tr
    refine hω_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hint_sub : (∫ u in Ioc 0 t, Hfn_tr n u ω * Ψ u * lam u) =
        ∫ u in Ioc 0 t, Hfn n u ω * Ψ u * lam u :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hω_tr n u hu]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [X, Z_tr]
    rw [hint_sub, sub_div, mul_div_cancel_left₀ _ hn0]
  have hfixed (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (zeroBufferAdmitted (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, H n u ω * lam u) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (zeroBufferDepartedNew (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, H n u ω * G.real (Iic (t - u)) * lam u) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (zeroBufferBlocked (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, (1 - H n u ω) * lam u) atTop (𝓝 0)) := by
    let ψB : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ψC : ℝ → ℝ → ℝ := fun u x ↦ if x ≤ t - u then 1 else 0
    have hψB_m : Measurable (Function.uncurry ψB) := measurable_const
    have hψC_m : Measurable (Function.uncurry ψC) :=
      Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
        measurable_const measurable_const
    have hψB_bd (u x : ℝ) : 0 ≤ ψB u x ∧ ψB u x ≤ 1 := ⟨zero_le_one, le_rfl⟩
    have hψC_bd (u x : ℝ) : 0 ≤ ψC u x ∧ ψC u x ≤ 1 := by
      dsimp only [ψC]; split_ifs <;> norm_num
    have hΨB (u : ℝ) : ∫ x, ψB u x ∂G = (1 : ℝ) := by simp [ψB]
    have hΨC (u : ℝ) : ∫ x, ψC u x ∂G = G.real (Iic (t - u)) := by
      have h_eq : ψC u = (Iic (t - u)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; simp [ψC, Set.indicator_apply]
      rw [h_eq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    have hΨC_m : Measurable fun u ↦ G.real (Iic (t - u)) :=
      (uniformContinuous_measureReal_Iic_of_nullSingleton.continuous.comp
        (continuous_const.sub continuous_id)).measurable
    have houtB (n : ℕ) : Measurable fun ω ↦ (zeroBufferAdmitted (cap n) (N0 n ω)
        (fun k ↦ V0 n k ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) :=
      Measurable.of_discrete.comp (measurable_zeroBufferOutputs_at (cap n) (hN0_meas n)
        (hV0_meas n) (hA_prm n).measurable (hV_meas n) t).1
    have houtC (n : ℕ) : Measurable fun ω ↦ (zeroBufferDepartedNew (cap n) (N0 n ω)
        (fun k ↦ V0 n k ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) :=
      Measurable.of_discrete.comp (measurable_zeroBufferOutputs_at (cap n) (hN0_meas n)
        (hV0_meas n) (hA_prm n).measurable (hV_meas n) t).2.1
    have houtL (n : ℕ) : Measurable fun ω ↦ (zeroBufferBlocked (cap n) (N0 n ω)
        (fun k ↦ V0 n k ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) :=
      Measurable.of_discrete.comp (measurable_zeroBufferOutputs_at (cap n) (hN0_meas n)
        (hV0_meas n) (hA_prm n).measurable (hV_meas n) t).2.2
    have hB := hfixed_comp ht _ houtB false hψB_m hψB_bd (Ψ := fun _ ↦ 1) measurable_const
      (fun u ↦ (hΨB u).symm) fun n ↦ by
      filter_upwards [hA_ord n] with ω hω
      simpa [ψB] using (zeroBuffer_eq_markedCountingIntegral (cap n) (N0 n ω)
        (fun k ↦ V0 n k ω) (V := V n) hω.1 hω.2.1 hω.2.2 ht.1).1
    have hC := hfixed_comp ht _ houtC false hψC_m hψC_bd (Ψ := fun u ↦ G.real (Iic (t - u)))
      hΨC_m (fun u ↦ (hΨC u).symm) fun n ↦ by
      filter_upwards [hA_ord n] with ω hω
      simpa [ψC] using (zeroBuffer_eq_markedCountingIntegral (cap n) (N0 n ω)
        (fun k ↦ V0 n k ω) (V := V n) hω.1 hω.2.1 hω.2.2 ht.1).2.1
    have hL := hfixed_comp ht _ houtL true hψB_m hψB_bd (Ψ := fun _ ↦ 1) measurable_const
      (fun u ↦ (hΨB u).symm) fun n ↦ by
      filter_upwards [hA_ord n] with ω hω
      simpa [ψB] using (zeroBuffer_eq_markedCountingIntegral (cap n) (N0 n ω)
        (fun k ↦ V0 n k ω) (V := V n) hω.1 hω.2.1 hω.2.2 ht.1).2.2
    refine ⟨?_, hC, ?_⟩
    · simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using hB
    · simpa only [↓reduceIte, mul_one] using hL
  let q (m j : ℕ) : ℝ := if j ≤ m + 1 then (j : ℝ) * T / ((m : ℝ) + 1) else T
  have hq_mem (m j : ℕ) : q m j ∈ Icc 0 T := by
    dsimp only [q]
    split_ifs with hjm
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have h1 : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hjm
      exact (mul_le_mul_of_nonneg_right h1 hT).trans_eq (mul_comm _ _)
    · exact ⟨hT, le_rfl⟩
  have hgrid_all : ∀ᵐ ω ∂P, ∀ m j : ℕ,
      Tendsto (fun n : ℕ ↦ (zeroBufferAdmitted (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
          (fun i ↦ V n i ω) (q m j) : ℝ) / n - ∫ u in Ioc 0 (q m j), H n u ω * lam u)
          atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (zeroBufferDepartedNew (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
          (fun i ↦ V n i ω) (q m j) : ℝ) / n -
            ∫ u in Ioc 0 (q m j), H n u ω * G.real (Iic (q m j - u)) * lam u) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (zeroBufferBlocked (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (A n ω)
          (fun i ↦ V n i ω) (q m j) : ℝ) / n -
            ∫ u in Ioc 0 (q m j), (1 - H n u ω) * lam u) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro j
    have hq := hfixed (q m j) (hq_mem m j)
    filter_upwards [hq.1, hq.2.1, hq.2.2] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hΛ_uc : UniformContinuousOn (fun t ↦ ∫ u in Ioc 0 t, lam u) (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_integral_Ioc hT (hlam_int T hT))
  have hG_uc : UniformContinuous (fun x : ℝ ↦ G.real (Iic x)) :=
    uniformContinuous_measureReal_Iic_of_nullSingleton
  have hgood_grid (ε : ℝ) (hε : 0 < ε) :
      ∃ m : ℕ,
        (∀ j ∈ Finset.Icc 1 (m + 1),
          (∫ u in Ioc (((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1)) ((j : ℝ) * T / ((m : ℝ) + 1)),
            lam u) ≤ ε / 2) ∧
        (∀ x y : ℝ, |x - y| ≤ T / ((m : ℝ) + 1) → |G.real (Iic x) - G.real (Iic y)| ≤
          ε / (2 * (Λ_real_T + 1))) := by
    obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hΛ_uc (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuous_iff.mp hG_uc (ε / (2 * (Λ_real_T + 1)))
      (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos (lt_min hδ₁ hδ₂) (add_pos_of_nonneg_of_pos hT
      zero_lt_one) : 0 < min δ₁ δ₂ / (T + 1))
    have hstep_lt : T / ((m : ℝ) + 1) < min δ₁ δ₂ := by
      calc T / ((m : ℝ) + 1) ≤ (T + 1) * (1 / ((m : ℝ) + 1)) := by
            rw [mul_one_div]; gcongr; linarith
        _ < (T + 1) * (min δ₁ δ₂ / (T + 1)) :=
            mul_lt_mul_of_pos_left hm (by positivity)
        _ = min δ₁ δ₂ := by field_simp
    refine ⟨m, fun j hj ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hj_mem := Finset.mem_Icc.mp hj
      have hs_a : ((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1) ∈ Icc 0 T := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hj1 : ((j - 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : j - 1 ≤ m + 1)
        exact (mul_le_mul_of_nonneg_right hj1 hT).trans_eq (mul_comm _ _)
      have hs_b : (j : ℝ) * T / ((m : ℝ) + 1) ∈ Icc 0 T := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hj1 : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hj_mem.2
        exact (mul_le_mul_of_nonneg_right hj1 hT).trans_eq (mul_comm _ _)
      have hdist : dist ((j : ℝ) * T / ((m : ℝ) + 1))
          (((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1)) < δ₁ := by
        have hsub : (j : ℝ) * T / ((m : ℝ) + 1) - ((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1) =
            T / ((m : ℝ) + 1) := by
          rw [Nat.cast_sub hj_mem.1, Nat.cast_one]; ring
        rw [Real.dist_eq, hsub, abs_of_nonneg (by positivity)]
        exact hstep_lt.trans_le (min_le_left _ _)
      have hint_sub : ∫ u in Ioc (((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1))
          ((j : ℝ) * T / ((m : ℝ) + 1)), lam u =
          (∫ u in Ioc 0 ((j : ℝ) * T / ((m : ℝ) + 1)), lam u) -
            ∫ u in Ioc 0 (((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1)), lam u := by
        have hle : ((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1) ≤ (j : ℝ) * T / ((m : ℝ) + 1) := by
          gcongr; exact_mod_cast Nat.sub_le j 1
        have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right hs_a.2))
          ((hlam_int T hT).mono_set (Ioc_subset_Ioc_left hs_a.1 |>.trans
            (Ioc_subset_Ioc_right hs_b.2)))
        rw [Ioc_union_Ioc_eq_Ioc hs_a.1 hle] at hun
        linarith
      rw [hint_sub]
      have hd := huc₁ _ hs_b _ hs_a hdist
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans hd.le
    · have hdist : dist x y < δ₂ := by
        rw [Real.dist_eq]
        exact hxy.trans_lt (hstep_lt.trans_le (min_le_right _ _))
      exact (huc₂ hdist).le
  have hmain_ae : ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun n t ↦ (zeroBufferAdmitted (cap n) (N0 n ω) (fun k ↦ V0 n k ω)
          (A n ω) (fun i ↦ V n i ω) t : ℝ) / n - ∫ u in Ioc 0 t, H n u ω * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t ↦ (zeroBufferDepartedNew (cap n) (N0 n ω) (fun k ↦ V0 n k ω)
          (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, H n u ω * G.real (Iic (t - u)) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t ↦ (zeroBufferBlocked (cap n) (N0 n ω) (fun k ↦ V0 n k ω)
          (A n ω) (fun i ↦ V n i ω) t : ℝ) / n - ∫ u in Ioc 0 t, (1 - H n u ω) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T) := by
    filter_upwards [hA_ord_all, hgrid_all] with ω hω_ord hω_grid
    have hH_meas (n : ℕ) : Measurable (fun u ↦ H n u ω) := by
      have hm := measurable_zeroBufferLeftCount_time (cap n) (N0 n ω) (fun k ↦ V0 n k ω)
        (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω)
      exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
    have hH_int (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
        IntegrableOn (fun u ↦ H n u ω * lam u) (Ioc 0 t) volume := by
      refine ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2)).mono'
        (((hH_meas n).mul hlam_meas).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
      have h01 : 0 ≤ H n u ω ∧ H n u ω ≤ 1 := by dsimp only [H]; split_ifs <;> norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg (hlam_nn u)]
      exact mul_le_of_le_one_left (hlam_nn u) h01.2
    have h1H_int (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
        IntegrableOn (fun u ↦ (1 - H n u ω) * lam u) (Ioc 0 t) volume := by
      refine ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2)).mono'
        (((measurable_const.sub (hH_meas n)).mul hlam_meas).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      have h01 : 0 ≤ H n u ω ∧ H n u ω ≤ 1 := by dsimp only [H]; split_ifs <;> norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (hlam_nn u)]
      exact mul_le_of_le_one_left (hlam_nn u) (by linarith)
    have hC_int (n : ℕ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
        IntegrableOn (fun u ↦ H n u ω * G.real (Iic (s - u)) * lam u) (Ioc 0 t) volume := by
      have hm : Measurable fun u ↦ H n u ω * G.real (Iic (s - u)) * lam u :=
        ((hH_meas n).mul
          (hG_uc.continuous.comp (continuous_const.sub continuous_id)).measurable).mul hlam_meas
      refine ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      have h01 : 0 ≤ H n u ω ∧ H n u ω ≤ 1 := by dsimp only [H]; split_ifs <;> norm_num
      have hG01 : 0 ≤ G.real (Iic (s - u)) ∧ G.real (Iic (s - u)) ≤ 1 :=
        ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg hG01.1,
        abs_of_nonneg (hlam_nn u)]
      exact mul_le_of_le_one_left (hlam_nn u)
        ((mul_le_of_le_one_left hG01.1 h01.2).trans hG01.2)
    refine ⟨?_, ?_, ?_⟩
    · refine tendstoUniformlyOn_of_monotoneOn_grid hT
        (fun n s hs t ht hst ↦ div_le_div_of_nonneg_right
          ((zeroBuffer_monotoneOn (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (hω_ord n).2.2
            (fun i ↦ V n i ω)).1 hs.1 ht.1 hst) (Nat.cast_nonneg n))
        (fun n s hs t ht hst ↦ setIntegral_mono_set (hH_int n ht)
          (ae_of_all _ fun u ↦ mul_nonneg (by dsimp only [H]; split_ifs <;> norm_num) (hlam_nn u))
          (Ioc_subset_Ioc_right hst).eventuallySubset)
        (fun n ↦ by simp [zeroBufferAdmitted_def])
        fun ε hε ↦ ?_
      obtain ⟨m, hstep, _⟩ := hgood_grid ε hε
      let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / ((m : ℝ) + 1)
      refine ⟨m + 1, s, Nat.le_add_left 1 m, fun a b hab ↦ by dsimp only [s]; gcongr,
        by simp [s], by dsimp only [s]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)],
        fun j hj n ↦ ?_, fun j hj ↦ ?_⟩
      · have hj_mem := Finset.mem_Icc.mp hj
        have hsn_mem : s (j - 1) ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - 1 ≤ m + 1))
            hT).trans_eq (mul_comm _ _)⟩
        have hsj_mem : s j ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_mem.2) hT).trans_eq
            (mul_comm _ _)⟩
        have hle : s (j - 1) ≤ s j := by dsimp only [s]; gcongr; exact_mod_cast Nat.sub_le j 1
        have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hH_int n hsn_mem) ((hH_int n hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
        rw [Ioc_union_Ioc_eq_Ioc hsn_mem.1 hle] at hun
        have hdiff : (∫ u in Ioc 0 (s j), H n u ω * lam u) -
            ∫ u in Ioc 0 (s (j - 1)), H n u ω * lam u =
            ∫ u in Ioc (s (j - 1)) (s j), H n u ω * lam u := by linarith
        rw [hdiff]
        have hle_lam : ∫ u in Ioc (s (j - 1)) (s j), H n u ω * lam u ≤
            ∫ u in Ioc (s (j - 1)) (s j), lam u := by
          refine setIntegral_mono_on
            ((hH_int n hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
            ((hlam_int T hT).mono_set (Ioc_subset_Ioc hsn_mem.1 hsj_mem.2))
            measurableSet_Ioc fun u _ ↦ ?_
          have h01 : H n u ω ≤ 1 := by dsimp only [H]; split_ifs <;> norm_num
          exact mul_le_of_le_one_left (hlam_nn u) h01
        exact hle_lam.trans ((hstep j hj).trans (by linarith))
      · have hsq : s j = q m j := by simp [s, q, hj]
        simpa only [hsq, Real.norm_eq_abs, abs_zero] using (hω_grid m j).1.abs
    · refine tendstoUniformlyOn_of_monotoneOn_grid hT
        (fun n s hs t ht hst ↦ div_le_div_of_nonneg_right
          ((zeroBuffer_monotoneOn (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (hω_ord n).2.2
            (fun i ↦ V n i ω)).2.1 hs.1 ht.1 hst) (Nat.cast_nonneg n))
        (fun n a ha b hb hab ↦ ?_)
        (fun n ↦ by simp [zeroBufferDepartedNew_def])
        fun ε hε ↦ ?_
      · have hsub1 := setIntegral_mono_set (hC_int n hb hb)
          (ae_of_all _ fun u ↦ mul_nonneg
            (mul_nonneg (by dsimp only [H]; split_ifs <;> norm_num) ENNReal.toReal_nonneg)
            (hlam_nn u))
          (Ioc_subset_Ioc_right hab).eventuallySubset
        have hsub2 : (∫ u in Ioc 0 a, H n u ω * G.real (Iic (a - u)) * lam u) ≤
            ∫ u in Ioc 0 a, H n u ω * G.real (Iic (b - u)) * lam u := by
          refine setIntegral_mono (hC_int n ha ha) (hC_int n hb ha) fun u ↦ ?_
          have h01 : 0 ≤ H n u ω := by dsimp only [H]; split_ifs <;> norm_num
          have hGmono : G.real (Iic (a - u)) ≤ G.real (Iic (b - u)) :=
            measureReal_mono (Iic_subset_Iic.mpr (by linarith)) (measure_ne_top G _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGmono h01) (hlam_nn u)
        exact hsub2.trans hsub1
      · obtain ⟨m, hstep, hGstep⟩ := hgood_grid ε hε
        let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / ((m : ℝ) + 1)
        refine ⟨m + 1, s, Nat.le_add_left 1 m, fun a b hab ↦ by dsimp only [s]; gcongr,
          by simp [s], by dsimp only [s]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)],
          fun j hj n ↦ ?_, fun j hj ↦ ?_⟩
        · have hj_mem := Finset.mem_Icc.mp hj
          have hsn_mem : s (j - 1) ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
            dsimp only [s]; rw [div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - 1 ≤ m + 1))
              hT).trans_eq (mul_comm _ _)⟩
          have hsj_mem : s j ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
            dsimp only [s]; rw [div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_mem.2) hT).trans_eq
              (mul_comm _ _)⟩
          have hle : s (j - 1) ≤ s j := by dsimp only [s]; gcongr; exact_mod_cast Nat.sub_le j 1
          have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hC_int n hsj_mem hsn_mem)
            ((hC_int n hsj_mem hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
          rw [Ioc_union_Ioc_eq_Ioc hsn_mem.1 hle] at hun
          have hsplit : (∫ u in Ioc 0 (s j), H n u ω * G.real (Iic (s j - u)) * lam u) -
              ∫ u in Ioc 0 (s (j - 1)), H n u ω * G.real (Iic (s (j - 1) - u)) * lam u =
              (∫ u in Ioc (s (j - 1)) (s j), H n u ω * G.real (Iic (s j - u)) * lam u) +
                ∫ u in Ioc 0 (s (j - 1)),
                  (H n u ω * G.real (Iic (s j - u)) * lam u -
                    H n u ω * G.real (Iic (s (j - 1) - u)) * lam u) := by
            rw [integral_sub (hC_int n hsj_mem hsn_mem) (hC_int n hsn_mem hsn_mem)]
            linarith
          have hterm1 : ∫ u in Ioc (s (j - 1)) (s j),
              H n u ω * G.real (Iic (s j - u)) * lam u ≤
              ∫ u in Ioc (s (j - 1)) (s j), lam u := by
            refine setIntegral_mono_on
              ((hC_int n hsj_mem hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
              ((hlam_int T hT).mono_set (Ioc_subset_Ioc hsn_mem.1 hsj_mem.2))
              measurableSet_Ioc fun u _ ↦ ?_
            have h01 : 0 ≤ H n u ω ∧ H n u ω ≤ 1 := by dsimp only [H]; split_ifs <;> norm_num
            have hG01 : 0 ≤ G.real (Iic (s j - u)) ∧ G.real (Iic (s j - u)) ≤ 1 :=
              ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
            exact mul_le_of_le_one_left (hlam_nn u)
              ((mul_le_of_le_one_left hG01.1 h01.2).trans hG01.2)
          have hterm2 : ∫ u in Ioc 0 (s (j - 1)),
              (H n u ω * G.real (Iic (s j - u)) * lam u -
                H n u ω * G.real (Iic (s (j - 1) - u)) * lam u) ≤
              (ε / (2 * (Λ_real_T + 1))) * Λ_real_T := by
            have hconst_int : IntegrableOn (fun u ↦ (ε / (2 * (Λ_real_T + 1))) * lam u)
                (Ioc 0 (s (j - 1))) volume :=
              ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right hsn_mem.2)).const_mul _
            have hle_pt : ∫ u in Ioc 0 (s (j - 1)),
                (H n u ω * G.real (Iic (s j - u)) * lam u -
                  H n u ω * G.real (Iic (s (j - 1) - u)) * lam u) ≤
                ∫ u in Ioc 0 (s (j - 1)), (ε / (2 * (Λ_real_T + 1))) * lam u := by
              refine setIntegral_mono ((hC_int n hsj_mem hsn_mem).sub (hC_int n hsn_mem hsn_mem))
                hconst_int fun u ↦ ?_
              have h01 : 0 ≤ H n u ω ∧ H n u ω ≤ 1 := by dsimp only [H]; split_ifs <;> norm_num
              have hsub_u : |(s j - u) - (s (j - 1) - u)| ≤ T / ((m : ℝ) + 1) := by
                have heq : (s j - u) - (s (j - 1) - u) = T / ((m : ℝ) + 1) := by
                  dsimp only [s]; rw [Nat.cast_sub hj_mem.1, Nat.cast_one]; ring
                rw [heq, abs_of_nonneg (by positivity)]
              have hGdiff := (le_abs_self _).trans (hGstep (s j - u) (s (j - 1) - u) hsub_u)
              have hfac : H n u ω * G.real (Iic (s j - u)) * lam u -
                  H n u ω * G.real (Iic (s (j - 1) - u)) * lam u =
                  H n u ω * (G.real (Iic (s j - u)) - G.real (Iic (s (j - 1) - u))) * lam u := by
                ring
              rw [hfac]
              refine mul_le_mul_of_nonneg_right ?_ (hlam_nn u)
              have hnn : 0 ≤ G.real (Iic (s j - u)) - G.real (Iic (s (j - 1) - u)) :=
                sub_nonneg.mpr (measureReal_mono (Iic_subset_Iic.mpr (by linarith))
                  (measure_ne_top G _))
              exact (mul_le_of_le_one_left hnn h01.2).trans hGdiff
            calc _ ≤ ∫ u in Ioc 0 (s (j - 1)), (ε / (2 * (Λ_real_T + 1))) * lam u := hle_pt
              _ = (ε / (2 * (Λ_real_T + 1))) * ∫ u in Ioc 0 (s (j - 1)), lam u :=
                  integral_const_mul _ _
              _ ≤ (ε / (2 * (Λ_real_T + 1))) * Λ_real_T := mul_le_mul_of_nonneg_left
                  (setIntegral_mono_set (hlam_int T hT) (ae_of_all _ fun u ↦ hlam_nn u)
                    (Ioc_subset_Ioc_right hsn_mem.2).eventuallySubset) (by positivity)
          have hterm2' : (ε / (2 * (Λ_real_T + 1))) * Λ_real_T ≤ ε / 2 := by
            rw [show (ε / (2 * (Λ_real_T + 1))) * Λ_real_T =
                (ε / 2) * (Λ_real_T / (Λ_real_T + 1)) by field_simp]
            exact mul_le_of_le_one_right (by positivity)
              ((div_le_one (by linarith)).mpr (by linarith))
          rw [hsplit]
          exact (add_le_add (hterm1.trans (hstep j hj)) (hterm2.trans hterm2')).trans (by linarith)
        · have hsq : s j = q m j := by simp [s, q, hj]
          simpa only [hsq, Real.norm_eq_abs, abs_zero] using (hω_grid m j).2.1.abs
    · refine tendstoUniformlyOn_of_monotoneOn_grid hT
        (fun n s hs t ht hst ↦ div_le_div_of_nonneg_right
          ((zeroBuffer_monotoneOn (cap n) (N0 n ω) (fun k ↦ V0 n k ω) (hω_ord n).2.2
            (fun i ↦ V n i ω)).2.2 hs.1 ht.1 hst) (Nat.cast_nonneg n))
        (fun n s hs t ht hst ↦ setIntegral_mono_set (h1H_int n ht)
          (ae_of_all _ fun u ↦ mul_nonneg
            (sub_nonneg.mpr (by dsimp only [H]; split_ifs <;> norm_num)) (hlam_nn u))
          (Ioc_subset_Ioc_right hst).eventuallySubset)
        (fun n ↦ by simp [zeroBufferBlocked_def])
        fun ε hε ↦ ?_
      obtain ⟨m, hstep, _⟩ := hgood_grid ε hε
      let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / ((m : ℝ) + 1)
      refine ⟨m + 1, s, Nat.le_add_left 1 m, fun a b hab ↦ by dsimp only [s]; gcongr,
        by simp [s], by dsimp only [s]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)],
        fun j hj n ↦ ?_, fun j hj ↦ ?_⟩
      · have hj_mem := Finset.mem_Icc.mp hj
        have hsn_mem : s (j - 1) ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - 1 ≤ m + 1))
            hT).trans_eq (mul_comm _ _)⟩
        have hsj_mem : s j ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_mem.2) hT).trans_eq
            (mul_comm _ _)⟩
        have hle : s (j - 1) ≤ s j := by dsimp only [s]; gcongr; exact_mod_cast Nat.sub_le j 1
        have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (h1H_int n hsn_mem) ((h1H_int n hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
        rw [Ioc_union_Ioc_eq_Ioc hsn_mem.1 hle] at hun
        have hdiff : (∫ u in Ioc 0 (s j), (1 - H n u ω) * lam u) -
            ∫ u in Ioc 0 (s (j - 1)), (1 - H n u ω) * lam u =
            ∫ u in Ioc (s (j - 1)) (s j), (1 - H n u ω) * lam u := by linarith
        rw [hdiff]
        have hle_lam : ∫ u in Ioc (s (j - 1)) (s j), (1 - H n u ω) * lam u ≤
            ∫ u in Ioc (s (j - 1)) (s j), lam u := by
          refine setIntegral_mono_on
            ((h1H_int n hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
            ((hlam_int T hT).mono_set (Ioc_subset_Ioc hsn_mem.1 hsj_mem.2))
            measurableSet_Ioc fun u _ ↦ ?_
          have h01 : 0 ≤ H n u ω := by dsimp only [H]; split_ifs <;> norm_num
          exact mul_le_of_le_one_left (hlam_nn u) (by linarith)
        exact hle_lam.trans ((hstep j hj).trans (by linarith))
      · have hsq : s j = q m j := by simp [s, q, hj]
        simpa only [hsq, Real.norm_eq_abs, abs_zero] using (hω_grid m j).2.2.abs
  exact ⟨hmain_ae.mono fun _ h ↦ h.1, hmain_ae.mono fun _ h ↦ h.2.1,
    hmain_ae.mono fun _ h ↦ h.2.2⟩

end MartingaleUniformConvergence

end Papers.arxiv_2511_07650
