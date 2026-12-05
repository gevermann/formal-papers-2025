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
public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.ZeroBufferQueue
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Papers.arxiv_2511_07650.EmpiricalSurvival
import Papers.arxiv_2511_07650.Volterra
import Papers.arxiv_2511_07650.ZeroBufferMartingale
import Papers.arxiv_2511_07650.ZeroBufferMeasurability

/-!
# Zero-Buffer Loss Queue Subsequential Fluid Limits

Formalizes the Section 3 subsequential fluid limits for the zero-buffer $M_t/G/c_n/c_n$ queue
(`arXiv:2511.07650v2`) using the shared density-law assumptions in `DensityLaws.lean`:

- General capacity-scaled subsequential fluid limit (`zeroBuffer_subseq_fluidLimit_of_cap_gen`) for
  `cap n / n → c` (`0 < c`) and general initial occupancy `N0 n / n → ρ₀` (`0 ≤ ρ₀ ≤ c`).
- Exact specializations to empty-start Proposition 3.2 (`zeroBuffer_subseq_fluidLimit_empty`,
  `\label{prop:weaklimits0}`), general-initial Proposition 3.4 (`zeroBuffer_subseq_fluidLimit`,
  `\label{thm:fluidlimitini0}`), and empty-start `c`-scaled Section 5.2.1
  (`zeroBuffer_subseq_fluidLimit_of_cap_empty`).

## Main declarations

- `Papers.«arxiv-2511.07650».zeroBuffer_subseq_fluidLimit_of_cap_gen`
- `Papers.«arxiv-2511.07650».zeroBuffer_subseq_fluidLimit`
- `Papers.«arxiv-2511.07650».zeroBuffer_subseq_fluidLimit_empty`
- `Papers.«arxiv-2511.07650».zeroBuffer_subseq_fluidLimit_of_cap_empty`

## Source correspondence

- `queue_loss_v2.tex` (`arXiv:2511.07650v2`):
  - Proposition 3.2 (`\label{prop:weaklimits0}`): `zeroBuffer_subseq_fluidLimit_empty`
  - Proposition 3.4 (`\label{thm:fluidlimitini0}`): `zeroBuffer_subseq_fluidLimit`
  - Section 5.2.1: `zeroBuffer_subseq_fluidLimit_of_cap_empty`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section SubsequentialFluidLimit

private lemma zeroBuffer_subseq_w_env {T c : ℝ} (cap : ℕ → ℕ) (N0 : ℕ → ℕ)
    (V0 : ℕ → ℕ → ℝ) (A : ℕ → Measure ℝ)
    (hA_int : ∀ n, ((A n).restrict (Ioi 0)).IsIntegerValued)
    (hA_fin : ∀ n, ∀ S ≥ 0, A n (Ioc 0 S) < ∞) (V : ℕ → ℕ → ℝ)
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    {r : ℕ → ℕ} (hr_tend : Tendsto r atTop atTop)
    {ρ w : ℝ → ℝ} (hρ_cont : ContinuousOn ρ (Icc 0 T))
    (hbarN_unif : TendstoUniformlyOn
      (fun k t ↦ (zeroBufferCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
        (r k : ℝ))
      ρ atTop (Icc 0 T))
    (hw_m : Measurable w) (hw_mem : ∀ u, w u ∈ Icc 0 1)
    (hw_lim : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
        (if zeroBufferLeftCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) u <
            cap (r k)
          then (1 : ℝ) else 0))
        atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1 := by
  let H (n : ℕ) (u : ℝ) : ℝ :=
    if zeroBufferLeftCount (cap n) (N0 n) (V0 n) (A n) (V n) u < cap n then 1 else 0
  have hH_meas (n : ℕ) : Measurable (H n) :=
    Measurable.ite (measurableSet_lt (measurable_zeroBufferLeftCount_time (cap n) (N0 n) (V0 n)
      (hA_int n) (hA_fin n) (V n)) measurable_const) measurable_const measurable_const
  have hH_bd (n : ℕ) (u : ℝ) : 0 ≤ H n u ∧ H n u ≤ 1 := by
    dsimp only [H]; split_ifs <;> norm_num
  have hρ_aesm : AEStronglyMeasurable ρ (volume.restrict (Icc 0 T)) :=
    hρ_cont.aestronglyMeasurable measurableSet_Icc
  let ρ_m : ℝ → ℝ := hρ_aesm.mk ρ
  have hρ_m_meas : Measurable ρ_m := hρ_aesm.stronglyMeasurable_mk.measurable
  have hρ_ae : ρ =ᵐ[volume.restrict (Icc 0 T)] ρ_m := hρ_aesm.ae_eq_mk
  have hr_ae (q : ℕ) : ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
      (if ρ u < c - 1 / ((q : ℝ) + 1) then (1 : ℝ) else 0) ≤ w u := by
    let ε : ℝ := 1 / ((q : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let g_q : ℝ → ℝ := fun u ↦ if ρ_m u < c - ε then 1 else 0
    have hg_q_m : Measurable g_q :=
      Measurable.ite (measurableSet_lt hρ_m_meas measurable_const) measurable_const measurable_const
    have hg_q_bd (u : ℝ) : 0 ≤ g_q u ∧ g_q u ≤ 1 := by
      dsimp only [g_q]; split_ifs <;> norm_num
    have hev_unif := (Metric.tendstoUniformlyOn_iff.mp hbarN_unif) (ε / 3) (by positivity)
    have hev_cap : ∀ᶠ k in atTop, dist ((cap (r k) : ℝ) / (r k : ℝ)) c < ε / 3 :=
      eventually_atTop.mpr
        ((Metric.tendsto_atTop.mp (hcap_lim.comp hr_tend)) (ε / 3) (by positivity))
    have hev_pos : ∀ᶠ k in atTop, 0 < r k := hr_tend (Ioi_mem_atTop 0)
    have hg_le : ∀ᶠ k in atTop, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), g_q u ≤ H (r k) u := by
      filter_upwards [hev_unif, hev_cap, hev_pos] with k hk_unif hk_cap hk_pos
      have hIoc : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)),
          (if ρ u < c - ε then (1 : ℝ) else 0) ≤ H (r k) u := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine ae_of_all _ fun u hu ↦ ?_
        by_cases hρu : ρ u < c - ε
        · simp only [hρu, ↓reduceIte]
          have hsub_nhds : 𝓝[<] u ≤ 𝓝[Icc 0 T] u :=
            le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
              (Filter.mem_of_superset (Ioo_mem_nhdsLT hu.1)
                fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hu.2⟩))
          have hρ_left : Tendsto ρ (𝓝[<] u) (𝓝 (ρ u)) :=
            (hρ_cont.continuousWithinAt ⟨hu.1.le, hu.2⟩).mono_left hsub_nhds
          have h1 : ∀ᶠ s in 𝓝[<] u, s ∈ Icc 0 T :=
            Filter.mem_of_superset (Ioo_mem_nhdsLT hu.1)
              fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hu.2⟩
          have h2 : ∀ᶠ s in 𝓝[<] u, ρ s < ρ u + ε / 3 := hρ_left (Iio_mem_nhds (by linarith))
          have h3 := (zeroBufferLeftCount_eventuallyEq (cap (r k)) (N0 (r k)) (V0 (r k))
            (hA_int (r k)) (hA_fin (r k)) (V (r k)) hu.1).1
          obtain ⟨s, ⟨hs_mem, hρs⟩, hcnt_eq⟩ := ((h1.and h2).and h3).exists
          have hdist_u := hk_unif s hs_mem
          rw [Real.dist_eq, abs_sub_comm, abs_lt] at hdist_u
          rw [Real.dist_eq, abs_lt] at hk_cap
          have hn_pos : (0 : ℝ) < r k := by exact_mod_cast hk_pos
          have hlt_real : (zeroBufferLeftCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k))
              (V (r k)) u : ℝ) / (r k : ℝ) < (cap (r k) : ℝ) / (r k : ℝ) := by
            rw [← hcnt_eq]
            linarith [hdist_u.2, hk_cap.1]
          have hlt_nat : zeroBufferLeftCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k))
              (V (r k)) u < cap (r k) := by
            exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp hlt_real
          dsimp only [H]
          simp only [hlt_nat, ↓reduceIte, le_rfl]
        · simp only [hρu, ↓reduceIte]
          exact (hH_bd (r k) u).1
      rw [restrict_Ioc_eq_restrict_Icc] at hIoc
      filter_upwards [hIoc, hρ_ae] with u hu hρ_eq
      dsimp only [g_q]
      rwa [← hρ_eq]
    have h_m_le := l1_subseq_lim_eq_ae hw_m hw_mem (fun k ↦ H (r k))
      (fun k ↦ (hH_meas (r k)).aestronglyMeasurable) (fun k ↦ hH_bd (r k)) hw_lim
      hg_q_m hg_q_bd hg_le
    filter_upwards [h_m_le, hρ_ae] with u hu hρ_eq
    dsimp only [g_q] at hu
    rwa [hρ_eq]
  filter_upwards [ae_all_iff.mpr hr_ae] with u hu
  refine ⟨?_, (hw_mem u).2⟩
  by_cases hρu : ρ u < c
  · simp only [hρu, ↓reduceIte]
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.mpr hρu)
    have hlt : ρ u < c - 1 / ((q : ℝ) + 1) := by linarith
    simpa only [hlt, ↓reduceIte] using hu q
  · simp only [hρu, ↓reduceIte]
    exact (hw_mem u).1

private def zeroBufferBusyInd (cap : ℕ → ℕ) (N0 : ℕ → ℕ) (V0 : ℕ → ℕ → ℝ) (A : ℕ → Measure ℝ)
    (V : ℕ → ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if zeroBufferLeftCount (cap n) (N0 n) (V0 n) (A n) (V n) u < cap n then 1 else 0

private def zeroBufferY (G : Measure ℝ) (lam v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioc 0 t, v u * (1 - (cdf G (t - u) : ℝ)) * lam u

private lemma zeroBuffer_subseq_barN_unif {T c : ℝ} {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {cap : ℕ → ℕ} (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (N0 : ℕ → ℕ) (hN0_le : ∀ n, N0 n ≤ cap n) (V0 : ℕ → ℕ → ℝ) (A : ℕ → Measure ℝ)
    (hA_int : ∀ n, ((A n).restrict (Ioi 0)).IsIntegerValued)
    (hA_ord : ∀ n, ∀ x > 0, A n {x} ≤ 1)
    (hA_fin : ∀ n, ∀ S ≥ 0, A n (Ioc 0 S) < ∞)
    (V : ℕ → ℕ → ℝ) (hH_meas : ∀ n, Measurable (zeroBufferBusyInd cap N0 V0 A V n))
    (hH_bd : ∀ n u, 0 ≤ zeroBufferBusyInd cap N0 V0 A V n u ∧
      zeroBufferBusyInd cap N0 V0 A V n u ≤ 1)
    {r : ℕ → ℕ} (hr_tend : Tendsto r atTop atTop)
    {initLim w : ℝ → ℝ}
    (hinit_unif : TendstoUniformlyOn
      (fun k t ↦ (1 / (r k : ℝ)) * ∑ j ∈ Finset.range (N0 (r k)),
        if t < V0 (r k) j then (1 : ℝ) else 0)
      initLim atTop (Icc 0 T))
    (hB_unif : TendstoUniformlyOn
      (fun k t ↦ (zeroBufferAdmitted (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t :
          ℝ) / (r k : ℝ) -
        ∫ u in Ioc 0 t, zeroBufferBusyInd cap N0 V0 A V (r k) u * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T))
    (hC_unif : TendstoUniformlyOn
      (fun k t ↦ (zeroBufferDepartedNew (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k))
          (V (r k)) t : ℝ) / (r k : ℝ) -
        ∫ u in Ioc 0 t, zeroBufferBusyInd cap N0 V0 A V (r k) u * G.real (Iic (t - u)) * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T))
    (hY_unif : TendstoUniformlyOn
      (fun k t ↦ zeroBufferY G lam (zeroBufferBusyInd cap N0 V0 A V (r k)) t)
      (fun t ↦ zeroBufferY G lam w t) atTop (Icc 0 T)) :
    TendstoUniformlyOn
      (fun k t ↦ (zeroBufferCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
        (r k : ℝ))
      (fun t ↦ initLim t + zeroBufferY G lam w t) atTop (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, 0 ≤ initLim t + zeroBufferY G lam w t ∧
        initLim t + zeroBufferY G lam w t ≤ c := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hcdf_m : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) :=
    (Measure.continuous_cdf_of_noAtoms G).measurable
  have hbarN_eq (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (zeroBufferCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
          (r k : ℝ) =
        ((1 / (r k : ℝ)) * ∑ j ∈ Finset.range (N0 (r k)),
          if t < V0 (r k) j then (1 : ℝ) else 0) +
        ((zeroBufferAdmitted (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
            (r k : ℝ) -
          ∫ u in Ioc 0 t, zeroBufferBusyInd cap N0 V0 A V (r k) u * lam u) -
        ((zeroBufferDepartedNew (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
            (r k : ℝ) -
          ∫ u in Ioc 0 t,
            zeroBufferBusyInd cap N0 V0 A V (r k) u * G.real (Iic (t - u)) * lam u) +
        zeroBufferY G lam (zeroBufferBusyInd cap N0 V0 A V (r k)) t := by
    let n := r k
    have hbal := (zeroBufferCount_eq_init_add_admitted_sub (cap n) (N0 n) (V0 n)
      (A n) (hA_int n) (hA_fin n) (V n) ht.1).1
    have hint1 : IntegrableOn (fun u ↦ zeroBufferBusyInd cap N0 V0 A V n u * lam u) (Ioc 0 t)
        volume :=
      (hlam_int.mono_set (Ioc_subset_Ioc_right ht.2)).mono'
        (((hH_meas n).mul hlam_meas).aestronglyMeasurable) (ae_of_all _ fun u ↦ by
          have h01 := hH_bd n u
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg (hlam_nn u)]
          exact mul_le_of_le_one_left (hlam_nn u) h01.2)
    have hmeas2 : Measurable fun u ↦
        zeroBufferBusyInd cap N0 V0 A V n u * G.real (Iic (t - u)) * lam u := by
      simp_rw [← cdf_eq_measureReal_Iic G]
      exact ((hH_meas n).mul (hcdf_m.comp (measurable_const.sub measurable_id))).mul hlam_meas
    have hint2 : IntegrableOn
        (fun u ↦ zeroBufferBusyInd cap N0 V0 A V n u * G.real (Iic (t - u)) * lam u)
        (Ioc 0 t) volume :=
      (hlam_int.mono_set (Ioc_subset_Ioc_right ht.2)).mono' hmeas2.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          have h01 := hH_bd n u
          have hG01 : 0 ≤ G.real (Iic (t - u)) ∧ G.real (Iic (t - u)) ≤ 1 :=
            ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg hG01.1,
            abs_of_nonneg (hlam_nn u)]
          exact mul_le_of_le_one_left (hlam_nn u)
            ((mul_le_of_le_one_left hG01.1 h01.2).trans hG01.2))
    have hY_eq : zeroBufferY G lam (zeroBufferBusyInd cap N0 V0 A V n) t =
        (∫ u in Ioc 0 t, zeroBufferBusyInd cap N0 V0 A V n u * lam u) -
          ∫ u in Ioc 0 t, zeroBufferBusyInd cap N0 V0 A V n u * G.real (Iic (t - u)) * lam u := by
      rw [zeroBufferY, ← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      rw [cdf_eq_measureReal_Iic G]
      ring
    rw [hbal, add_sub_assoc, add_div, div_eq_mul_inv, mul_comm _ ((n : ℝ)⁻¹), ← one_div,
      sub_div, hY_eq]
    ring
  have hbarN_unif : TendstoUniformlyOn
      (fun k t ↦ (zeroBufferCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
        (r k : ℝ))
      (fun t ↦ initLim t + zeroBufferY G lam w t) atTop (Icc 0 T) := by
    have hsum := ((hinit_unif.add hB_unif).sub hC_unif).add hY_unif
    have hsum' : TendstoUniformlyOn
        (fun k t ↦ (1 / (r k : ℝ)) * ∑ j ∈ Finset.range (N0 (r k)),
          (if t < V0 (r k) j then (1 : ℝ) else 0) +
          ((zeroBufferAdmitted (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
              (r k : ℝ) -
            ∫ u in Ioc 0 t, zeroBufferBusyInd cap N0 V0 A V (r k) u * lam u) -
          ((zeroBufferDepartedNew (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t :
              ℝ) / (r k : ℝ) -
            ∫ u in Ioc 0 t,
              zeroBufferBusyInd cap N0 V0 A V (r k) u * G.real (Iic (t - u)) * lam u) +
          zeroBufferY G lam (zeroBufferBusyInd cap N0 V0 A V (r k)) t)
        (fun t ↦ initLim t + zeroBufferY G lam w t) atTop (Icc 0 T) :=
      hsum.congr_right fun t _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
    exact hsum'.congr (Eventually.of_forall fun k t ht ↦ (hbarN_eq k ht).symm)
  refine ⟨hbarN_unif, fun t ht ↦ ?_⟩
  have hpt := hbarN_unif.tendsto_at ht
  have hcap_sub : Tendsto (fun k ↦ (cap (r k) : ℝ) / (r k : ℝ)) atTop (𝓝 c) :=
    hcap_lim.comp hr_tend
  have hle_k (k : ℕ) :
      0 ≤ (zeroBufferCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
          (r k : ℝ) ∧
        (zeroBufferCount (cap (r k)) (N0 (r k)) (V0 (r k)) (A (r k)) (V (r k)) t : ℝ) /
            (r k : ℝ) ≤
          (cap (r k) : ℝ) / (r k : ℝ) := by
    refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)⟩
    exact_mod_cast (zeroBufferCount_le_cap (hN0_le (r k)) (V0 (r k))
      (hA_int (r k)) (hA_ord (r k)) (hA_fin (r k)) (V (r k))).1 t ht.1
  exact ⟨ge_of_tendsto hpt (Eventually.of_forall fun k ↦ (hle_k k).1),
    le_of_tendsto_of_tendsto hpt hcap_sub (Eventually.of_forall fun k ↦ (hle_k k).2)⟩

private lemma zeroBuffer_subseq_omega {T c : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {cap : ℕ → ℕ} (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (N0 : ℕ → ℕ) (hN0_le : ∀ n, N0 n ≤ cap n) (V0 : ℕ → ℕ → ℝ) (A : ℕ → Measure ℝ)
    (hA_int : ∀ n, ((A n).restrict (Ioi 0)).IsIntegerValued)
    (hA_ord : ∀ n, ∀ x > 0, A n {x} ≤ 1)
    (hA_fin : ∀ n, ∀ S ≥ 0, A n (Ioc 0 S) < ∞)
    (V : ℕ → ℕ → ℝ)
    {initLim : ℝ → ℝ} (hinit_cont : Continuous initLim)
    (hinit_ev : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range (N0 n), (if t < V0 n k then (1 : ℝ) else 0) -
        initLim t| ≤ ε)
    (hB_ev : TendstoUniformlyOn
      (fun n t ↦ (zeroBufferAdmitted (cap n) (N0 n) (V0 n) (A n) (V n) t : ℝ) / (n : ℝ) -
        ∫ u in Ioc 0 t,
          (if zeroBufferLeftCount (cap n) (N0 n) (V0 n) (A n) (V n) u < cap n
            then (1 : ℝ) else 0) * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T))
    (hC_ev : TendstoUniformlyOn
      (fun n t ↦ (zeroBufferDepartedNew (cap n) (N0 n) (V0 n) (A n) (V n) t : ℝ) / (n : ℝ) -
        ∫ u in Ioc 0 t,
          (if zeroBufferLeftCount (cap n) (N0 n) (V0 n) (A n) (V n) u < cap n
            then (1 : ℝ) else 0) * G.real (Iic (t - u)) * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T))
    {m : ℕ → ℕ} (hm_mono : StrictMono m) :
    ∃ (φ : ℕ → ℕ) (ρ w : ℝ → ℝ), StrictMono φ ∧
      ContinuousOn ρ (Icc 0 T) ∧
      Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      TendstoUniformlyOn
        (fun k t ↦ (zeroBufferCount (cap (m (φ k))) (N0 (m (φ k)))
          (V0 (m (φ k))) (A (m (φ k))) (V (m (φ k))) t : ℝ) / (m (φ k) : ℝ))
        ρ atTop (Icc 0 T) ∧
      (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
        Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
          (if zeroBufferLeftCount (cap (m (φ k))) (N0 (m (φ k)))
              (V0 (m (φ k))) (A (m (φ k))) (V (m (φ k))) u < cap (m (φ k))
            then (1 : ℝ) else 0))
          atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) ∧
      (∀ t ∈ Icc 0 T,
        ρ t = initLim t + ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
        (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hH_meas (n : ℕ) : Measurable (zeroBufferBusyInd cap N0 V0 A V n) := by
    unfold zeroBufferBusyInd
    exact Measurable.ite (measurableSet_lt (measurable_zeroBufferLeftCount_time (cap n) (N0 n)
      (V0 n) (hA_int n) (hA_fin n) (V n)) measurable_const) measurable_const measurable_const
  have hH_bd (n : ℕ) (u : ℝ) :
      0 ≤ zeroBufferBusyInd cap N0 V0 A V n u ∧ zeroBufferBusyInd cap N0 V0 A V n u ≤ 1 := by
    unfold zeroBufferBusyInd; split_ifs <;> norm_num
  obtain ⟨φ, w, hφ_mono, hw_m, hw_mem, hw_lim⟩ :=
    exists_subseq_weakStar_Icc (fun k ↦ (hH_meas (m k)).aestronglyMeasurable)
      (fun k u _ ↦ hH_bd (m k) u)
  obtain ⟨hY_cont, hY_unif⟩ := survival_conv_tendstoUniformlyOn hT hlam_meas hlam_nn hlam_int G
    (fun k ↦ hH_meas (m (φ k))) (fun k ↦ hH_bd (m (φ k))) hw_m hw_mem hw_lim
  have hY_cont' : ContinuousOn (fun t ↦ zeroBufferY G lam w t) (Icc 0 T) := hY_cont
  have hY_unif' : TendstoUniformlyOn
      (fun k t ↦ zeroBufferY G lam (zeroBufferBusyInd cap N0 V0 A V (m (φ k))) t)
      (fun t ↦ zeroBufferY G lam w t) atTop (Icc 0 T) := hY_unif
  have hρ_cont : ContinuousOn (fun t ↦ initLim t + zeroBufferY G lam w t) (Icc 0 T) :=
    hinit_cont.continuousOn.add hY_cont'
  have hsub_tend : Tendsto (fun k ↦ m (φ k)) atTop atTop := (hm_mono.comp hφ_mono).tendsto_atTop
  have hinit_unif : TendstoUniformlyOn
      (fun k t ↦ (1 / (m (φ k) : ℝ)) * ∑ j ∈ Finset.range (N0 (m (φ k))),
        if t < V0 (m (φ k)) j then (1 : ℝ) else 0)
      initLim atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev := hsub_tend.eventually (hinit_ev (ε / 2) (half_pos hε))
    filter_upwards [hev] with k hk t _
    rw [Real.dist_eq, abs_sub_comm]
    exact (hk t).trans_lt (half_lt_self hε)
  have hB_unif : TendstoUniformlyOn
      (fun k t ↦ (zeroBufferAdmitted (cap (m (φ k))) (N0 (m (φ k)))
          (V0 (m (φ k))) (A (m (φ k))) (V (m (φ k))) t : ℝ) / (m (φ k) : ℝ) -
        ∫ u in Ioc 0 t, zeroBufferBusyInd cap N0 V0 A V (m (φ k)) u * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := hsub_tend.eventually (Metric.tendstoUniformlyOn_iff.mp hB_ev ε hε)
    simp_rw [zeroBufferBusyInd]
    exact h
  have hC_unif : TendstoUniformlyOn
      (fun k t ↦ (zeroBufferDepartedNew (cap (m (φ k))) (N0 (m (φ k)))
          (V0 (m (φ k))) (A (m (φ k))) (V (m (φ k))) t : ℝ) / (m (φ k) : ℝ) -
        ∫ u in Ioc 0 t,
          zeroBufferBusyInd cap N0 V0 A V (m (φ k)) u * G.real (Iic (t - u)) * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := hsub_tend.eventually (Metric.tendstoUniformlyOn_iff.mp hC_ev ε hε)
    simp_rw [zeroBufferBusyInd]
    exact h
  obtain ⟨hbarN_unif, hρ_bd⟩ := zeroBuffer_subseq_barN_unif hlam_meas hlam_nn hlam_int hG
    hcap_lim N0 hN0_le V0 A hA_int hA_ord hA_fin V hH_meas hH_bd hsub_tend hinit_unif
    hB_unif hC_unif hY_unif'
  have hw_lim' : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
        (if zeroBufferLeftCount (cap (m (φ k))) (N0 (m (φ k)))
            (V0 (m (φ k))) (A (m (φ k))) (V (m (φ k))) u < cap (m (φ k))
          then (1 : ℝ) else 0))
        atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u)) := by
    intro ψ hψ
    have h := hw_lim ψ hψ
    simp_rw [zeroBufferBusyInd] at h
    exact h
  have hw_env := zeroBuffer_subseq_w_env cap N0 V0 A hA_int hA_fin V
    hcap_lim hsub_tend hρ_cont hbarN_unif hw_m hw_mem hw_lim'
  refine ⟨φ, fun t ↦ initLim t + zeroBufferY G lam w t, w, ?_⟩
  refine ⟨hφ_mono, hρ_cont, hw_m, hw_mem, hbarN_unif, hw_lim', ?_, hρ_bd, hw_env⟩
  intro t _
  simp only [zeroBufferY]

/-- General subsequential fluid limit for the zero-buffer $M_t/G/c_n/c_n$ system with capacity
`cap n / n → c` (`0 < c`) and general initial survival convergence (`\label{prop:weaklimits0}`,
`\label{thm:fluidlimitini0}`). -/
theorem zeroBuffer_subseq_fluidLimit_of_cap_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {c : ℝ} {cap : ℕ → ℕ}
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
    (hN0_le : ∀ n ω, N0 n ω ≤ cap n)
    {V0 : ℕ → ℕ → Ω → ℝ} (hV0_meas : ∀ n k, Measurable (V0 n k))
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hInitA : ∀ n, IndepFun (fun ω ↦ (N0 n ω, fun k ↦ V0 n k ω)) (A n) P)
    (hInitA_V : ∀ n, IndepFun (fun ω ↦ ((N0 n ω, fun k ↦ V0 n k ω), A n ω))
      (fun ω i ↦ V n i ω) P)
    {initLim : ℝ → ℝ} (hinit_cont : Continuous initLim)
    (hinit_conv : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range (N0 n ω), (if t < V0 n k ω then (1 : ℝ) else 0) -
        initLim t| ≤ ε)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ w : ℝ → ℝ), StrictMono φ ∧
        ContinuousOn ρ (Icc 0 T) ∧
        Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
        TendstoUniformlyOn
          (fun k t ↦ (zeroBufferCount (cap (m (φ k))) (N0 (m (φ k)) ω)
            (fun j ↦ V0 (m (φ k)) j ω) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
            (m (φ k) : ℝ))
          ρ atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if zeroBufferLeftCount (cap (m (φ k))) (N0 (m (φ k)) ω)
                (fun j ↦ V0 (m (φ k)) j ω) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u <
                cap (m (φ k))
              then (1 : ℝ) else 0))
            atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = initLim t + ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  let Λ : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))
  have hΛ_null (n : ℕ) : NullSingletonClass (Λ n) :=
    ⟨fun x ↦ by
      rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]⟩
  have hΛ_fin (n : ℕ) : ∀ S ≥ 0, Λ n (Ioc 0 S) < ∞ := fun S hS ↦ by
    rw [withDensity_apply _ measurableSet_Ioc]
    have hint := (hlam_int S hS).const_mul (n : ℝ)
    have heq : (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) = fun u ↦ ‖(n : ℝ) * lam u‖ₑ := by
      ext u; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    rw [heq]; exact hint.2
  have hA_ord (n : ℕ) : IsOrderlyCountingMeasure (A n) P :=
    @isOrderlyCountingMeasure_of_isPoissonRandomMeasure Ω _ P (A n) (Λ n) (hA_prm n)
      (hΛ_null n) (hΛ_fin n)
  have hA_ord_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ((A n ω).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ x > 0, A n ω {x} ≤ 1) ∧ (∀ S ≥ 0, A n ω (Ioc 0 S) < ∞) :=
    ae_all_iff.mpr hA_ord
  have hmart := zeroBuffer_compensated_tendsto_zero_ae hlam_meas hlam_nn hlam_int
    (G := G) (cap := cap) hN0_meas hV0_meas hA_prm hV_meas hV_indep hV_law hInitA hInitA_V hT
  filter_upwards [hinit_conv, hA_ord_all, hmart.1, hmart.2.1] with
      ω hω_init hω_ord hω_B hω_C m hm_mono
  exact zeroBuffer_subseq_omega hT hlam_meas hlam_nn (hlam_int T hT) hG hcap_lim
    (fun n ↦ N0 n ω) (fun n ↦ hN0_le n ω) (fun n k ↦ V0 n k ω) (fun n ↦ A n ω)
    (fun n ↦ (hω_ord n).1) (fun n ↦ (hω_ord n).2.1) (fun n ↦ (hω_ord n).2.2)
    (fun n i ↦ V n i ω) hinit_cont hω_init hω_B hω_C hm_mono

/-- Subsequential fluid limit for the zero-buffer $M_t/G/n/n$ system with general initial
conditions and empirical survival convergence. -/
theorem zeroBuffer_subseq_fluidLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Icc 0 1) {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
    (hN0_le : ∀ n ω, N0 n ω ≤ n)
    (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 ρ₀))
    {V0 : ℕ → ℕ → Ω → ℝ} (hV0_meas : ∀ n k, Measurable (V0 n k))
    (hV0_indep : ∀ n, iIndepFun (V0 n) P)
    (hNV0_indep : ∀ n, IndepFun (N0 n) (fun ω k ↦ V0 n k ω) P)
    {F_meas : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_meas n)]
    (hV0_law : ∀ n k, HasLaw (V0 n k) (F_meas n) P)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ}
    (hF_lim : HasDensityOnPos F_lim f)
    (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hInitA : ∀ n, IndepFun (fun ω ↦ (N0 n ω, fun k ↦ V0 n k ω)) (A n) P)
    (hInitA_V : ∀ n, IndepFun (fun ω ↦ ((N0 n ω, fun k ↦ V0 n k ω), A n ω))
      (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ w : ℝ → ℝ), StrictMono φ ∧
        ContinuousOn ρ (Icc 0 T) ∧
        Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
        TendstoUniformlyOn
          (fun k t ↦ (zeroBufferCount (m (φ k)) (N0 (m (φ k)) ω)
            (fun j ↦ V0 (m (φ k)) j ω) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
            (m (φ k) : ℝ))
          ρ atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if zeroBufferLeftCount (m (φ k)) (N0 (m (φ k)) ω)
                (fun j ↦ V0 (m (φ k)) j ω) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u <
                m (φ k)
              then (1 : ℝ) else 0))
            atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
            ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          (if ρ u < 1 then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) := by
  have : NullSingletonClass F_lim := hF_lim.nullSingletonClass
  have hcap_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n : ℝ))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact (div_self hn0).symm⟩)
  have hinit_cont : Continuous (fun t ↦ ρ₀ * (1 - (cdf F_lim t : ℝ))) :=
    continuous_const.mul (continuous_const.sub (Measure.continuous_cdf_of_noAtoms F_lim))
  have hinit_conv := tendsto_sup_empiricalSurvival_ae hN0_meas hV0_meas hV0_indep hNV0_indep
    hV0_law hF_unif hρ₀.1 hN0_lim
  exact zeroBuffer_subseq_fluidLimit_of_cap_gen hlam_meas hlam_nn hlam_int hG
    hcap_lim hN0_meas hN0_le hV0_meas hA_prm hV_meas hV_indep hV_law hInitA hInitA_V
    hinit_cont hinit_conv hT

/-- Empty-start subsequential fluid limit for the $c$-scaled zero-buffer $M_t/G/c_n/c_n$ system
with `cap n / n → c` (`0 < c`). -/
theorem zeroBuffer_subseq_fluidLimit_of_cap_empty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {c : ℝ} {cap : ℕ → ℕ}
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ w : ℝ → ℝ), StrictMono φ ∧
        ContinuousOn ρ (Icc 0 T) ∧
        Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
        TendstoUniformlyOn
          (fun k t ↦ (zeroBufferCount (cap (m (φ k))) 0 (fun _ ↦ 0) (A (m (φ k)) ω)
            (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          ρ atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if zeroBufferLeftCount (cap (m (φ k))) 0 (fun _ ↦ 0) (A (m (φ k)) ω)
                (fun i ↦ V (m (φ k)) i ω) u < cap (m (φ k))
              then (1 : ℝ) else 0))
            atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) := by
  have hInitA (n : ℕ) : IndepFun (fun _ : Ω ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ))) (A n) P := by
    rw [IndepFun_iff]
    rintro _ _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩
    by_cases hc0 : ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)) ∈ s
    · simp [hc0]
    · simp [hc0]
  have hInitA_V (n : ℕ) :
      IndepFun (fun ω ↦ (((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)), A n ω)) (fun ω i ↦ V n i ω) P := by
    have hcomp := (hAV_indep n).comp
      (Measurable.prodMk
        (measurable_const : Measurable fun _ : Measure ℝ ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)))
        measurable_id)
      measurable_id
    simpa [Function.comp_def] using hcomp
  have hinit_conv : ∀ᵐ _ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ _t : ℝ,
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range 0, (if _t < (0 : ℝ) then (1 : ℝ) else 0) - 0| ≤ ε :=
    ae_of_all _ fun _ ε hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩
  simpa using zeroBuffer_subseq_fluidLimit_of_cap_gen hlam_meas hlam_nn hlam_int hG hcap_lim
    (fun _ ↦ measurable_const) (fun n _ ↦ Nat.zero_le (cap n)) (fun _ _ ↦ measurable_const)
    hA_prm hV_meas hV_indep hV_law hInitA hInitA_V continuous_const
    hinit_conv hT

/-- Empty-start subsequential fluid limit for the zero-buffer $M_t/G/n/n$ system. -/
theorem zeroBuffer_subseq_fluidLimit_empty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ w : ℝ → ℝ), StrictMono φ ∧
        ContinuousOn ρ (Icc 0 T) ∧
        Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
        TendstoUniformlyOn
          (fun k t ↦ (zeroBufferCount (m (φ k)) 0 (fun _ ↦ 0) (A (m (φ k)) ω)
            (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          ρ atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if zeroBufferLeftCount (m (φ k)) 0 (fun _ ↦ 0) (A (m (φ k)) ω)
                (fun i ↦ V (m (φ k)) i ω) u < m (φ k)
              then (1 : ℝ) else 0))
            atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          (if ρ u < 1 then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) := by
  have hcap_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n : ℝ))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact (div_self hn0).symm⟩)
  exact zeroBuffer_subseq_fluidLimit_of_cap_empty hlam_meas hlam_nn hlam_int hG
    hcap_lim hA_prm hV_meas hV_indep hV_law hAV_indep hT

end SubsequentialFluidLimit

end Papers.arxiv_2511_07650
