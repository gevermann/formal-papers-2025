module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, Syed Abbas, "Set-Valued
   Riemann-Liouville integral and some Regular Selections", arXiv:2512.23584 (v2),
   https://arxiv.org/abs/2512.23584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23584.MeasurableSelections

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.Calculus.FuzzyNumber.Metric

/-!
# Basic Properties of the Set-Valued Riemann–Liouville Fractional Integral

Formalizes Theorems 3.1–3.4 of Section 3 (`\section{Main Results}`,
`New_Arxiv_Version.tex:343-593`) of Subhash Chandra and Syed Abbas, *Set-valued Riemann-Liouville
integral and some regular selections* (`arXiv:2512.23584v2`), under standard Lean axioms:

- **Theorem 3.1 (`\label{convex}`, `New_Arxiv_Version.tex:346-370`)**: Convexity of
  ${}_a\mathfrak{J}^\rho F(u)$ when $F(t)$ is convex on $[a, b]$ (`convex_setValuedRLIntegral`).
- **Theorem 3.2 (`\label{THnonempty}`, `New_Arxiv_Version.tex:372-407`)**: In v2, Theorem 3.2
  assumes $F$ is Borel-measurable and bounded on $[a, b]$, which is formalized literally by
  `nonempty_setValuedRLIntegral_of_isBoundedSetValuedOn`. The complementary results
  `nonempty_setValuedRLIntegral_of_one_le` (for $\rho \ge 1$) and
  `ae_nonempty_setValuedRLIntegral` (almost everywhere on $[a, b]$ for every $\rho > 0$) establish
  nonemptiness under mere integrable boundedness.
- **Theorem 3.3 (`New_Arxiv_Version.tex:408-440`)**: Quantitative Hausdorff norm bound
  (`hausdorffDist_setValuedRLIntegral_singleton_zero_le`) and boundedness of
  $u \mapsto {}_a\mathfrak{J}^\rho F(u)$ on $[a, b]$ (`isBoundedSetValuedOn_setValuedRLIntegral`).
- **Scalar Continuity & Hölder Bounds**: Continuity of ${}_a J^\rho f$ on $[a, b]$ for
  $f \in L^1([a, b])$ when $\rho \ge 1$
  (`continuousOn_riemannLiouvilleIntegral_of_integrableOn_of_one_le`), $\rho$-Hölder estimate for
  bounded measurable $f$ when $0 < \rho \le 1$
  (`abs_riemannLiouvilleIntegral_sub_le_of_abs_le_of_le_one`), and continuity for bounded measurable
  $f$ for all $\rho > 0$ (`continuousOn_riemannLiouvilleIntegral_of_abs_le`).
- **Theorem 3.4 (`\label{conti}`, `New_Arxiv_Version.tex:442-593`)**: In v2, Theorem 3.4 assumes
  $F$ has nonempty compact values, is Borel-measurable, and is bounded on $[a, b]$, which is
  formalized literally by `theorem_conti_of_isBoundedSetValuedOn`. The complementary result
  `theorem_conti_of_one_le` covers $\rho \ge 1$ under mere integrable boundedness.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Theorem 3.1: Convexity of ${}_a\mathfrak{J}^\rho F(u)$ -/

/-- Theorem 3.1 (`\label{convex}`, `New_Arxiv_Version.tex:346-370`): if $F(t) \subseteq \mathbb{R}$
is convex for every $t \in [a, b]$, then the set-valued Riemann–Liouville fractional integral
${}_a\mathfrak{J}^\rho F(u)$ is convex. -/
theorem convex_setValuedRLIntegral {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (F t)) :
    Convex ℝ (setValuedRLIntegral ρ a b F u) := by
  intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hsum
  rcases mem_setValuedRLIntegral_iff.mp hy₁ with ⟨f, hf, hfrl, rfl⟩
  rcases mem_setValuedRLIntegral_iff.mp hy₂ with ⟨g, hg, hgrl, rfl⟩
  let h : ℝ → ℝ := c₁ • f + c₂ • g
  have hh_sel : IsIntegrableAESelectionOn F h a b := by
    refine isIntegrableAESelectionOn_iff.mpr
      ⟨(hf.integrableOn.smul c₁).add (hg.integrableOn.smul c₂), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf.ae_mem, hg.ae_mem] with t ht hft hgt
    exact hconv t ht hft hgt hc₁ hc₂ hsum
  have hh_rl : RiemannLiouvilleIntegrable ρ a h u := (hfrl.smul c₁).add (hgrl.smul c₂)
  refine mem_setValuedRLIntegral_iff.mpr ⟨h, hh_sel, hh_rl, ?_⟩
  rw [riemannLiouvilleIntegral_add (hfrl.smul c₁) (hgrl.smul c₂),
    riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul]

/-! ### Theorem 3.2: Nonemptiness of ${}_a\mathfrak{J}^\rho F(u)$ -/

/-- Complementary $\rho \ge 1$ version of Theorem 3.2 (`\label{THnonempty}`,
`New_Arxiv_Version.tex:372-407`) under mere integrable boundedness: if $F$ is Borel-measurable,
integrably bounded, and has nonempty values on $[a, b]$, then ${}_a\mathfrak{J}^\rho F(u)$ is
nonempty for every $u \in [a, b]$. -/
theorem nonempty_setValuedRLIntegral_of_one_le {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    (setValuedRLIntegral ρ a b F u).Nonempty := by
  obtain ⟨f, _, hf_meas, hf_sel⟩ :=
    exists_measurable_selection_of_isAnalyticSetValuedOn hB.isAnalyticSetValuedOn hne
  have hf_int : IsIntegrableSelectionOn (Icc a b) volume F f :=
    isIntegrableSelectionOn_of_aestronglyMeasurable hf_meas hf_sel hIB
  exact ⟨riemannLiouvilleIntegral ρ a f u,
    riemannLiouvilleIntegral_mem_setValuedRLIntegral hf_int
      (riemannLiouvilleIntegrable_of_integrableOn_of_one_le hρ hu hf_int.1)⟩

/-- Theorem 3.2 (`\label{THnonempty}`, `New_Arxiv_Version.tex:372-407`): if $F$ is
Borel-measurable, bounded, and has nonempty values on $[a, b]$, then ${}_a\mathfrak{J}^\rho F(u)$
is nonempty for every $\rho > 0$ and every $u \in [a, b]$. -/
theorem nonempty_setValuedRLIntegral_of_isBoundedSetValuedOn {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hB : IsBorelSetValuedOn F a b)
    (hbdd : IsBoundedSetValuedOn F a b) :
    (setValuedRLIntegral ρ a b F u).Nonempty := by
  obtain ⟨f, _, hf_meas, hf_sel⟩ :=
    exists_measurable_selection_of_isAnalyticSetValuedOn hB.isAnalyticSetValuedOn hne
  have hf_int : IsIntegrableSelectionOn (Icc a b) volume F f :=
    isIntegrableSelectionOn_of_aestronglyMeasurable hf_meas hf_sel
      (hbdd.isIntegrablyBoundedOn hne)
  exact ⟨riemannLiouvilleIntegral ρ a f u,
    riemannLiouvilleIntegral_mem_setValuedRLIntegral hf_int
      (riemannLiouvilleIntegrable_of_isBoundedSetValuedOn hρ hu hbdd hf_int)⟩

private lemma setIntegral_sub_rpow_Ioo {ρ c d : ℝ} (hρ : 0 < ρ) (hcd : c ≤ d) :
    ∫ u in Ioo c d, (u - c) ^ (ρ - 1) = (d - c) ^ ρ / ρ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s ^ (ρ - 1)) c, sub_self,
    integral_rpow (Or.inl (by linarith))]
  have h1 : ρ - 1 + 1 = ρ := by ring
  rw [h1, Real.zero_rpow hρ.ne', sub_zero]

private lemma setIntegral_sub_left_rpow_Ioo {ρ c d v : ℝ} (hρ : 0 < ρ) (hcd : c ≤ d) :
    ∫ t in Ioo c d, (v - t) ^ (ρ - 1) = ((v - c) ^ ρ - (v - d) ^ ρ) / ρ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (ρ - 1)) v,
    integral_rpow (Or.inl (by linarith))]
  have h1 : ρ - 1 + 1 = ρ := by ring
  rw [h1]

private lemma ae_riemannLiouvilleIntegrable_of_integrableOn {ρ a b : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hf : IntegrableOn f (Icc a b) volume) :
    ∀ᵐ u ∂(volume.restrict (Icc a b)), RiemannLiouvilleIntegrable ρ a f u := by
  by_cases hab : a < b
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hf_Ioo : IntegrableOn f (Ioo a b) volume := hf.mono_set Ioo_subset_Icc_self
    let μ : Measure ℝ := volume.restrict (Ioo a b)
    let g : ℝ → ℝ := hf_Ioo.aestronglyMeasurable.mk f
    have hg_meas : Measurable g :=
      (hf_Ioo.aestronglyMeasurable.stronglyMeasurable_mk).measurable
    have hfg_ae : f =ᵐ[μ] g := hf_Ioo.aestronglyMeasurable.ae_eq_mk
    have hg_int : Integrable g μ := hf_Ioo.congr_fun_ae hfg_ae
    have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
    let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      if p.2 < p.1 then ENNReal.ofReal (((p.1 - p.2) ^ (ρ - 1) / Real.Gamma ρ) * |g p.2|) else 0
    have hK_meas : Measurable K := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact isOpen_lt continuous_snd continuous_fst |>.measurableSet
      · exact (((continuous_fst.sub continuous_snd).measurable.pow_const (ρ - 1)).div_const _
          |>.mul (continuous_abs.measurable.comp (hg_meas.comp measurable_snd))).ennreal_ofReal
    have hswap : (∫⁻ u, ∫⁻ t, K (u, t) ∂μ ∂μ) = ∫⁻ t, ∫⁻ u, K (u, t) ∂μ ∂μ :=
      lintegral_lintegral_swap hK_meas.aemeasurable
    have hinner_le : ∀ t ∈ Ioo a b,
        (∫⁻ u, K (u, t) ∂μ) ≤
          ENNReal.ofReal ((b - a) ^ ρ / (ρ * Real.Gamma ρ)) * ENNReal.ofReal |g t| := by
      intro t ht
      have hsub_eq : Ioo a b ∩ Ioi t = Ioo t b := by
        ext u
        simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun ⟨⟨_, hub⟩, htu⟩ ↦ ⟨htu, hub⟩, fun ⟨htu, hub⟩ ↦ ⟨⟨ht.1.trans htu, hub⟩, htu⟩⟩
      have hK_ind : (fun u ↦ K (u, t)) =
          (Ioi t).indicator (fun u ↦
            ENNReal.ofReal (((u - t) ^ (ρ - 1) / Real.Gamma ρ) * |g t|)) := by
        ext u
        by_cases htu : t < u
        · simp [K, htu, mem_Ioi]
        · simp [K, htu, mem_Ioi]
      rw [hK_ind, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_comm (Ioi t), hsub_eq]
      have hsplit : ∀ u ∈ Ioo t b,
          ENNReal.ofReal (((u - t) ^ (ρ - 1) / Real.Gamma ρ) * |g t|) =
            ENNReal.ofReal ((u - t) ^ (ρ - 1) / Real.Gamma ρ) * ENNReal.ofReal |g t| := by
        intro u hu
        exact ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.1).le _) hG.le)
      rw [setLIntegral_congr_fun measurableSet_Ioo hsplit,
        lintegral_mul_const _ (by fun_prop)]
      have hker_int :
          IntegrableOn (fun u ↦ (u - t) ^ (ρ - 1) / Real.Gamma ρ) (Ioo t b) volume := by
        have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (ρ - 1)) volume 0 (b - t) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h1 : IntervalIntegrable (fun u : ℝ ↦ (u - t) ^ (ρ - 1)) volume t b := by
          simpa [sub_self] using h0.comp_sub_right t
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).mp h1).div_const _
      have hker_nn :
          0 ≤ᵐ[volume.restrict (Ioo t b)] fun u ↦ (u - t) ^ (ρ - 1) / Real.Gamma ρ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.1).le _) hG.le
      rw [← ofReal_integral_eq_lintegral_ofReal hker_int hker_nn, integral_div,
        setIntegral_sub_rpow_Ioo hρ ht.2.le, div_div]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]) hρ.le)
        (mul_nonneg hρ.le hG.le)
    have htotal_lt : (∫⁻ u, ∫⁻ t, K (u, t) ∂μ ∂μ) < ⊤ := by
      rw [hswap]
      have hle : (∫⁻ t, ∫⁻ u, K (u, t) ∂μ ∂μ) ≤
          ∫⁻ t, ENNReal.ofReal ((b - a) ^ ρ / (ρ * Real.Gamma ρ)) * ENNReal.ofReal |g t| ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hinner_le t ht
      refine lt_of_le_of_lt hle ?_
      rw [lintegral_const_mul _
        (show Measurable (fun t ↦ ENNReal.ofReal |g t|) from
          (continuous_abs.measurable.comp hg_meas).ennreal_ofReal)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hg_fin : (∫⁻ t, ‖g t‖ₑ ∂μ) < ⊤ := hg_int.2
      simpa [Real.eNorm_eq_ofReal_abs] using hg_fin
    have hae_fin : ∀ᵐ u ∂μ, (∫⁻ t, K (u, t) ∂μ) < ⊤ :=
      ae_lt_top hK_meas.lintegral_prod_right' htotal_lt.ne
    filter_upwards [hae_fin, ae_restrict_mem measurableSet_Ioo] with u hu_fin hu_mem
    have hsub : Ioo a u ⊆ Ioo a b := Ioo_subset_Ioo_right hu_mem.2.le
    have hfg_sub : f =ᵐ[volume.restrict (Ioo a u)] g :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hfg_ae
    rw [riemannLiouvilleIntegrable_iff]
    have hmeas_g : AEStronglyMeasurable
        (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) • g t) (volume.restrict (Ioo a u)) :=
      ((((measurable_const.sub measurable_id).pow_const (ρ - 1)).div_const _).aestronglyMeasurable
        ).smul hg_meas.aestronglyMeasurable
    have hg_rl :
        IntegrableOn (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) • g t) (Ioo a u) volume := by
      refine ⟨hmeas_g, ?_⟩
      rw [HasFiniteIntegral]
      have hsub_eq : Ioo a b ∩ Iio u = Ioo a u := by
        ext t
        simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨⟨hat, _⟩, htu⟩ ↦ ⟨hat, htu⟩,
          fun ⟨hat, htu⟩ ↦ ⟨⟨hat, htu.trans hu_mem.2⟩, htu⟩⟩
      have hK_ind : (fun t ↦ K (u, t)) =
          (Iio u).indicator (fun t ↦
            ENNReal.ofReal (((u - t) ^ (ρ - 1) / Real.Gamma ρ) * |g t|)) := by
        ext t
        by_cases htu : t < u
        · simp [K, htu, mem_Iio]
        · simp [K, htu, mem_Iio]
      have hlint_eq : (∫⁻ t in Ioo a u, ‖((u - t) ^ (ρ - 1) / Real.Gamma ρ) • g t‖ₑ) =
          ∫⁻ t, K (u, t) ∂μ := by
        rw [hK_ind, lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, inter_comm (Iio u), hsub_eq]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hkern_nn : 0 ≤ (u - t) ^ (ρ - 1) / Real.Gamma ρ :=
          div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) hG.le
        rw [smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hkern_nn]
      rw [hlint_eq]
      exact hu_fin
    refine hg_rl.congr_fun_ae ?_
    filter_upwards [hfg_sub] with t ht
    rw [ht]
  · have hzero : volume.restrict (Icc a b) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc]
      exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hab))
    rw [hzero]
    simp

/-- Complementary almost-everywhere version of Theorem 3.2 (`\label{THnonempty}`,
`New_Arxiv_Version.tex:372-407`) for all $\rho > 0$ under mere integrable boundedness: if $F$
is Borel-measurable, integrably bounded, and has nonempty values on $[a, b]$, then
${}_a\mathfrak{J}^\rho F(u)$ is nonempty for Lebesgue-almost every $u \in [a, b]$. -/
theorem ae_nonempty_setValuedRLIntegral {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    ∀ᵐ u ∂(volume.restrict (Icc a b)), (setValuedRLIntegral ρ a b F u).Nonempty := by
  obtain ⟨f, _, hf_meas, hf_sel⟩ :=
    exists_measurable_selection_of_isAnalyticSetValuedOn hB.isAnalyticSetValuedOn hne
  have hf_int : IsIntegrableSelectionOn (Icc a b) volume F f :=
    isIntegrableSelectionOn_of_aestronglyMeasurable hf_meas hf_sel hIB
  filter_upwards [ae_riemannLiouvilleIntegrable_of_integrableOn hρ hf_int.1] with u hu_rl
  exact ⟨riemannLiouvilleIntegral ρ a f u,
    riemannLiouvilleIntegral_mem_setValuedRLIntegral hf_int hu_rl⟩

/-! ### Theorem 3.3: Boundedness of ${}_a\mathfrak{J}^\rho F$ -/

private lemma abs_riemannLiouvilleIntegral_le_of_abs_le_ae {ρ a b u M : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b) (hM_nn : 0 ≤ M)
    (hM : ∀ᵐ t ∂(volume.restrict (Ioo a u)), |f t| ≤ M) :
    |riemannLiouvilleIntegral ρ a f u| ≤ (M / Real.Gamma ρ) * ((b - a) ^ ρ / ρ) := by
  have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
  have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (ρ - 1)) volume 0 (u - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (u - t) ^ (ρ - 1)) volume a u := by
    simpa [sub_self] using (h0.comp_sub_left u).symm
  have hker : IntegrableOn (fun t : ℝ ↦ (u - t) ^ (ρ - 1)) (Ioo a u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mp h1
  have hdom : IntegrableOn (fun t : ℝ ↦ (M / Real.Gamma ρ) * (u - t) ^ (ρ - 1)) (Ioo a u) volume :=
    hker.const_mul _
  have hnorm : |riemannLiouvilleIntegral ρ a f u| ≤
      ∫ t in Ioo a u, (M / Real.Gamma ρ) * (u - t) ^ (ρ - 1) := by
    rw [← Real.norm_eq_abs, riemannLiouvilleIntegral_def]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hM] with t ht hft_le
    have hut : 0 < u - t := sub_pos.mpr ht.2
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hut _), abs_of_pos hG]
    calc (u - t) ^ (ρ - 1) / Real.Gamma ρ * |f t|
        ≤ (u - t) ^ (ρ - 1) / Real.Gamma ρ * M :=
          mul_le_mul_of_nonneg_left hft_le (by positivity)
      _ = (M / Real.Gamma ρ) * (u - t) ^ (ρ - 1) := by ring
  have hpow : (u - a) ^ ρ ≤ (b - a) ^ ρ :=
    Real.rpow_le_rpow (sub_nonneg.mpr hu.1) (by linarith [hu.2]) hρ.le
  calc |riemannLiouvilleIntegral ρ a f u|
      ≤ ∫ t in Ioo a u, (M / Real.Gamma ρ) * (u - t) ^ (ρ - 1) := hnorm
    _ = (M / Real.Gamma ρ) * ((u - a) ^ ρ / ρ) := by
        rw [integral_const_mul, setIntegral_sub_left_rpow_Ioo hρ hu.1, sub_self,
          Real.zero_rpow hρ.ne', sub_zero]
    _ ≤ (M / Real.Gamma ρ) * ((b - a) ^ ρ / ρ) := by
        gcongr

private lemma abs_riemannLiouvilleIntegral_le_of_abs_le {ρ a b u M : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b) (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |f t| ≤ M) :
    |riemannLiouvilleIntegral ρ a f u| ≤ (M / Real.Gamma ρ) * ((b - a) ^ ρ / ρ) :=
  abs_riemannLiouvilleIntegral_le_of_abs_le_ae hρ hu hM_nn <|
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      hM t (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2) ht)

/-- Theorem 3.3 quantitative bound (`New_Arxiv_Version.tex:408-440`, line `438`): if $F$ is
Borel-measurable with nonempty values uniformly bounded by $M \ge 0$ on $[a, b]$, then for every
$\rho > 0$ and $u \in [a, b]$,
$$H_d\big({}_a\mathfrak{J}^\rho F(u), \{0\}\big) \le
  \frac{M}{\Gamma(\rho)} \frac{(b - a)^\rho}{\rho}.$$ -/
theorem hausdorffDist_setValuedRLIntegral_singleton_zero_le {ρ a b u M : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hB : IsBorelSetValuedOn F a b)
    (hM_nn : 0 ≤ M)
    (hM : ∀ t ∈ Icc a b, ∀ x ∈ F t, |x| ≤ M) :
    hausdorffDist (setValuedRLIntegral ρ a b F u) {0} ≤
      (M / Real.Gamma ρ) * ((b - a) ^ ρ / ρ) := by
  have hbdd : IsBoundedSetValuedOn F a b :=
    (isBoundedSetValuedOn_iff_exists_abs_le hne).mpr ⟨M, hM_nn, hM⟩
  have hne_rl : (setValuedRLIntegral ρ a b F u).Nonempty :=
    nonempty_setValuedRLIntegral_of_isBoundedSetValuedOn hρ hu hne hB hbdd
  have hbound_nn : 0 ≤ (M / Real.Gamma ρ) * ((b - a) ^ ρ / ρ) :=
    mul_nonneg (div_nonneg hM_nn (Real.Gamma_pos_of_pos hρ).le)
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hu.1.trans hu.2)) _) hρ.le)
  refine hausdorffDist_singleton_zero_le_of_abs_le hne_rl hbound_nn fun y hy ↦ ?_
  rcases mem_setValuedRLIntegral_iff.mp hy with ⟨f, hf, _, rfl⟩
  have hsub : Ioo a u ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
  refine abs_riemannLiouvilleIntegral_le_of_abs_le_ae hρ hu hM_nn ?_
  have hf_ioo : ∀ᵐ t ∂(volume.restrict (Ioo a u)), f t ∈ F t :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_mem
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo] with t ht hft
  exact hM t (hsub ht) (f t) hft

/-- Theorem 3.3 (`New_Arxiv_Version.tex:408-440`): if $F : [a, b] \rightrightarrows \mathbb{R}$
has nonempty compact values, is Borel-measurable, integrably bounded, and bounded on $[a, b]$, then
$u \mapsto {}_a\mathfrak{J}^\rho F(u)$ is bounded on $[a, b]$ for every $\rho > 0$. -/
theorem isBoundedSetValuedOn_setValuedRLIntegral {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b)
    (hbdd : IsBoundedSetValuedOn F a b) :
    IsBoundedSetValuedOn (setValuedRLIntegral ρ a b F) a b := by
  by_cases hab : a ≤ b
  · obtain ⟨M, hM_nn, hM⟩ := (isBoundedSetValuedOn_iff_exists_abs_le hne).mp hbdd
    have hlow_sel : IsIntegrableSelectionOn (Icc a b) volume F (lowerEnvelope F) :=
      isIntegrableSelectionOn_lowerEnvelope hB.isAnalyticSetValuedOn hne hcomp hIB
    have hne_rl : ∀ u ∈ Icc a b, (setValuedRLIntegral ρ a b F u).Nonempty := fun u hu ↦
      ⟨riemannLiouvilleIntegral ρ a (lowerEnvelope F) u,
        riemannLiouvilleIntegral_mem_setValuedRLIntegral hlow_sel
          (riemannLiouvilleIntegrable_of_isBoundedSetValuedOn hρ hu hbdd hlow_sel)⟩
    rw [isBoundedSetValuedOn_iff_exists_abs_le hne_rl]
    refine ⟨(M / Real.Gamma ρ) * ((b - a) ^ ρ / ρ),
      mul_nonneg (div_nonneg hM_nn (Real.Gamma_pos_of_pos hρ).le)
        (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hρ.le),
      fun u hu y hy ↦ ?_⟩
    rcases mem_setValuedRLIntegral_iff.mp hy with ⟨f, hf, _, rfl⟩
    have hsub : Ioo a u ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
    refine abs_riemannLiouvilleIntegral_le_of_abs_le_ae hρ hu hM_nn ?_
    have hf_ioo : ∀ᵐ t ∂(volume.restrict (Ioo a u)), f t ∈ F t :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_mem
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo] with t ht hft
    exact hM t (hsub ht) (f t) hft
  · rw [isBoundedSetValuedOn_iff, Icc_eq_empty hab]
    simp

/-! ### Scalar Continuity and Hölder Bounds for `riemannLiouvilleIntegral` -/

/-- Continuity of the scalar Riemann–Liouville fractional integral ${}_a J^\rho f$ on $[a, b]$ when
$\rho \ge 1$ and $f \in L^1([a, b])$. -/
theorem continuousOn_riemannLiouvilleIntegral_of_integrableOn_of_one_le
    {ρ a b : ℝ} {f : ℝ → ℝ}
    (hρ : 1 ≤ ρ) (hf : IntegrableOn f (Icc a b) volume) :
    ContinuousOn (riemannLiouvilleIntegral ρ a f) (Icc a b) := by
  by_cases hab : a ≤ b
  · intro u₀ hu₀
    have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
    have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ0
    have hf_Ioo : IntegrableOn f (Ioo a b) volume := hf.mono_set Ioo_subset_Icc_self
    let F : ℝ → ℝ → ℝ := fun u t ↦
      (Ioo a u).indicator (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) * f t) t
    have hF_eq : ∀ u ∈ Icc a b, riemannLiouvilleIntegral ρ a f u = ∫ t in Ioo a b, F u t := by
      intro u hu
      rw [riemannLiouvilleIntegral_def]
      dsimp only [F]
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right hu.2)]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [smul_eq_mul]
    rw [ContinuousWithinAt, hF_eq u₀ hu₀]
    refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := F)
      (fun t ↦ ((b - a) ^ (ρ - 1) / Real.Gamma ρ) * |f t|) ?_ ?_ ?_ ?_).congr' ?_
    · refine eventually_nhdsWithin_of_forall fun u _ ↦ ?_
      refine ((((measurable_const.sub measurable_id).pow_const (ρ - 1)).div_const _
        |>.aestronglyMeasurable).mul hf_Ioo.aestronglyMeasurable).indicator measurableSet_Ioo
    · refine eventually_nhdsWithin_of_forall fun u hu ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [F]
      by_cases htu : t ∈ Ioo a u
      · rw [indicator_of_mem htu, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr htu.2).le _), abs_of_pos hG]
        have hpow : (u - t) ^ (ρ - 1) ≤ (b - a) ^ (ρ - 1) :=
          Real.rpow_le_rpow (sub_pos.mpr htu.2).le (by linarith [hu.2, ht.1]) (by linarith)
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hG.le) (abs_nonneg _)
      · rw [indicator_of_notMem htu, norm_zero]
        exact mul_nonneg
          (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hG.le) (abs_nonneg _)
    · exact hf_Ioo.abs.const_mul _
    · have hne_u₀ : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ≠ u₀ :=
        ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [hne_u₀, ae_restrict_mem measurableSet_Ioo] with t ht_ne ht_mem
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · have hcont : Tendsto (fun u ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) * f t)
            (𝓝[Icc a b] u₀) (𝓝 (((u₀ - t) ^ (ρ - 1) / Real.Gamma ρ) * f t)) := by
          refine (((ContinuousAt.rpow_const (continuousAt_id.sub continuousAt_const)
            (Or.inl (sub_pos.mpr hlt).ne')).div_const _).mul_const _).continuousWithinAt
        have hF_u₀ : F u₀ t = ((u₀ - t) ^ (ρ - 1) / Real.Gamma ρ) * f t := by
          simp [F, ht_mem.1, hlt]
        rw [hF_u₀]
        refine hcont.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hlt)] with u hu
        simp [F, ht_mem.1, hu]
      · have hF_u₀ : F u₀ t = 0 := by
          simp [F, not_lt.mpr hgt.le]
        rw [hF_u₀]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hgt)] with u hu
        simp [F, not_lt.mpr hu.le]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hF_eq u hu).symm
  · rw [Icc_eq_empty hab]
    exact continuousOn_empty _

/-- $\rho$-Hölder bound for the scalar Riemann–Liouville fractional integral of a bounded measurable
function when $0 < \rho \le 1$:
$$\big|{}_a J^\rho f(v) - {}_a J^\rho f(u)\big| \le
  \frac{2M}{\Gamma(\rho + 1)} (v - u)^\rho.$$ -/
theorem abs_riemannLiouvilleIntegral_sub_le_of_abs_le_of_le_one
    {ρ a b u v M : ℝ} {f : ℝ → ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |f t| ≤ M) :
    |riemannLiouvilleIntegral ρ a f v - riemannLiouvilleIntegral ρ a f u| ≤
      (2 * M / Real.Gamma (ρ + 1)) * (v - u) ^ ρ := by
  have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ0
  have hsub_u : Ioo a u ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
  have hsub_v : Ioo a v ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hv.2)
  have hsub_uv : Ioo u v ⊆ Icc a b :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2)
  have hrl_u : IntegrableOn (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) • f t) (Ioo a u) volume :=
    riemannLiouvilleIntegrable_iff.mp <|
      riemannLiouvilleIntegrable_of_abs_le hρ0 hu.1 (hf_meas.mono_set hsub_u)
        (fun t ht ↦ hM t (hsub_u ht))
  have hrl_v : IntegrableOn (fun t ↦ ((v - t) ^ (ρ - 1) / Real.Gamma ρ) • f t) (Ioo a v) volume :=
    riemannLiouvilleIntegrable_iff.mp <|
      riemannLiouvilleIntegrable_of_abs_le hρ0 hv.1 (hf_meas.mono_set hsub_v)
        (fun t ht ↦ hM t (hsub_v ht))
  have hrl_v_au :
      IntegrableOn (fun t ↦ ((v - t) ^ (ρ - 1) / Real.Gamma ρ) • f t) (Ioo a u) volume :=
    hrl_v.mono_set (Ioo_subset_Ioo_right huv)
  have hrl_v_uv :
      IntegrableOn (fun t ↦ ((v - t) ^ (ρ - 1) / Real.Gamma ρ) • f t) (Ioo u v) volume :=
    hrl_v.mono_set (Ioo_subset_Ioo_left hu.1)
  have hsplit_v : riemannLiouvilleIntegral ρ a f v =
      (∫ t in Ioo a u, ((v - t) ^ (ρ - 1) / Real.Gamma ρ) • f t) +
      (∫ t in Ioo u v, ((v - t) ^ (ρ - 1) / Real.Gamma ρ) • f t) := by
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hrl_v_au)
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hrl_v_uv),
      Ioc_union_Ioc_eq_Ioc hu.1 huv]
  have hdiff : riemannLiouvilleIntegral ρ a f v - riemannLiouvilleIntegral ρ a f u =
      (∫ t in Ioo a u, (((v - t) ^ (ρ - 1) - (u - t) ^ (ρ - 1)) / Real.Gamma ρ) * f t) +
      (∫ t in Ioo u v, ((v - t) ^ (ρ - 1) / Real.Gamma ρ) * f t) := by
    rw [hsplit_v, riemannLiouvilleIntegral_def, add_sub_right_comm, ← integral_sub hrl_v_au hrl_u]
    refine congrArg₂ (· + ·)
      (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp only [smul_eq_mul]; ring)
      (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [smul_eq_mul])
  have hker_u_int : IntegrableOn (fun t ↦ (u - t) ^ (ρ - 1)) (Ioo a u) volume := by
    have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (ρ - 1)) volume 0 (u - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (u - t) ^ (ρ - 1)) volume a u := by
      simpa [sub_self] using (h0.comp_sub_left u).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mp h1
  have hker_v_int : IntegrableOn (fun t ↦ (v - t) ^ (ρ - 1)) (Ioo a v) volume := by
    have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (ρ - 1)) volume 0 (v - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (v - t) ^ (ρ - 1)) volume a v := by
      simpa [sub_self] using (h0.comp_sub_left v).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1).mp h1
  have hker_v_au : IntegrableOn (fun t ↦ (v - t) ^ (ρ - 1)) (Ioo a u) volume :=
    hker_v_int.mono_set (Ioo_subset_Ioo_right huv)
  have hker_v_uv : IntegrableOn (fun t ↦ (v - t) ^ (ρ - 1)) (Ioo u v) volume :=
    hker_v_int.mono_set (Ioo_subset_Ioo_left hu.1)
  have hterm1 :
      |∫ t in Ioo a u, (((v - t) ^ (ρ - 1) - (u - t) ^ (ρ - 1)) / Real.Gamma ρ) * f t| ≤
        (M / Real.Gamma ρ) * ((v - u) ^ ρ / ρ) := by
    have hle1 : |∫ t in Ioo a u,
        (((v - t) ^ (ρ - 1) - (u - t) ^ (ρ - 1)) / Real.Gamma ρ) * f t| ≤
        ∫ t in Ioo a u,
          (M / Real.Gamma ρ) * ((u - t) ^ (ρ - 1) - (v - t) ^ (ρ - 1)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ ((hker_u_int.sub hker_v_au).const_mul _) measurableSet_Ioo
        fun t ht ↦ ?_
      · refine IntegrableOn.congr_fun (hrl_v_au.sub hrl_u).norm (fun t _ ↦ ?_) measurableSet_Ioo
        simp only [Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs]
        congr 1
        ring
      · have hut : 0 < u - t := sub_pos.mpr ht.2
        have hrpow_le : (v - t) ^ (ρ - 1) ≤ (u - t) ^ (ρ - 1) :=
          Real.rpow_le_rpow_of_nonpos hut (by linarith) (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hG,
          abs_of_nonpos (sub_nonpos.mpr hrpow_le), neg_sub]
        calc ((u - t) ^ (ρ - 1) - (v - t) ^ (ρ - 1)) / Real.Gamma ρ * |f t|
            ≤ ((u - t) ^ (ρ - 1) - (v - t) ^ (ρ - 1)) / Real.Gamma ρ * M := by
              exact mul_le_mul_of_nonneg_left (hM t (hsub_u ht))
                (div_nonneg (sub_nonneg.mpr hrpow_le) hG.le)
          _ = (M / Real.Gamma ρ) * ((u - t) ^ (ρ - 1) - (v - t) ^ (ρ - 1)) := by ring
    refine hle1.trans ?_
    rw [integral_const_mul, integral_sub hker_u_int hker_v_au,
      setIntegral_sub_left_rpow_Ioo hρ0 hu.1, sub_self, Real.zero_rpow hρ0.ne', sub_zero,
      setIntegral_sub_left_rpow_Ioo hρ0 hu.1]
    have hpow_le : (u - a) ^ ρ ≤ (v - a) ^ ρ :=
      Real.rpow_le_rpow (sub_nonneg.mpr hu.1) (by linarith) hρ0.le
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM_nn hG.le)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hρ0.le
  have hterm2 :
      |∫ t in Ioo u v, ((v - t) ^ (ρ - 1) / Real.Gamma ρ) * f t| ≤
        (M / Real.Gamma ρ) * ((v - u) ^ ρ / ρ) := by
    have hle2 : |∫ t in Ioo u v, ((v - t) ^ (ρ - 1) / Real.Gamma ρ) * f t| ≤
        ∫ t in Ioo u v, (M / Real.Gamma ρ) * (v - t) ^ (ρ - 1) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ (hker_v_uv.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
      · exact IntegrableOn.congr_fun hrl_v_uv.norm (fun t _ ↦ by simp [smul_eq_mul])
          measurableSet_Ioo
      · have hvt : 0 < v - t := sub_pos.mpr ht.2
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hG,
          abs_of_pos (Real.rpow_pos_of_pos hvt _)]
        calc (v - t) ^ (ρ - 1) / Real.Gamma ρ * |f t|
            ≤ (v - t) ^ (ρ - 1) / Real.Gamma ρ * M := by
              exact mul_le_mul_of_nonneg_left (hM t (hsub_uv ht))
                (div_nonneg (Real.rpow_nonneg hvt.le _) hG.le)
          _ = (M / Real.Gamma ρ) * (v - t) ^ (ρ - 1) := by ring
    refine hle2.trans ?_
    rw [integral_const_mul, setIntegral_sub_left_rpow_Ioo hρ0 huv, sub_self,
      Real.zero_rpow hρ0.ne', sub_zero]
  rw [hdiff]
  calc |(∫ t in Ioo a u, (((v - t) ^ (ρ - 1) - (u - t) ^ (ρ - 1)) / Real.Gamma ρ) * f t) +
        (∫ t in Ioo u v, ((v - t) ^ (ρ - 1) / Real.Gamma ρ) * f t)|
      ≤ |∫ t in Ioo a u, (((v - t) ^ (ρ - 1) - (u - t) ^ (ρ - 1)) / Real.Gamma ρ) * f t| +
        |∫ t in Ioo u v, ((v - t) ^ (ρ - 1) / Real.Gamma ρ) * f t| := abs_add_le _ _
    _ ≤ (M / Real.Gamma ρ) * ((v - u) ^ ρ / ρ) + (M / Real.Gamma ρ) * ((v - u) ^ ρ / ρ) :=
        add_le_add hterm1 hterm2
    _ = (2 * M / Real.Gamma (ρ + 1)) * (v - u) ^ ρ := by
        rw [Real.Gamma_add_one hρ0.ne']
        ring

/-- Continuity of the scalar Riemann–Liouville fractional integral ${}_a J^\rho f$ on $[a, b]$ for
every $\rho > 0$ and every uniformly bounded measurable function $f$ on $[a, b]$. -/
theorem continuousOn_riemannLiouvilleIntegral_of_abs_le
    {ρ a b M : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |f t| ≤ M) :
    ContinuousOn (riemannLiouvilleIntegral ρ a f) (Icc a b) := by
  rcases le_or_gt ρ 1 with hρ1 | hρ1
  · intro u₀ hu₀
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hbound : ∀ u ∈ Icc a b,
        dist (riemannLiouvilleIntegral ρ a f u) (riemannLiouvilleIntegral ρ a f u₀) ≤
          (2 * M / Real.Gamma (ρ + 1)) * |u - u₀| ^ ρ := by
      intro u hu
      rw [Real.dist_eq]
      rcases le_total u₀ u with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact abs_riemannLiouvilleIntegral_sub_le_of_abs_le_of_le_one
          hρ hρ1 hu₀ hu hle hf_meas hM_nn hM
      · rw [abs_sub_comm, abs_sub_comm u u₀, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact abs_riemannLiouvilleIntegral_sub_le_of_abs_le_of_le_one
          hρ hρ1 hu hu₀ hle hf_meas hM_nn hM
    have hrhs : Tendsto (fun u ↦ (2 * M / Real.Gamma (ρ + 1)) * |u - u₀| ^ ρ)
        (𝓝[Icc a b] u₀) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ (2 * M / Real.Gamma (ρ + 1)) * |u - u₀| ^ ρ)
          (𝓝 u₀) (𝓝 ((2 * M / Real.Gamma (ρ + 1)) * |u₀ - u₀| ^ ρ)) := by
        refine Tendsto.const_mul _ ?_
        exact ((continuous_id.sub continuous_const).abs.rpow_const
          (fun _ ↦ Or.inr hρ.le)).tendsto u₀
      rw [sub_self, abs_zero, Real.zero_rpow hρ.ne', mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (eventually_nhdsWithin_of_forall hbound) hrhs
  · have hf_int : IntegrableOn f (Icc a b) volume := by
      refine (integrableOn_const (C := M) isCompact_Icc.measure_lt_top.ne).mono' hf_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      exact hM t ht
    exact continuousOn_riemannLiouvilleIntegral_of_integrableOn_of_one_le hρ1.le hf_int

/-! ### Theorem 3.4: Compactness and Hausdorff Continuity of ${}_a\mathfrak{J}^\rho F$ -/

private lemma theorem_conti_of_eq_Icc {ρ a b : ℝ} {F : ℝ → Set ℝ} {g h : ℝ → ℝ}
    (heq : ∀ u ∈ Icc a b, setValuedRLIntegral ρ a b F u = Icc (g u) (h u))
    (hle : ∀ u ∈ Icc a b, g u ≤ h u)
    (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) :
    (∀ u ∈ Icc a b, (setValuedRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRLIntegral ρ a b F u)) ∧
    IsHausdorffContinuousOn (setValuedRLIntegral ρ a b F) a b := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, isHausdorffContinuousOn_iff.mpr fun u₀ hu₀ ↦ ?_⟩
  · rw [heq u hu]
    exact nonempty_Icc.mpr (hle u hu)
  · rw [heq u hu]
    exact isCompact_Icc
  · rw [isHausdorffContinuousAtOn_iff]
    have hg_t : Tendsto (fun u ↦ |g u - g u₀|) (𝓝[Icc a b] u₀) (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.mp (hg u₀ hu₀))
      simpa [Real.dist_eq] using this
    have hh_t : Tendsto (fun u ↦ |h u - h u₀|) (𝓝[Icc a b] u₀) (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.mp (hh u₀ hu₀))
      simpa [Real.dist_eq] using this
    have hmax : Tendsto (fun u ↦ max |g u - g u₀| |h u - h u₀|) (𝓝[Icc a b] u₀) (𝓝 0) := by
      simpa [max_self] using hg_t.max hh_t
    refine hmax.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [heq u hu, heq u₀ hu₀, PaperLib.Metric.hausdorffDist_Icc_Icc (hle u hu) (hle u₀ hu₀)]

/-- Complementary $\rho \ge 1$ version of Theorem 3.4 (`\label{conti}`,
`New_Arxiv_Version.tex:442-593`) under mere integrable boundedness: if $F : [a, b] \rightrightarrows
\mathbb{R}$ has nonempty compact values, is Borel-measurable, and is integrably bounded on
$[a, b]$, then ${}_a\mathfrak{J}^\rho F(u)$ is nonempty and compact for every $u \in [a, b]$ and
$u \mapsto {}_a\mathfrak{J}^\rho F(u)$ is Hausdorff-continuous on $[a, b]$. -/
theorem theorem_conti_of_one_le {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRLIntegral ρ a b F u)) ∧
    IsHausdorffContinuousOn (setValuedRLIntegral ρ a b F) a b := by
  obtain ⟨h, hh_int, hh_bd⟩ := isIntegrablyBoundedOn_iff.mp hIB
  have han : IsAnalyticSetValuedOn F a b := hB.isAnalyticSetValuedOn
  exact theorem_conti_of_eq_Icc
    (fun u hu ↦ setValuedRLIntegral_eq_Icc_of_one_le hρ hu hne hcomp hB hIB)
    (fun u hu ↦ riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope
      (zero_lt_one.trans_le hρ) hu hne hcomp hB
      (riemannLiouvilleIntegrable_of_integrableOn_of_one_le hρ hu hh_int) hh_bd)
    (continuousOn_riemannLiouvilleIntegral_of_integrableOn_of_one_le hρ
      (isIntegrableSelectionOn_lowerEnvelope han hne hcomp hIB).1)
    (continuousOn_riemannLiouvilleIntegral_of_integrableOn_of_one_le hρ
      (isIntegrableSelectionOn_upperEnvelope han hne hcomp hIB).1)

/-- Theorem 3.4 (`\label{conti}`, `New_Arxiv_Version.tex:442-593`): if
$F : [a, b] \rightrightarrows \mathbb{R}$ has nonempty compact values, is Borel-measurable, and is
bounded on $[a, b]$, then for every $\rho > 0$, ${}_a\mathfrak{J}^\rho F(u)$ is nonempty and compact
for every $u \in [a, b]$ and $u \mapsto {}_a\mathfrak{J}^\rho F(u)$ is Hausdorff-continuous on
$[a, b]$. -/
theorem theorem_conti_of_isBoundedSetValuedOn {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hbdd : IsBoundedSetValuedOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRLIntegral ρ a b F u)) ∧
    IsHausdorffContinuousOn (setValuedRLIntegral ρ a b F) a b := by
  obtain ⟨M, hM_nn, hM⟩ := (isBoundedSetValuedOn_iff_exists_abs_le hne).mp hbdd
  have han : IsAnalyticSetValuedOn F a b := hB.isAnalyticSetValuedOn
  exact theorem_conti_of_eq_Icc
    (fun u hu ↦ setValuedRLIntegral_eq_Icc_of_isBoundedSetValuedOn hρ hu hne hcomp hB hbdd)
    (fun u hu ↦ riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope hρ hu hne hcomp hB
      (riemannLiouvilleIntegrable_of_abs_le (M := M) hρ hu.1 aestronglyMeasurable_const
        fun _ _ ↦ by rw [abs_of_nonneg hM_nn]) hM)
    (continuousOn_riemannLiouvilleIntegral_of_abs_le hρ
      (aestronglyMeasurable_lowerEnvelope han hne hcomp) hM_nn
      (fun t ht ↦ hM t ht _ (lowerEnvelope_mem (hne t ht) (hcomp t ht))))
    (continuousOn_riemannLiouvilleIntegral_of_abs_le hρ
      (aestronglyMeasurable_upperEnvelope han hne hcomp) hM_nn
      (fun t ht ↦ hM t ht _ (upperEnvelope_mem (hne t ht) (hcomp t ht))))

end Papers.arxiv_2512_23584

end
