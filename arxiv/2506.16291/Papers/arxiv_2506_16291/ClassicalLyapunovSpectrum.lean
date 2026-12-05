module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2506_16291.ClassicalSpectrumDefs
public import Papers.arxiv_2506_16291.Defs
public import Papers.arxiv_2506_16291.Examples

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Papers.arxiv_2506_16291.CodingDistribution
import Papers.arxiv_2506_16291.ExamplesTempered
import Papers.arxiv_2506_16291.GeometricPressure
import Papers.arxiv_2506_16291.LyapunovDomain
import Papers.arxiv_2506_16291.LyapunovDomainRay
import Papers.arxiv_2506_16291.LyapunovLowerBound
import Papers.arxiv_2506_16291.LyapunovUpperBound

/-!
# Classical Lyapunov Spectrum via Legendre–Fenchel Transform

Assembly of Theorem 1.5 (`MR_FMWZ.tex:184-217`, citing Iommi 2010, Theorem 4.1), the
horizontal asymptote `L(α) → 1 / γ` as `α → ∞` (Equation (5) and `MR_FMWZ.tex:210-217`), and the
concrete classical Lyapunov spectrum behavior on the Gauss map
(`gaussMap`) and Rényi map (`renyiMap`).

## Main declarations

* `MarkovRenyiMap.lyapunovSpectrum_eq_legendre_of_pos`,
  `MarkovRenyiMap.lyapunovSpectrum_ereal_eq_legendre_of_pos`: the Legendre–Fenchel formula for
  `L(α)` at `α > 0` in `M.lyapunovSpectrumDomain` under `HasTemperedDistortion`.
* `MarkovRenyiMap.theorem_1_5_iommi_lyapunov_spectrum`: bundled Theorem 1.5,
  combining domain properties (`⊆ [0, ∞)`, nonemptiness, convexity, unbounded ray `[α₀, ∞)`,
  unboundedness) and the Legendre–Fenchel formula on `M.lyapunovSpectrumDomain ∩ (0, ∞)`.
* `MarkovRenyiMap.tendsto_lyapunovSpectrum_atTop`,
  `MarkovRenyiMap.tendsto_lyapunovSpectrum_atTop_eq_top`: horizontal asymptote `L(α) → 1 / γ =
  L(∞)` as `α → ∞`.
* `MarkovRenyiMap.pos_of_mem_lyapunovSpectrumDomain_of_isUniformlyExpanding`: every point in the
  domain of a uniformly expanding Markov–Rényi map is strictly positive.
* `renyiMap_lyapunovSpectrumDomain_eq`, `gaussMap_lyapunovSpectrum_legendre`,
  `renyiMap_classical_lyapunov_spectrum`, `gaussMap_refutes_PB`: concrete classical spectrum
  properties and Equation (5) boundary counterexample on `gaussMap` and `renyiMap`.

## Formalization notes

In `MR_FMWZ.tex:184-190`, Theorem 1.5 writes `\frac{1}{\alpha} \inf_{t \in \mathbb{R}}
\{P(t) + t\alpha\}` on the domain of `L`, where `\frac{1}{\alpha}` carries the standard nonzero-
denominator condition `0 < α`. Because `renyiMap` has `0 ∈ renyiMap.lyapunovSpectrumDomain` and
`renyiMap.lyapunovSpectrum 0 ≥ 1 / 4`, the Legendre–Fenchel identity holds on
`M.lyapunovSpectrumDomain ∩ (0, ∞)`, and holds on all of `M.lyapunovSpectrumDomain` whenever
`M.IsUniformlyExpanding` (`lyapunovSpectrum_eq_legendre_of_isUniformlyExpanding`, in particular for
`gaussMap`). In `MR_FMWZ.tex:211-213`, Equation (5) omits `- t log C`, which is refuted at `t = 1`
on `gaussMap` by `gaussMap_refutes_PB` and repaired in `geometricPressure_ge_log_tsum_rpow`. See
`Papers/arxiv_2506_16291/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology
open scoped ENNReal

namespace MarkovRenyiMap

private lemma legendreInf_bounds (M : MarkovRenyiMap) (htemp : M.HasTemperedDistortion)
    {α : ℝ} (hα : α ∈ M.lyapunovSpectrumDomain) :
    ((⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal : EReal) =
      (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))) ∧
    0 ≤ (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal := by
  let P_inf : EReal := ⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))
  have hP_nonneg : (0 : EReal) ≤ P_inf :=
    le_iInf fun t ↦ M.geometricPressure_add_mul_nonneg_of_mem_domain hα t
  have hP_le_alpha : P_inf ≤ (α : EReal) := by
    calc P_inf
      _ ≤ M.geometricPressure 1 + ((1 * α : ℝ) : EReal) := iInf_le _ 1
      _ = M.geometricPressure 1 + (α : EReal) := by rw [one_mul]
      _ ≤ 0 + (α : EReal) := add_le_add (M.geometricPressure_le_one_nonpos htemp) le_rfl
      _ = (α : EReal) := zero_add _
  have hP_ne_bot : P_inf ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hP_nonneg).ne'
  have hP_ne_top : P_inf ≠ ⊤ := (lt_of_le_of_lt hP_le_alpha (EReal.coe_lt_top α)).ne
  have hP_coe : ((P_inf.toReal : ℝ) : EReal) = P_inf := EReal.coe_toReal hP_ne_top hP_ne_bot
  exact ⟨hP_coe, EReal.coe_le_coe_iff.mp (hP_coe ▸ hP_nonneg)⟩

/-- Legendre–Fenchel characterization (Theorem 1.5, `MR_FMWZ.tex:184-190`, Iommi 2010, Theorem 4.1)
for the classical Lyapunov spectrum `L(α) = dim_H J(α)` at `α > 0` in `M.lyapunovSpectrumDomain`
under tempered distortion. -/
theorem lyapunovSpectrum_eq_legendre_of_pos (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) {α : ℝ} (hα : α ∈ M.lyapunovSpectrumDomain)
    (hα_pos : 0 < α) :
    M.lyapunovSpectrum (ENNReal.ofReal α) =
      ENNReal.ofReal
        (α⁻¹ * (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal) :=
  le_antisymm (M.lyapunovSpectrum_le_legendre_of_pos htemp hα hα_pos)
    (M.lyapunovSpectrum_ge_legendre_of_pos htemp hα hα_pos)

/-- Extended-real (`EReal`) form of the Legendre–Fenchel formula (`MR_FMWZ.tex:187`) at `α > 0`
in `M.lyapunovSpectrumDomain` under tempered distortion. -/
theorem lyapunovSpectrum_ereal_eq_legendre_of_pos (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) {α : ℝ} (hα : α ∈ M.lyapunovSpectrumDomain)
    (hα_pos : 0 < α) :
    ((M.lyapunovSpectrum (ENNReal.ofReal α) : ℝ≥0∞) : EReal) =
      (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))) / ((α : ℝ) : EReal) := by
  obtain ⟨hP_coe, hP_nn⟩ := M.legendreInf_bounds htemp hα
  have hval_nn :
      0 ≤ α⁻¹ * (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal :=
    mul_nonneg (inv_pos.mpr hα_pos).le hP_nn
  rw [M.lyapunovSpectrum_eq_legendre_of_pos htemp hα hα_pos, EReal.coe_ennreal_ofReal,
    max_eq_left hval_nn, inv_mul_eq_div, EReal.coe_div, hP_coe]

/-- **Theorem 1.5** (`MR_FMWZ.tex:184-190`, citing Iommi 2010, Theorem 4.1):
under tempered distortion, `M.lyapunovSpectrumDomain` is a nonempty, convex, unbounded subinterval
of `[0, ∞)` containing a ray `[α₀, ∞)`, and `L(α)` is given on `M.lyapunovSpectrumDomain ∩ (0, ∞)`
by the Legendre–Fenchel transform of `M.geometricPressure`. -/
theorem theorem_1_5_iommi_lyapunov_spectrum (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) :
    M.lyapunovSpectrumDomain ⊆ Ici (0 : ℝ) ∧
    M.lyapunovSpectrumDomain.Nonempty ∧
    Convex ℝ M.lyapunovSpectrumDomain ∧
    (∃ α₀ : ℝ, 0 ≤ α₀ ∧ Ici α₀ ⊆ M.lyapunovSpectrumDomain) ∧
    ¬ BddAbove M.lyapunovSpectrumDomain ∧
    ∀ α ∈ M.lyapunovSpectrumDomain, 0 < α →
      M.lyapunovSpectrum (ENNReal.ofReal α) =
        ENNReal.ofReal
          (α⁻¹ * (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal) :=
  ⟨fun _ hα ↦ (M.mem_lyapunovSpectrumDomain_iff.mp hα).1,
    M.lyapunovSpectrumDomain_nonempty,
    M.convex_lyapunovSpectrumDomain htemp,
    M.exists_Ici_subset_lyapunovSpectrumDomain htemp,
    M.unbounded_lyapunovSpectrumDomain htemp,
    fun _ hα hα_pos ↦ M.lyapunovSpectrum_eq_legendre_of_pos htemp hα hα_pos⟩

/-- Horizontal asymptote (`MR_FMWZ.tex:215-217`): under `HasTemperedDistortion`, the classical
Lyapunov spectrum satisfies `L(α) → 1 / γ` as `α → ∞`. -/
theorem tendsto_lyapunovSpectrum_atTop (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) :
    Tendsto (fun α : ℝ ↦ M.lyapunovSpectrum (ENNReal.ofReal α)) atTop
      (𝓝 (ENNReal.ofReal (1 / M.γ))) := by
  have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
  let f : ℝ → ℝ := fun α ↦
    α⁻¹ * (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal
  obtain ⟨α₀, _, hdom⟩ := M.exists_Ici_subset_lyapunovSpectrumDomain htemp
  have hev_eq : (fun α : ℝ ↦ M.lyapunovSpectrum (ENNReal.ofReal α)) =ᶠ[atTop]
      fun α : ℝ ↦ ENNReal.ofReal (f α) := by
    filter_upwards [eventually_ge_atTop (max α₀ 1)] with α hα
    exact M.lyapunovSpectrum_eq_legendre_of_pos htemp (hdom ((le_max_left α₀ 1).trans hα))
      (lt_of_lt_of_le zero_lt_one ((le_max_right α₀ 1).trans hα))
  refine Tendsto.congr' hev_eq.symm ((ENNReal.continuous_ofReal.tendsto (1 / M.γ)).comp ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set t₀ : ℝ := 1 / M.γ + ε / 2
  have ht₀ : 1 / M.γ < t₀ := by dsimp [t₀]; linarith
  set p : ℝ := (M.geometricPressure t₀).toReal
  have hp_coe : (p : EReal) = M.geometricPressure t₀ :=
    EReal.coe_toReal (M.geometricPressure_ne_top_of_gt ht₀) (M.geometricPressure_ne_bot t₀)
  have hdiv_p : Tendsto (fun α : ℝ ↦ p / α) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := p)).div_atTop tendsto_id
  have hdiv_C : Tendsto (fun α : ℝ ↦ (1 / M.γ * Real.log M.C) / α) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 1 / M.γ * Real.log M.C)).div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (max α₀ (max 1 (Real.log M.C))),
    hdiv_p.eventually (Iio_mem_nhds (half_pos hε)),
    hdiv_C.eventually (Iio_mem_nhds hε)] with α hα hα_p hα_C
  have hα_dom : α ∈ M.lyapunovSpectrumDomain := hdom ((le_max_left _ _).trans hα)
  have hα_ge1 : (1 : ℝ) ≤ α := (le_max_left 1 _).trans ((le_max_right _ _).trans hα)
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  have hα_logC : 0 ≤ α - Real.log M.C :=
    sub_nonneg.mpr ((le_max_right 1 _).trans ((le_max_right _ _).trans hα))
  obtain ⟨hP_coe, _⟩ := M.legendreInf_bounds htemp hα_dom
  have hf_eq : f α =
      α⁻¹ * (⨅ s : ℝ, (M.geometricPressure s + ((s * α : ℝ) : EReal))).toReal := rfl
  have hf_up : f α < 1 / M.γ + ε := by
    have hle_t₀ : ((⨅ s : ℝ, (M.geometricPressure s + ((s * α : ℝ) : EReal))).toReal : EReal) ≤
        ((p + t₀ * α : ℝ) : EReal) := by
      rw [hP_coe, EReal.coe_add, hp_coe]
      exact iInf_le _ t₀
    have hle_real : (⨅ s : ℝ, (M.geometricPressure s + ((s * α : ℝ) : EReal))).toReal ≤
        p + t₀ * α := EReal.coe_le_coe_iff.mp hle_t₀
    have hmul := mul_le_mul_of_nonneg_left hle_real (inv_pos.mpr hα_pos).le
    have hrewrite : α⁻¹ * (p + t₀ * α) = p / α + (1 / M.γ + ε / 2) := by
      dsimp [t₀]; field_simp [hα_pos.ne']
    rw [hf_eq]; linarith
  have hf_lo : 1 / M.γ - ε < f α := by
    have hinf_ge : ∀ s : ℝ, ((1 / M.γ * (α - Real.log M.C) : ℝ) : EReal) ≤
        M.geometricPressure s + ((s * α : ℝ) : EReal) := fun s ↦ by
      rcases le_or_gt s (1 / M.γ) with hs | hs
      · rw [M.geometricPressure_eq_top_of_le hs, EReal.top_add_coe]
        exact le_top
      · have hsγ : 1 < s * M.γ := (div_lt_iff₀ hγ_pos).mp hs
        have hsumm : Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ (-s * M.γ)) :=
          ((Real.summable_nat_rpow_inv.mpr hsγ).comp_injective PNat.coe_injective).congr
            fun _ ↦ by dsimp only [Function.comp_def]; rw [← Real.rpow_neg (Nat.cast_nonneg _),
              neg_mul]
        have htsum_ge1 : (1 : ℝ) ≤ ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-s * M.γ) := by
          simpa using hsumm.le_tsum (1 : ℕ+)
            (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hlog_nn : 0 ≤ Real.log (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-s * M.γ)) :=
          Real.log_nonneg htsum_ge1
        have hP_ge_real : -(s * Real.log M.C) ≤ (M.geometricPressure s).toReal := by
          linarith [M.geometricPressure_ge_log_tsum_rpow hs]
        have hP_coe_s : (((M.geometricPressure s).toReal : ℝ) : EReal) = M.geometricPressure s :=
          EReal.coe_toReal (M.geometricPressure_ne_top_of_gt hs) (M.geometricPressure_ne_bot s)
        have hP_ge : ((-(s * Real.log M.C) : ℝ) : EReal) ≤ M.geometricPressure s := by
          rw [← hP_coe_s, EReal.coe_le_coe_iff]
          exact hP_ge_real
        calc ((1 / M.γ * (α - Real.log M.C) : ℝ) : EReal)
          _ ≤ ((s * (α - Real.log M.C) : ℝ) : EReal) :=
              EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hs.le hα_logC)
          _ = ((-(s * Real.log M.C) : ℝ) : EReal) + ((s * α : ℝ) : EReal) := by
              rw [← EReal.coe_add]; congr 1; ring
          _ ≤ M.geometricPressure s + ((s * α : ℝ) : EReal) :=
              add_le_add hP_ge le_rfl
    have hle_ereal : ((1 / M.γ * (α - Real.log M.C) : ℝ) : EReal) ≤
        ((⨅ s : ℝ, (M.geometricPressure s + ((s * α : ℝ) : EReal))).toReal : EReal) := by
      rw [hP_coe]
      exact le_iInf hinf_ge
    have hle_real : 1 / M.γ * (α - Real.log M.C) ≤
        (⨅ s : ℝ, (M.geometricPressure s + ((s * α : ℝ) : EReal))).toReal :=
      EReal.coe_le_coe_iff.mp hle_ereal
    have hmul := mul_le_mul_of_nonneg_left hle_real (inv_pos.mpr hα_pos).le
    have hrewrite : α⁻¹ * (1 / M.γ * (α - Real.log M.C)) =
        1 / M.γ - (1 / M.γ * Real.log M.C) / α := by
      field_simp [hα_pos.ne']
    rw [hf_eq]; linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of the classical Lyapunov spectrum at `∞` under `HasTemperedDistortion`
(`MR_FMWZ.tex:215-230`): `L(α) → L(∞)` as `α → ∞`. -/
theorem tendsto_lyapunovSpectrum_atTop_eq_top (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) :
    Tendsto (fun α : ℝ ↦ M.lyapunovSpectrum (ENNReal.ofReal α)) atTop
      (𝓝 (M.lyapunovSpectrum ⊤)) := by
  rw [M.lyapunovSpectrum_top]
  exact M.tendsto_lyapunovSpectrum_atTop htemp

/-- For a uniformly expanding Markov–Rényi map, every point in `M.lyapunovSpectrumDomain` is
strictly positive. -/
theorem pos_of_mem_lyapunovSpectrumDomain_of_isUniformlyExpanding (M : MarkovRenyiMap)
    (hUE : M.IsUniformlyExpanding) {α : ℝ} (hα : α ∈ M.lyapunovSpectrumDomain) : 0 < α := by
  obtain ⟨m, c, hm_pos, hc_gt, hstep⟩ := hUE
  obtain ⟨hα_nn, x, hx_rep, hx_tend⟩ := (M.mem_lyapunovSpectrumDomain_iff).mp hα
  rw [EReal.coe_ennreal_ofReal, max_eq_left hα_nn] at hx_tend
  have hx_real : Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x| / (n : ℝ))
      atTop (𝓝 α) := EReal.tendsto_coe.mp hx_tend
  have hblk : ∀ q : ℕ, (q : ℝ) * Real.log c ≤ Real.log |deriv (M.toFun^[q * m]) x| := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, M.log_abs_deriv_iterate_add hx_rep (q * m) m, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      have hm_le : Real.log c ≤ Real.log |deriv (M.toFun^[m]) ((M.toFun^[q * m]) x)| :=
        Real.log_le_log (zero_lt_one.trans hc_gt)
          (hstep _ fun k _ ↦ (mem_repeller_iff M).mp (M.repeller_iterate hx_rep (q * m)) k)
      exact add_le_add ih hm_le
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hqm_tend : Tendsto (fun q : ℕ ↦ q * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun q hq ↦ hq.trans (Nat.le_mul_of_pos_right q hm_pos)⟩
  have hsub := hx_real.comp hqm_tend
  have hle_alpha : Real.log c / (m : ℝ) ≤ α := by
    refine ge_of_tendsto hsub ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    rw [Function.comp_apply, Nat.cast_mul, div_le_div_iff₀ hm_posR (mul_pos hq_pos hm_posR)]
    calc Real.log c * ((q : ℝ) * (m : ℝ))
      _ = ((q : ℝ) * Real.log c) * (m : ℝ) := by ring
      _ ≤ Real.log |deriv (M.toFun^[q * m]) x| * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (hblk q) hm_posR.le
  exact (div_pos (Real.log_pos hc_gt) hm_posR).trans_le hle_alpha

/-- For a uniformly expanding Markov–Rényi map with tempered distortion, the Legendre–Fenchel
formula holds throughout `M.lyapunovSpectrumDomain` without an extra positivity assumption on `α`.
-/
theorem lyapunovSpectrum_eq_legendre_of_isUniformlyExpanding (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) (hUE : M.IsUniformlyExpanding)
    {α : ℝ} (hα : α ∈ M.lyapunovSpectrumDomain) :
    M.lyapunovSpectrum (ENNReal.ofReal α) =
      ENNReal.ofReal
        (α⁻¹ * (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal) :=
  M.lyapunovSpectrum_eq_legendre_of_pos htemp hα
    (M.pos_of_mem_lyapunovSpectrumDomain_of_isUniformlyExpanding hUE hα)

end MarkovRenyiMap

/-! ### Concrete Classical Lyapunov Spectra for the Gauss and Rényi Maps -/

/-- For the Rényi map, the classical Lyapunov spectrum domain is `[0, ∞)`
(`MR_FMWZ.tex:193-194`). -/
theorem renyiMap_lyapunovSpectrumDomain_eq :
    renyiMap.lyapunovSpectrumDomain = Ici (0 : ℝ) := by
  refine Subset.antisymm (fun _ hα ↦ (renyiMap.mem_lyapunovSpectrumDomain_iff.mp hα).1)
    fun β hβ ↦ ?_
  have hβ0 : 0 ≤ β := hβ
  obtain ⟨α₀, _, hsub⟩ := renyiMap.exists_Ici_subset_lyapunovSpectrumDomain
    renyiMap_hasTemperedDistortion
  rcases le_or_gt α₀ β with hle | hlt
  · exact hsub hle
  · have hα₀_pos : 0 < α₀ := hβ0.trans_lt hlt
    have hconv := renyiMap.convex_lyapunovSpectrumDomain renyiMap_hasTemperedDistortion
    have hθ_mem : β / α₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hβ0 hα₀_pos.le, (div_le_one hα₀_pos).mpr hlt.le⟩
    have hcomb := hconv.add_smul_sub_mem zero_mem_renyiMap_lyapunovSpectrumDomain
      (hsub le_rfl) hθ_mem
    simpa only [smul_eq_mul, zero_add, sub_zero, div_mul_cancel₀ _ hα₀_pos.ne'] using hcomb

/-- Concrete instantiation of Theorem 1.5 and the horizontal asymptote
`L_G(α) → 1 / 2 = L_G(∞)` on the uniformly expanding Gauss map (`gaussMap`, `MR_FMWZ.tex:193-217`).
Because `gaussMap` is uniformly expanding, every `α ∈ gaussMap.lyapunovSpectrumDomain` is strictly
positive, so the Legendre–Fenchel characterization holds throughout its domain. -/
theorem gaussMap_lyapunovSpectrum_legendre :
    gaussMap.IsUniformlyExpanding ∧
    gaussMap.HasTemperedDistortion ∧
    gaussMap.lyapunovSpectrumDomain ⊆ Ioi (0 : ℝ) ∧
    (∃ α₀ : ℝ, 0 ≤ α₀ ∧ Ici α₀ ⊆ gaussMap.lyapunovSpectrumDomain) ∧
    (∀ α ∈ gaussMap.lyapunovSpectrumDomain,
      gaussMap.lyapunovSpectrum (ENNReal.ofReal α) =
        ENNReal.ofReal
          (α⁻¹ * (⨅ t : ℝ, (gaussMap.geometricPressure t + ((t * α : ℝ) : EReal))).toReal)) ∧
    Tendsto (fun α : ℝ ↦ gaussMap.lyapunovSpectrum (ENNReal.ofReal α)) atTop
      (𝓝 (ENNReal.ofReal (1 / 2))) := by
  have hdom_pos : gaussMap.lyapunovSpectrumDomain ⊆ Ioi (0 : ℝ) := fun _ hα ↦
    gaussMap.pos_of_mem_lyapunovSpectrumDomain_of_isUniformlyExpanding
      gaussMap_isUniformlyExpanding hα
  have htend := gaussMap.tendsto_lyapunovSpectrum_atTop gaussMap_hasTemperedDistortion
  rw [gaussMap_gamma] at htend
  exact ⟨gaussMap_isUniformlyExpanding, gaussMap_hasTemperedDistortion, hdom_pos,
    gaussMap.exists_Ici_subset_lyapunovSpectrumDomain gaussMap_hasTemperedDistortion,
    fun α hα ↦ gaussMap.lyapunovSpectrum_eq_legendre_of_pos gaussMap_hasTemperedDistortion hα
      (hdom_pos hα),
    htend⟩

/-- Concrete classical Lyapunov spectrum properties for the parabolic Rényi map (`renyiMap`,
`MR_FMWZ.tex:193-217`): `renyiMap` has a parabolic fixed point at `0`, satisfies tempered
distortion, has domain `[0, ∞)`, satisfies the Legendre–Fenchel formula on `(0, ∞)`, has
`L_R(0) ≥ 1 / 4 > 0`, and satisfies `L_R(α) → 1 / 2 = L_R(∞)` as `α → ∞`. -/
theorem renyiMap_classical_lyapunov_spectrum :
    renyiMap.IsParabolicFixedPt 0 ∧
    renyiMap.HasTemperedDistortion ∧
    renyiMap.lyapunovSpectrumDomain = Ici (0 : ℝ) ∧
    (∀ α : ℝ, 0 < α →
      renyiMap.lyapunovSpectrum (ENNReal.ofReal α) =
        ENNReal.ofReal
          (α⁻¹ * (⨅ t : ℝ, (renyiMap.geometricPressure t + ((t * α : ℝ) : EReal))).toReal)) ∧
    ENNReal.ofReal (1 / 4) ≤ renyiMap.lyapunovSpectrum 0 ∧
    Tendsto (fun α : ℝ ↦ renyiMap.lyapunovSpectrum (ENNReal.ofReal α)) atTop
      (𝓝 (ENNReal.ofReal (1 / 2))) := by
  have htend := renyiMap.tendsto_lyapunovSpectrum_atTop renyiMap_hasTemperedDistortion
  rw [renyiMap_gamma] at htend
  refine ⟨renyiMap_parabolic_zero, renyiMap_hasTemperedDistortion,
    renyiMap_lyapunovSpectrumDomain_eq, fun α hα ↦ ?_, renyiMap_lyapunovSpectrum_zero_pos,
    htend⟩
  have hmem : α ∈ renyiMap.lyapunovSpectrumDomain := by
    rw [renyiMap_lyapunovSpectrumDomain_eq]
    exact hα.le
  exact renyiMap.lyapunovSpectrum_eq_legendre_of_pos renyiMap_hasTemperedDistortion hmem hα

/-- Equation (5) (`MR_FMWZ.tex:211-213`) literally states
`P(t) ≥ log (∑_{n ≥ 1} n^{-t γ})` for `t > 1 / γ`. Because `C > 1` in Definition 1.1, `gaussMap`
(which is full-interval, uniformly expanding, and has tempered distortion, with `γ = 2`)
refutes the literal inequality without the `- t log C` term at `t = 1`. -/
theorem gaussMap_refutes_PB :
    ¬ (∀ (M : MarkovRenyiMap), M.IsFullInterval → M.IsUniformlyExpanding →
      M.HasTemperedDistortion → ∀ t : ℝ, 1 / M.γ < t →
      ((Real.log (∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-t * M.γ)) : ℝ) : EReal) ≤
        M.geometricPressure t) := by
  intro h
  have h1 := h gaussMap gaussMap_isFullInterval gaussMap_isUniformlyExpanding
    gaussMap_hasTemperedDistortion 1 (by rw [gaussMap_gamma]; norm_num)
  have hle0 :
      ((Real.log (∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-1 * gaussMap.γ)) : ℝ) : EReal) ≤ 0 :=
    h1.trans (gaussMap.geometricPressure_le_one_nonpos gaussMap_hasTemperedDistortion)
  have hlog_le : Real.log (∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-1 * gaussMap.γ)) ≤ 0 :=
    EReal.coe_le_coe_iff.mp hle0
  let f : ℕ+ → ℝ := fun n ↦ ((n : ℕ) : ℝ) ^ (-1 * gaussMap.γ)
  have hsumm : Summable f :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      PNat.coe_injective).congr fun n ↦ by
        dsimp only [Function.comp_def, f]
        rw [gaussMap_gamma, ← Real.rpow_neg (Nat.cast_nonneg _)]
        ring_nf
  have hsum2 : (∑ n ∈ ({1, 2} : Finset ℕ+), f n) ≤ ∑' n : ℕ+, f n :=
    hsumm.sum_le_tsum ({1, 2} : Finset ℕ+) fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hne12 : (1 : ℕ+) ≠ 2 := by decide
  have hf1 : f 1 = 1 := by simp [f]
  have hf2 : f 2 = 1 / 4 := by dsimp [f]; norm_num
  have h54 : (5 / 4 : ℝ) ≤ ∑' n : ℕ+, f n := by
    rw [Finset.sum_pair hne12, hf1, hf2] at hsum2
    linarith
  have hlog_pos : 0 < Real.log (∑' n : ℕ+, f n) := Real.log_pos (by linarith)
  exact hlog_pos.not_ge hlog_le

end Papers.arxiv_2506_16291
