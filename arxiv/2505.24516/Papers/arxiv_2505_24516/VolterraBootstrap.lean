/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. de Carvalho-Neto, Cícero L.
   Frota, Pedro G. P. Torelli, "A General Version of Carathéodory's Existence and Uniqueness
   Theorem", arXiv:2505.24516 (v1), https://arxiv.org/abs/2505.24516v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24516.VolterraFormulation

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convolution.Young

/-!
# Fractional Volterra $L^p$ Bootstrap and Full Integral Equivalence

Proves under standard Lean axioms the right-endpoint Riemann–Liouville integrability to $L^1$
extraction lemma, the one-step Young / Riesz-potential $L^q \to L^{q'}$ fractional-integral
regularity bootstrap on $(0, T)$, and the full equivalence between multi-order Caputo fractional
Cauchy solutions and the Volterra system of Lebesgue integral equations without any prior $L^p$
regularity hypothesis on the candidate solution $\varphi$, from `arXiv:2505.24516v1`.

## Main declarations

- `Papers.arxiv_2505_24516.integrableOn_of_riemannLiouvilleIntegrable_right`: right-endpoint
  Riemann–Liouville integrability of order $\alpha \in (0, 1]$ implies $L^1$ integrability on
  $(a, b)$.
- `Papers.arxiv_2505_24516.integrableOn_and_memLp_one_of_volterra`: any solution of the Volterra
  integral system with Riemann–Liouville integrable Nemytskii coordinates belongs to $L^1(0, T)$.
- `Papers.arxiv_2505_24516.memLp_riemannLiouvilleIntegral_step`: one-step Young / Riesz-potential
  $L^q \to L^{(1 / q - \rho / 2)^{-1}}$ bootstrap for Riemann–Liouville fractional integrals on
  $(0, T)$.
- `Papers.arxiv_2505_24516.memLp_and_continuousOn_of_volterra_of_growth`: full $L^1 \to L^p \to
  C([0, T])$ bootstrap for solutions of the Volterra integral equation under Carathéodory
  regularity and $(C_p^*)$ growth.
- `Papers.arxiv_2505_24516.isFractionalCauchySolution_iff_volterra_of_growth`,
  `Papers.arxiv_2505_24516.isFractionalCauchySolution_iff_volterra`: unguarded Volterra integral
  equivalence for multi-order Caputo fractional Cauchy problems under $(C_p^*)$ growth and under
  $L^p$-Carathéodory hypotheses.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 3 Proposition `\ref{integralequ}` (L321–361):
    `isFractionalCauchySolution_iff_volterra`,
    `isFractionalCauchySolution_iff_volterra_of_growth`,
    `memLp_and_continuousOn_of_volterra_of_growth`.

## Formalization Notes

None in Proposition `\ref{integralequ}`: in Lebesgue integration theory, asserting that the
pointwise integral equation `\eqref{eqint}` holds on $[0, T]$ implicitly includes Lebesgue
integrability of the singular integrand at each $t \in [0, T]$ (`RiemannLiouvilleIntegrable`),
from which $L^1(0, T)$ integrability and finitely many Riesz-potential / Young convolution steps
recover $\varphi \in L^p(0, T)$ and $\varphi \in C([0, T]; \mathbb{R}^n)$ prior to applying the
Nemytskii $L^p$ estimate.
-/

public section

open Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

namespace Papers.arxiv_2505_24516

/-! ### Right-Endpoint Riemann–Liouville Integrability and Initial $L^1$ Regularity -/

section InitialIntegrability

private lemma memLp_coord_of_memLp {n : ℕ} {p : ℝ≥0∞} {μ : Measure ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg : MemLp g p μ) (j : Fin n) :
    MemLp (fun t ↦ g t j) p μ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact (hg.norm.const_mul ‖L‖).mono'
    (L.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ L.le_opNorm (g t))

private lemma memLp_toLp_of_forall {n : ℕ} {p : ℝ≥0∞} {μ : Measure ℝ}
    {F : Fin n → ℝ → ℝ} (hF : ∀ j, MemLp (F j) p μ) :
    MemLp (fun t ↦ WithLp.toLp 2 fun j ↦ F j t) p μ := by
  let singleCLM : Fin n → ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := fun j ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j 1)
  have hterm : ∀ j : Fin n, MemLp (fun t ↦ singleCLM j (F j t)) p μ := fun j ↦
    ((hF j).norm.const_mul ‖singleCLM j‖).mono'
      ((singleCLM j).continuous.comp_aestronglyMeasurable (hF j).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ (singleCLM j).le_opNorm (F j t))
  have hsum : ∀ s : Finset (Fin n),
      MemLp (fun t ↦ ∑ j ∈ s, singleCLM j (F j t)) p μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have heq : (fun t ↦ ∑ k ∈ insert j s, singleCLM k (F k t)) =
          (fun t ↦ singleCLM j (F j t)) + fun t ↦ ∑ k ∈ s, singleCLM k (F k t) := by
        ext t; simp [Finset.sum_insert hj]
      rw [heq]
      exact (hterm j).add ih
  have heq : (fun t ↦ WithLp.toLp 2 fun j ↦ F j t) =
      fun t ↦ ∑ j ∈ Finset.univ, singleCLM j (F j t) := by
    ext t k
    simp [singleCLM, Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact hsum Finset.univ

private lemma memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (q : ℝ≥0∞) (hg : ContinuousOn g (Icc 0 T)) :
    MemLp g q (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (memLp_top_of_bound ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo) C ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

private lemma continuousOn_toLp_iff {n : ℕ} {s : Set ℝ} {F : Fin n → ℝ → ℝ} :
    ContinuousOn (fun t ↦ WithLp.toLp 2 fun j ↦ F j t) s ↔ ∀ j, ContinuousOn (F j) s :=
  ⟨fun h j ↦ (EuclideanSpace.proj j).continuous.comp_continuousOn h, fun h ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr h)⟩

/-- Under standard Lean axioms, right-endpoint Riemann–Liouville integrability of order
`α ∈ (0, 1]` at `b` implies standard Bochner integrability on `(a, b)`, obtained by multiplying by
the continuous bounded weight `s ↦ Γ(α) (b - s)^{1 - α}` on `[a, b]`. -/
theorem integrableOn_of_riemannLiouvilleIntegrable_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α a b : ℝ} {h : ℝ → E}
    (hα : α ∈ Ioc 0 1) (hrl : RiemannLiouvilleIntegrable α a h b) :
    IntegrableOn h (Ioo a b) := by
  rw [riemannLiouvilleIntegrable_iff] at hrl
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα.1
  let w : ℝ → ℝ := fun s ↦ Real.Gamma α * (b - s) ^ (1 - α)
  have hw_cont : ContinuousOn w (Icc a b) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr h1α)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo a b)) :=
    (hw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hw_bound : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖w s‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hC s (Ioo_subset_Icc_self hs)
  have hmul : IntegrableOn (fun s ↦ w s • (((b - s) ^ (α - 1) / Real.Gamma α) • h s))
      (Ioo a b) :=
    Integrable.bdd_smul hrl C hw_meas hw_bound
  refine hmul.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  have hbs : 0 < b - s := sub_pos.mpr hs.2
  have hscalar : w s * ((b - s) ^ (α - 1) / Real.Gamma α) = 1 := by
    dsimp [w]
    have hrpow : (b - s) ^ (1 - α) * (b - s) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hbs, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    calc Real.Gamma α * (b - s) ^ (1 - α) * ((b - s) ^ (α - 1) / Real.Gamma α)
        = ((b - s) ^ (1 - α) * (b - s) ^ (α - 1)) * (Real.Gamma α / Real.Gamma α) := by ring
      _ = 1 := by rw [hrpow, div_self hGα.ne', mul_one]
  dsimp only
  rw [smul_smul, hscalar, one_smul]

/-- Under standard Lean axioms, if `φ` satisfies the multi-order Volterra integral equation on
`[0, T]` with orders `α j ∈ (0, 1]` and each coordinate integrand `s ↦ f (φ s) s j` is
Riemann–Liouville integrable on `[0, T]`, then every coordinate integrand is integrable on `(0, T)`
and `φ` belongs to `L^1(0, T; ℝ^n)`. -/
theorem integrableOn_and_memLp_one_of_volterra {n : ℕ} {T : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1)
    (hrl : ∀ j, ∀ t ∈ Icc 0 T, RiemannLiouvilleIntegrable (α j) 0 (fun s ↦ f (φ s) s j) t)
    (hvolt : ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t) :
    (∀ j, IntegrableOn (fun s ↦ f (φ s) s j) (Ioo 0 T)) ∧
      MemLp φ 1 (volume.restrict (Ioo 0 T)) := by
  have hj_int : ∀ j, IntegrableOn (fun s ↦ f (φ s) s j) (Ioo 0 T) := fun j ↦
    integrableOn_of_riemannLiouvilleIntegrable_right (hα j) (hrl j T ⟨hT, le_rfl⟩)
  refine ⟨hj_int, ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hj_volt_lp : ∀ j,
      MemLp (fun t ↦ ξ j + riemannLiouvilleIntegral (α j) 0 (fun s ↦ f (φ s) s j) t) 1 μ :=
    fun j ↦ (memLp_const (ξ j)).add (memLp_one_iff_integrable.mpr
      (integrableOn_riemannLiouvilleIntegral_of_integrableOn (hα j).1 (hj_int j)))
  have hvolt_lp : MemLp (volterraOperator α f ξ φ) 1 μ := by
    rw [funext (volterraOperator_def α f ξ φ)]
    exact memLp_toLp_of_forall hj_volt_lp
  refine hvolt_lp.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (hvolt t (Ioo_subset_Icc_self ht)).symm

end InitialIntegrability

/-! ### Young / Riesz-Potential $L^q \to L^{q'}$ Fractional-Integral Step -/

section YoungStep

private lemma memLp_of_integrable_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} {q : ℝ} (hq : 0 < q) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun s ↦ ‖f s‖ ^ q) μ) :
    MemLp f (ENNReal.ofReal q) μ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hnn : 0 ≤ ∫ s, ‖f s‖ ^ q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hlint : ∫⁻ s, ‖f s‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ s, ‖f s‖ ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  have hel : eLpNorm f (ENNReal.ofReal q) μ =
      ENNReal.ofReal ((∫ s, ‖f s‖ ^ q ∂μ) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal hq.le, hlint, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
  exact memLp_iff.mpr (hel ▸ ENNReal.ofReal_lt_top)

/-- One-step Young / Riesz-potential regularity gain under standard Lean axioms: for `0 ≤ T`,
`ρ ∈ (0, 1]`, `1 ≤ q` with `ρ ≤ 1 / q`, and `α ∈ [ρ, 1]`, the Riemann–Liouville fractional
integral `riemannLiouvilleIntegral α 0` maps `L^q(0, T; E)` into `L^{q'}(0, T; E)` with
`q' = (1 / q - ρ / 2)⁻¹`. -/
theorem memLp_riemannLiouvilleIntegral_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T ρ q α : ℝ} {h : ℝ → E}
    (hT : 0 ≤ T) (hρ : ρ ∈ Ioc 0 1) (hq : 1 ≤ q) (hρq : ρ ≤ 1 / q)
    (hα : α ∈ Icc ρ 1)
    (hh : MemLp h (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) :
    MemLp (riemannLiouvilleIntegral α 0 h)
      (ENNReal.ofReal (1 / q - ρ / 2)⁻¹) (volume.restrict (Ioo 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let q' : ℝ := (1 / q - ρ / 2)⁻¹
  let r : ℝ := (1 - ρ / 2)⁻¹
  have hα0 : 0 < α := hρ.1.trans_le hα.1
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq'_inv_pos : 0 < 1 / q - ρ / 2 := by linarith [hρ.1]
  have hq'_pos : 0 < q' := inv_pos.mpr hq'_inv_pos
  have hr_inv_pos : 0 < 1 - ρ / 2 := by linarith [hρ.2]
  have hr_pos : 0 < r := inv_pos.mpr hr_inv_pos
  have hr1 : 1 ≤ r := (one_le_inv₀ hr_inv_pos).mpr (by linarith [hρ.1])
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hr_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1
  have hpqr : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal r)⁻¹ = 1 + (ENNReal.ofReal q')⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.ofReal_inv_of_pos hq'_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hr_pos.le),
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hq'_pos.le)]
    congr 1
    dsimp [r, q']
    rw [inv_inv, inv_inv, one_div]
    ring
  have hh_int : IntegrableOn h (Ioo 0 T) :=
    memLp_one_iff_integrable.mp (hh.mono_exponent hq_enn)
  have hrl_meas : AEStronglyMeasurable (riemannLiouvilleIntegral α 0 h) μ :=
    (integrableOn_riemannLiouvilleIntegral_of_integrableOn hα0 hh_int).aestronglyMeasurable
  have hf₀ : MemLp ((Ioo 0 T).indicator h) (ENNReal.ofReal q) volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hh
  let k₀ : ℝ → ℝ := fun u ↦ u ^ (α - 1) / Real.Gamma α
  have hexp_ρ : -1 < (ρ - 1) * r := by
    have hpos : 0 < (ρ - 1) * r + 1 := by
      have h2ρ : 2 - ρ ≠ 0 := by linarith [hρ.2]
      have heq : (ρ - 1) * r + 1 = (ρ / 2) / (1 - ρ / 2) := by
        dsimp [r]; field_simp [hr_inv_pos.ne', h2ρ]; ring
      rw [heq]
      exact div_pos (half_pos hρ.1) hr_inv_pos
    linarith
  have hexp : -1 < (α - 1) * r :=
    hexp_ρ.trans_le (mul_le_mul_of_nonneg_right (by linarith [hα.1]) hr_pos.le)
  have hurpow : IntegrableOn (fun u : ℝ ↦ u ^ ((α - 1) * r)) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' hexp)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hk₀_eq : (fun u ↦ ‖k₀ u‖ ^ r) =ᵐ[μ]
      fun u ↦ (Real.Gamma α) ^ (-r) * u ^ ((α - 1) * r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [k₀]
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.rpow_pos_of_pos hu.1 _) hGα),
      div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hu.1.le _) (inv_nonneg.mpr hGα.le),
      ← Real.rpow_mul hu.1.le, Real.inv_rpow hGα.le, ← Real.rpow_neg hGα.le, mul_comm]
  have hk₀_lp : MemLp k₀ (ENNReal.ofReal r) μ :=
    memLp_of_integrable_norm_rpow hr_pos
      ((measurable_id.pow_const _).div_const _).aestronglyMeasurable
      ((hurpow.const_mul _).congr hk₀_eq.symm)
  let k : ℝ → ℝ := (Ioo 0 T).indicator k₀
  have hk_lp : MemLp k (ENNReal.ofReal r) volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hk₀_lp
  let f : ℝ → ℝ≥0∞ := fun s ↦ ‖(Ioo 0 T).indicator h s‖ₑ
  let g : ℝ → ℝ≥0∞ := fun u ↦ ‖k u‖ₑ
  have hf_meas : AEMeasurable f volume := hf₀.aestronglyMeasurable.eNorm
  have hg_meas : AEMeasurable g volume := hk_lp.aestronglyMeasurable.eNorm
  have hpt : ∀ᵐ t ∂μ,
      ‖riemannLiouvilleIntegral α 0 h t‖ₑ ≤ ‖(f ⋆ₗ[volume] g) t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [eNorm_eq_self, riemannLiouvilleIntegral_def, lconvolution_def]
    calc ‖∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • h s‖ₑ
        ≤ ∫⁻ s in Ioo 0 t, ‖((t - s) ^ (α - 1) / Real.Gamma α) • h s‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s in Ioo 0 t, f s * g (-s + t) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hs_mem : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hts_mem : -s + t ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
          rw [eNorm_smul, mul_comm]
          dsimp [f, g, k, k₀]
          rw [indicator_of_mem hs_mem, indicator_of_mem hts_mem, neg_add_eq_sub]
      _ ≤ ∫⁻ s, f s * g (-s + t) ∂volume := setLIntegral_le_lintegral _ _
  have hel : eLpNorm (riemannLiouvilleIntegral α 0 h) (ENNReal.ofReal q') μ < ⊤ := by
    calc eLpNorm (riemannLiouvilleIntegral α 0 h) (ENNReal.ofReal q') μ
        ≤ eLpNorm (f ⋆ₗ[volume] g) (ENNReal.ofReal q') μ :=
          eLpNorm_mono_eNorm_ae hrl_meas hpt
      _ ≤ eLpNorm (f ⋆ₗ[volume] g) (ENNReal.ofReal q') volume :=
          eLpNorm_restrict_le _ _ _ _
      _ ≤ eLpNorm f (ENNReal.ofReal q) volume * eLpNorm g (ENNReal.ofReal r) volume :=
          eLpNorm_lconvolution_le hq_enn hr_enn hpqr hf_meas hg_meas
      _ = eLpNorm ((Ioo 0 T).indicator h) (ENNReal.ofReal q) volume *
            eLpNorm k (ENNReal.ofReal r) volume := by
          rw [eLpNorm_eNorm _ hf₀.aestronglyMeasurable, eLpNorm_eNorm _ hk_lp.aestronglyMeasurable]
      _ < ⊤ := ENNReal.mul_lt_top hf₀.eLpNorm_lt_top hk_lp.eLpNorm_lt_top
  exact memLp_iff.mpr hel

end YoungStep

/-! ### Iterative $L^1 \to L^p \to C([0, T])$ Bootstrap and Full Volterra Equivalence -/

section FullBootstrap

private lemma satisfiesGrowthLp_mono_exponent {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {p q : ℝ≥0∞} {T : ℝ}
    {f : X → ℝ → Y} (hpq : p ≤ q) (hf : SatisfiesGrowthLp q T f) :
    SatisfiesGrowthLp p T f := by
  rw [satisfiesGrowthLp_iff] at hf ⊢
  obtain ⟨γ, hγ, C, hC, hbound⟩ := hf
  exact ⟨γ, hγ.mono_exponent hpq, C, hC, hbound⟩

private lemma volterra_memLp_bootstrap_aux {n : ℕ} {T p α₀ : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα₀ : α₀ ∈ Ioc 0 1) (hα_ge : ∀ j, α j ∈ Icc α₀ 1)
    (hf_car : IsCaratheodory T f)
    (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hvolt : ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t) :
    ∀ (k : ℕ) (q : ℝ), 1 ≤ q → 1 / q ≤ (k : ℝ) * (α₀ / 2) →
      MemLp φ (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)) →
      MemLp φ (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  intro k
  induction k with
  | zero =>
    intro q hq hbound _
    have hq_pos : 0 < 1 / q := one_div_pos.mpr (zero_lt_one.trans_le hq)
    simp only [Nat.cast_zero, zero_mul] at hbound
    linarith
  | succ k ih =>
    intro q hq hbound hφ_q
    rcases le_or_gt p q with hpq | hqp
    · exact hφ_q.mono_exponent (ENNReal.ofReal_le_ofReal hpq)
    · have hf_gr_q : SatisfiesGrowthLp (ENNReal.ofReal q) T f :=
        satisfiesGrowthLp_mono_exponent (ENNReal.ofReal_le_ofReal hqp.le) hf_gr
      have hnem_q : MemLp (fun s ↦ f (φ s) s) (ENNReal.ofReal q) μ := by
        have hlp := nemytskii_memLp_of_isCaratheodory_growth hf_car hf_gr_q hφ_q
        rwa [funext (nemytskii_apply f φ)] at hlp
      rcases lt_or_ge (1 / q) α₀ with hsmall | hlarge
      · have hq1 : 1 < q := by
          have h1q : 1 / q < 1 := hsmall.trans_le hα₀.2
          have hq0 : 0 < q := zero_lt_one.trans_le hq
          rwa [div_lt_one hq0] at h1q
        have hvolt_cont : ContinuousOn (volterraOperator α f ξ φ) (Icc 0 T) := by
          rw [funext (volterraOperator_def α f ξ φ), continuousOn_toLp_iff]
          exact fun j ↦ continuousOn_const.add (continuousOn_riemannLiouvilleIntegral_of_memLp
            hq1 (hsmall.trans_le (hα_ge j).1) (memLp_coord_of_memLp hnem_q j))
        exact memLp_of_continuousOn_Icc (ENNReal.ofReal p) (hvolt_cont.congr hvolt)
      · let q' : ℝ := (1 / q - α₀ / 2)⁻¹
        have hq'_inv_pos : 0 < 1 / q - α₀ / 2 := by linarith [hα₀.1]
        have hq'1 : 1 ≤ q' := (one_le_inv₀ hq'_inv_pos).mpr
          (by have : 1 / q ≤ 1 := div_le_one_of_le₀ hq (zero_le_one.trans hq); linarith [hα₀.1])
        have hq'_inv : 1 / q' = 1 / q - α₀ / 2 := by dsimp [q']; rw [one_div, inv_inv]
        have hq'_bound : 1 / q' ≤ (k : ℝ) * (α₀ / 2) := by
          rw [hq'_inv]
          push_cast at hbound
          linarith
        have hj_q' : ∀ j,
            MemLp (fun t ↦ ξ j + riemannLiouvilleIntegral (α j) 0 (fun s ↦ f (φ s) s j) t)
              (ENNReal.ofReal q') μ := fun j ↦
          (memLp_const (ξ j)).add (memLp_riemannLiouvilleIntegral_step hT hα₀ hq hlarge
            (hα_ge j) (memLp_coord_of_memLp hnem_q j))
        have hvolt_q' : MemLp (volterraOperator α f ξ φ) (ENNReal.ofReal q') μ := by
          rw [funext (volterraOperator_def α f ξ φ)]
          exact memLp_toLp_of_forall hj_q'
        have hφ_q' : MemLp φ (ENNReal.ofReal q') μ := by
          refine hvolt_q'.ae_eq ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact (hvolt t (Ioo_subset_Icc_self ht)).symm
        exact ih q' hq'1 hq'_bound hφ_q'

/-- Full $L^1 \to L^p \to C([0, T])$ bootstrap under standard Lean axioms: if `f` is Carathéodory
on `[0, T]` with $(C_p^*)$ growth (`1 / α j < p` and `α j ∈ (0, 1]`), and `φ` satisfies the
Volterra integral equation on `[0, T]` with Riemann–Liouville integrable coordinate integrands,
then `φ ∈ L^p(0, T; ℝ^n)` and `φ` is continuous on `[0, T]`. -/
theorem memLp_and_continuousOn_of_volterra_of_growth {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f)
    (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hrl : ∀ j, ∀ t ∈ Icc 0 T, RiemannLiouvilleIntegrable (α j) 0 (fun s ↦ f (φ s) s j) t)
    (hvolt : ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t) :
    MemLp φ (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) ∧ ContinuousOn φ (Icc 0 T) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : φ = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hzero]
    exact ⟨MemLp.zero, continuousOn_const⟩
  · let univ_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let α₀ : ℝ := (Finset.univ.image α).min' (univ_ne.image α)
    obtain ⟨j₀, _, hj₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image α) _)
    have hα₀ : α₀ ∈ Ioc 0 1 := by
      dsimp only [α₀]
      rw [← hj₀_eq]
      exact hα j₀
    have hα_ge : ∀ j, α j ∈ Icc α₀ 1 := fun j ↦
      ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem α (Finset.mem_univ j)), (hα j).2⟩
    have hφ_1 : MemLp φ (ENNReal.ofReal 1) (volume.restrict (Ioo 0 T)) := by
      rw [ENNReal.ofReal_one]
      exact (integrableOn_and_memLp_one_of_volterra hT hα hrl hvolt).2
    let k₀ : ℕ := ⌈1 / (α₀ / 2)⌉₊
    have hk₀ : 1 / (1 : ℝ) ≤ (k₀ : ℝ) * (α₀ / 2) := by
      rw [div_one]
      exact (div_le_iff₀ (half_pos hα₀.1)).mp (Nat.le_ceil _)
    have hφ_p : MemLp φ (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) :=
      volterra_memLp_bootstrap_aux hT hα₀ hα_ge hf_car hf_gr hvolt k₀ 1 le_rfl hk₀ hφ_1
    have hsol : IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ :=
      (isFractionalCauchySolution_iff_volterra_of_memLp_of_growth hT hα hp hf_car hf_gr hφ_p).mpr
        hvolt
    exact ⟨hφ_p, ((isFractionalCauchySolution_iff_continuousOn_and_volterra
      hT hα hp hf_car hf_gr).mp hsol).1⟩

/-- Equivalence under standard Lean axioms between multi-order Caputo fractional Cauchy solutions
and the Volterra system of Lebesgue integral equations on `[0, T]` under Carathéodory regularity
and $(C_p^*)$ growth when `α j ∈ (0, 1]` and `1 / α j < p`, without any prior `MemLp` or
continuity hypothesis on `φ`. -/
theorem isFractionalCauchySolution_iff_volterra_of_growth {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f)
    (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f) :
    IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ↔
      (∀ j, ∀ t ∈ Icc 0 T, RiemannLiouvilleIntegrable (α j) 0 (fun s ↦ f (φ s) s j) t) ∧
        ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t := by
  constructor
  · intro hsol
    obtain ⟨hφ_cont, hvolt⟩ :=
      (isFractionalCauchySolution_iff_continuousOn_and_volterra hT hα hp hf_car hf_gr).mp hsol
    refine ⟨fun j t ht ↦ ?_, hvolt⟩
    have hp1 : 1 < p := (one_le_one_div (hα j).1 (hα j).2).trans_lt (hp j)
    have hαp : 1 / p < α j := (one_div_lt (zero_lt_one.trans hp1) (hα j).1).mpr (hp j)
    have hnem_lp : MemLp (fun s ↦ f (φ s) s) (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) := by
      have hlp := nemytskii_memLp_of_isCaratheodory_growth hf_car hf_gr
        (memLp_of_continuousOn_Icc (ENNReal.ofReal p) hφ_cont)
      rwa [funext (nemytskii_apply f φ)] at hlp
    exact riemannLiouvilleIntegrable_of_memLp hp1 hαp (memLp_coord_of_memLp hnem_lp j) ht
  · rintro ⟨hrl, hvolt⟩
    have hφ_cont :=
      (memLp_and_continuousOn_of_volterra_of_growth hT hα hp hf_car hf_gr hrl hvolt).2
    exact (isFractionalCauchySolution_iff_continuousOn_and_volterra hT hα hp hf_car hf_gr).mpr
      ⟨hφ_cont, hvolt⟩

/-- Full Volterra integral characterization under standard Lean axioms of solutions to the
multi-order Caputo fractional Cauchy problem for an $L^p$-Carathéodory vector field `f` when
`α j ∈ (0, 1]` and `1 / α j < p`, requiring no prior `MemLp` or continuity assumption on `φ`. -/
theorem isFractionalCauchySolution_iff_volterra {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf : IsLpCaratheodory (ENNReal.ofReal p) T f) :
    IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ↔
      (∀ j, ∀ t ∈ Icc 0 T, RiemannLiouvilleIntegrable (α j) 0 (fun s ↦ f (φ s) s j) t) ∧
        ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t :=
  isFractionalCauchySolution_iff_volterra_of_growth hT hα hp
    (isLpCaratheodory_iff _ _ _ |>.mp hf).1
    (isLpCaratheodory_iff _ _ _ |>.mp hf).2.1

end FullBootstrap

end Papers.arxiv_2505_24516
