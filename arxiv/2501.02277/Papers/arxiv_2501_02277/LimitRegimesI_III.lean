module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277, https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02277.BranchingAsymptotics
public import Papers.arxiv_2501_02277.PoissonImmigration
public import Papers.arxiv_2501_02277.NonExtinction
public import Papers.arxiv_2501_02277.LaplaceWeakLimits
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limit Theorems for Critical MBPNPI in Regimes (i)–(iii)

Formalizes the first three limit regimes from Section 5 (`\label{limtheor}`, `\label{thm4.6}`
(i)–(iii)) of Kosto V. Mitov and Nikolay M. Yanev, *On a class of critical Markov branching
processes with non-homogeneous Poisson immigration* (`arXiv:2501.02277`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2501_02277.normalizedProcessLaw`,
  `Papers.arxiv_2501_02277.normalizedProcessProbMeasure`,
  `Papers.arxiv_2501_02277.clampedNormalizedProbMeasure`,
  `Papers.arxiv_2501_02277.laplaceTransform_normalizedProcessLaw_eq_mbpnpiPgf`: normalized process
  laws on $\mathbb{R}_{\ge 0}$ and Laplace-transform bridge.
- `Papers.arxiv_2501_02277.tendsto_invScaleW_div_invImmigScalePsi_zero`,
  `Papers.arxiv_2501_02277.tendsto_mbpnpiExponentI_regime_i`,
  `Papers.arxiv_2501_02277.tendsto_laplace_regime_i`,
  `Papers.arxiv_2501_02277.tendsto_law_regime_i`,
  `Papers.arxiv_2501_02277.isEquivalent_tail_regime_i`: heavy-tail immigrant regime
  ($t q(t) \to \infty$).
- `Papers.arxiv_2501_02277.gammaDomainScaledLaw`,
  `Papers.arxiv_2501_02277.regime_ii_alpha_eq_gamma`,
  `Papers.arxiv_2501_02277.tendsto_mbpnpiExponentI_regime_ii`,
  `Papers.arxiv_2501_02277.tendsto_laplace_regime_ii`,
  `Papers.arxiv_2501_02277.tendsto_law_regime_ii`,
  `Papers.arxiv_2501_02277.isEquivalent_tail_regime_ii`, and the `*_literalW` counterparts:
  critical boundary regime ($t q(t) \to C \in (0, \infty)$).
- `Papers.arxiv_2501_02277.deltaTail`, `Papers.arxiv_2501_02277.condGeneratingFuncLimit`,
  `Papers.arxiv_2501_02277.integrableOn_survivalTailQ_Ioi`,
  `Papers.arxiv_2501_02277.tendsto_mbpnpiExponentI_regime_iii`,
  `Papers.arxiv_2501_02277.cond_pgf_pos_eq`,
  `Papers.arxiv_2501_02277.tendsto_cond_pgf_regime_iii`: integrable-tail conditional limit
  ($Q < \infty$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02277`, Section 5):
- `\label{thm4.6}`(i) (Theorem 5.1(i)): `tendsto_laplace_regime_i`, `tendsto_law_regime_i`,
  `isEquivalent_tail_regime_i`.
- `\label{thm4.6}`(ii) (Theorem 5.1(ii)): `tendsto_laplace_regime_ii`, `tendsto_law_regime_ii`,
  `isEquivalent_tail_regime_ii`, `tendsto_laplace_regime_ii_literalW`,
  `tendsto_law_regime_ii_literalW`, `isEquivalent_tail_regime_ii_literalW`.
- `\label{thm4.6}`(iii) (Theorem 5.1(iii)): `deltaTail`, `condGeneratingFuncLimit`,
  `cond_pgf_pos_eq`, `tendsto_cond_pgf_regime_iii`.

## Formalization Notes

In `arXiv:2501.02277` `\label{thm4.6}`(i), the tail asymptotic omits $\alpha < 1$. In
`\label{thm4.6}`(ii), the statement writes the normalization as $W(t)$ and tail constant as $C p$
(a slip for $C \rho$), and omits $\gamma < 1$, whereas its proof normalizes by $W(\mu t)$ (giving
transform $(1 + \lambda^\gamma)^{-C\rho}$ and tail $C\rho x^{-\gamma}/\Gamma(1-\gamma)$); literal
$W(t)$ normalization gives $(1 + \mu\lambda^\gamma)^{-C\rho}$ and tail
$\mu C\rho x^{-\gamma}/\Gamma(1-\gamma)$. Both normalizations are formalized below.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal Asymptotics

namespace Papers.arxiv_2501_02277

/-! ### 1. Normalized Process Laws and Analytic Helpers -/

private lemma exp_neg_div_mem_Icc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.exp (-x / y) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le,
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hy.le)⟩

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the normalized process `(Y t / a t).toNNReal` on `ℝ≥0`. -/
noncomputable def normalizedProcessLaw (P : Measure Ω) (Y : ℝ → Ω → ℕ) (a : ℝ → ℝ)
    (t : ℝ) : Measure ℝ≥0 := P.map (fun ω ↦ ((Y t ω : ℝ) / a t).toNNReal)
/-- Definitional unfolding of `normalizedProcessLaw`. -/
lemma normalizedProcessLaw_def (P : Measure Ω) (Y : ℝ → Ω → ℕ) (a : ℝ → ℝ) (t : ℝ) :
    normalizedProcessLaw P Y a t = P.map (fun ω ↦ ((Y t ω : ℝ) / a t).toNNReal) := rfl

/-- Evaluation lemma for `normalizedProcessLaw`. -/
@[simp, grind =] lemma normalizedProcessLaw_apply (P : Measure Ω) (Y : ℝ → Ω → ℕ) (a : ℝ → ℝ)
    (t : ℝ) : normalizedProcessLaw P Y a t = P.map (fun ω ↦ ((Y t ω : ℝ) / a t).toNNReal) := rfl

/-- Almost-everywhere measurability of the normalized process `(Y t / a t).toNNReal` for `t ≥ 0`. -/
lemma aemeasurable_normalizedProcess {P : Measure Ω} {μ : ℝ} {ν_ξ ν_I : Measure ℕ} {r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) (a : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (fun ω ↦ ((Y t ω : ℝ) / a t).toNNReal) P :=
  (continuous_real_toNNReal.measurable.comp (measurable_from_top (f := fun n : ℕ ↦
    (n : ℝ) / a t))).comp_aemeasurable (mbpnpiProcess_aemeasurable hY ht)

/-- The law of `(Y t / a t).toNNReal` packaged as a `ProbabilityMeasure ℝ≥0` for `t ≥ 0`. -/
noncomputable def normalizedProcessProbMeasure (P : Measure Ω) [IsProbabilityMeasure P] {μ : ℝ}
    {ν_ξ ν_I : Measure ℕ} {r : ℝ → ℝ} (Y : ℝ → Ω → ℕ) (a : ℝ → ℝ) (t : ℝ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) (ht : 0 ≤ t) : ProbabilityMeasure ℝ≥0 :=
  ⟨normalizedProcessLaw P Y a t, (Measure.isProbabilityMeasure_map_iff
    (aemeasurable_normalizedProcess hY a ht)).mpr inferInstance⟩

/-- Underlying measure coercion for `normalizedProcessProbMeasure`. -/
@[simp] lemma coe_normalizedProcessProbMeasure (P : Measure Ω) [IsProbabilityMeasure P] {μ : ℝ}
    {ν_ξ ν_I : Measure ℕ} {r : ℝ → ℝ} (Y : ℝ → Ω → ℕ) (a : ℝ → ℝ) (t : ℝ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) (ht : 0 ≤ t) :
    (normalizedProcessProbMeasure P Y a t hY ht : Measure ℝ≥0) = normalizedProcessLaw P Y a t := rfl

/-- Total-in-`t` extension of `normalizedProcessProbMeasure` (`Measure.dirac 0` for `t < 0`). -/
noncomputable def clampedNormalizedProbMeasure (P : Measure Ω) [IsProbabilityMeasure P] {μ : ℝ}
    {ν_ξ ν_I : Measure ℕ} {r : ℝ → ℝ} (Y : ℝ → Ω → ℕ) (a : ℝ → ℝ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) (t : ℝ) : ProbabilityMeasure ℝ≥0 :=
  ⟨@ite (Measure ℝ≥0) (0 ≤ t) (Classical.propDecidable _) (normalizedProcessLaw P Y a t)
    (Measure.dirac 0), by
    classical
    split_ifs with ht <;> [exact (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_normalizedProcess hY a ht)).mpr inferInstance; infer_instance]⟩

/-- Underlying measure of `clampedNormalizedProbMeasure` on `t ≥ 0`. -/
lemma coe_clampedNormalizedProbMeasure_of_nonneg (P : Measure Ω) [IsProbabilityMeasure P] {μ : ℝ}
    {ν_ξ ν_I : Measure ℕ} {r : ℝ → ℝ} (Y : ℝ → Ω → ℕ) (a : ℝ → ℝ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {t : ℝ} (ht : 0 ≤ t) :
    (clampedNormalizedProbMeasure P Y a hY t : Measure ℝ≥0) = normalizedProcessLaw P Y a t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Bridge between the Laplace transform of `normalizedProcessLaw P Y a t` and `pgf (Y t) P`. -/
theorem laplaceTransform_normalizedProcessLaw {P : Measure Ω} {μ : ℝ} {ν_ξ ν_I : Measure ℕ}
    {r : ℝ → ℝ} {Y : ℝ → Ω → ℕ} (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {a : ℝ → ℝ} {t : ℝ}
    (lam : ℝ) (ht : 0 ≤ t) (ha : 0 < a t) :
    TauCeti.laplaceTransform (normalizedProcessLaw P Y a t) lam =
      TauCeti.Probability.pgf (Y t) P (Real.exp (-lam / a t)) := by
  rw [normalizedProcessLaw_def, TauCeti.laplaceTransform_apply, TauCeti.Probability.pgf_def,
    integral_map (aemeasurable_normalizedProcess hY a ht) (by fun_prop : Continuous fun x : ℝ≥0 ↦
      Real.exp (-(lam * (x : ℝ)))).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) ha.le), ← Real.exp_nat_mul]
    congr 1; ring)

/-- MBPNPI Laplace transform representation via `mbpnpiPgf` when `lam ≥ 0` and `a t > 0`. -/
theorem laplaceTransform_normalizedProcessLaw_eq_mbpnpiPgf {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {a : ℝ → ℝ} {t lam : ℝ} (ht : 0 ≤ t) (ha : 0 < a t)
    (hlam : 0 ≤ lam) :
    TauCeti.laplaceTransform (normalizedProcessLaw P Y a t) lam =
      mbpnpiPgf μ ν_ξ ν_I r t (Real.exp (-lam / a t)) :=
  (laplaceTransform_normalizedProcessLaw hY lam ht ha).trans
    (hY.pgf_eq hμ hoff himm hrate ht (exp_neg_div_mem_Icc hlam ha))

private lemma tendsto_laplace_of_tendsto_mbpnpiExponentI {P : Measure Ω} [IsProbabilityMeasure P]
    {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ} {Y : ℝ → Ω → ℕ} (hμ : 0 < μ)
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hrate : IsAsymptoticPoissonRate r ρ) (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {a : ℝ → ℝ}
    {lam L₀ : ℝ} (hlam : 0 ≤ lam) (ha : ∀ᶠ t in atTop, 0 ≤ t ∧ 0 < a t)
    (hI : Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t (Real.exp (-lam / a t))) atTop (𝓝 L₀)) :
    Tendsto (fun t ↦ TauCeti.laplaceTransform (normalizedProcessLaw P Y a t) lam)
      atTop (𝓝 (Real.exp (-L₀))) :=
  ((Real.continuous_exp.tendsto _).comp hI.neg).congr' (ha.mono fun _ ⟨ht, ha⟩ ↦
    (laplaceTransform_normalizedProcessLaw_eq_mbpnpiPgf hμ hoff himm hrate hY ht ha hlam).symm)

private lemma tendsto_clampedNormalizedProbMeasure {P : Measure Ω} [IsProbabilityMeasure P] {μ : ℝ}
    {ν_ξ ν_I : Measure ℕ} {r : ℝ → ℝ} {Y : ℝ → Ω → ℕ} (a : ℝ → ℝ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) (ν : ProbabilityMeasure ℝ≥0)
    (hlap : ∀ lam ≥ (0 : ℝ), Tendsto (fun t ↦ TauCeti.laplaceTransform
        (normalizedProcessLaw P Y a t) lam) atTop
      (𝓝 (TauCeti.laplaceTransform (ν : Measure ℝ≥0) lam))) :
    Tendsto (clampedNormalizedProbMeasure P Y a hY) atTop (𝓝 ν) :=
  tendsto_probabilityMeasure_of_tendsto_laplaceTransform _ _ fun lam hlam ↦ (hlap lam hlam).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
      dsimp only; rw [coe_clampedNormalizedProbMeasure_of_nonneg P Y a hY ht])
end

private lemma exp_neg_mul_log {a b : ℝ} (hb : 0 < b) :
    Real.exp (-(a * Real.log b)) = b ^ (-a) := by rw [Real.rpow_def_of_pos hb (-a)]; congr 1; ring
private lemma intervalIntegrable_survivalTailQ {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ}
    (ν_I : Measure ℕ) [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {a s : ℝ} (ha : 0 ≤ a)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ survivalTailQ μ ν_ξ ν_I u s) volume 0 a :=
  ((continuousOn_survivalTailQ_left hμ hoff hs.1 hs.2).mono
    Icc_subset_Ici_self).intervalIntegrable_of_Icc ha
private lemma tendsto_exp_scale_ratios {w : ℝ → ℝ} (hw : Tendsto w atTop atTop) {lam : ℝ}
    (hlam : 0 < lam) : Tendsto (fun t ↦ (1 - Real.exp (-lam / w t)) * w t / lam) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ (1 / (1 - Real.exp (-lam / w t))) / w t) atTop (𝓝 lam⁻¹) := by
  have hw0 := hw.eventually (eventually_gt_atTop 0)
  have h1 : Tendsto (fun t ↦ (1 - Real.exp (-lam / w t)) * w t / lam) atTop (𝓝 1) :=
    (((by simpa using (hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1 : HasDerivAt (fun u : ℝ ↦
      1 - Real.exp (-u)) 1 0).tendsto_slope_zero_right).comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop hw, hw0.mono fun _ h ↦ div_pos hlam h⟩)).congr'
      (hw0.mono fun _ h ↦ by simp; field_simp [h.ne', hlam.ne'])
  exact ⟨h1, by simpa only [mul_one] using ((h1.const_mul lam).inv₀
    (by positivity : lam * 1 ≠ 0)).congr' (hw0.mono fun _ h ↦ by field_simp [h.ne'])⟩
private lemma exists_nhds_one_pm {F : ℝ → ℝ} (hF : ContinuousAt F 1) (L₀ : ℝ) {ε : ℝ}
    (hL : F 1 = L₀) (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), L₀ - ε < F (1 - δ) ∧ F (1 + δ) < L₀ + ε := by
  obtain ⟨δ₀, hδ₀, hc⟩ := Metric.continuousAt_iff.mp hF ε hε
  let δ := min (1 / 4 : ℝ) (δ₀ / 2); have hδ : 0 < δ := lt_min (by norm_num) (half_pos hδ₀)
  have hlt : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have h1 := hc (x := 1 - δ) (by rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
  have h2 := hc (x := 1 + δ) (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ])
  rw [hL, Real.dist_eq, abs_lt] at h1 h2
  exact ⟨δ, ⟨hδ, (min_le_left _ _).trans_lt (by norm_num)⟩, by linarith [h1.1], by linarith [h2.2]⟩
private lemma exists_pm_bounds (L₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), L₀ - ε < (1 - δ) * L₀ ∧ (1 + δ) * L₀ < L₀ + ε :=
  exists_nhds_one_pm (continuous_id.mul continuous_const).continuousAt L₀ (one_mul L₀) hε
private lemma tendsto_comp_div_of_monotoneOn_rv {f g h : ℝ → ℝ} {a ρ c : ℝ}
    (hmono : MonotoneOn f (Ici a)) (hf : Asymptotics.IsRegularlyVarying f ρ)
    (hg : Tendsto g atTop atTop) (hc : 0 < c) (hdiv : Tendsto (fun t ↦ h t / g t) atTop (𝓝 c)) :
    Tendsto (fun t ↦ f (h t) / f (g t)) atTop (𝓝 (c ^ ρ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, ⟨hδ, hδh⟩, hd₁, hd₂⟩ := exists_nhds_one_pm ((continuous_const.mul
    continuous_id).continuousAt.rpow_const (Or.inl (mul_ne_zero hc.ne' one_ne_zero)) :
    ContinuousAt (fun u : ℝ ↦ (c * u) ^ ρ) 1) (c ^ ρ) (by simp) (half_pos hε)
  have h1δ : 0 < 1 - δ := by linarith only [hδh]
  filter_upwards [hg.eventually (eventually_ge_atTop (max (max a 1) (max a 1 / (c * (1 - δ))))),
    hg.eventually hf.1, hdiv.eventually (Icc_mem_nhds (by nlinarith : c * (1 - δ) < c)
      (by nlinarith : c < c * (1 + δ))), ((hf.tendsto_div (mul_pos hc h1δ)).comp hg).eventually
      (eventually_gt_nhds hd₁), ((hf.tendsto_div (mul_pos hc (by linarith only [hδ] :
        0 < 1 + δ))).comp hg).eventually (eventually_lt_nhds hd₂)] with t hge hfg hm hlo hhi
  have hgt := zero_lt_one.trans_le ((le_max_right a 1).trans ((le_max_left _ _).trans hge))
  have hc₁g : a ≤ c * (1 - δ) * g t := (le_max_left a 1).trans (mul_comm (g t) _ ▸
    (div_le_iff₀ (mul_pos hc h1δ)).mp ((le_max_right _ _).trans hge))
  have h1 := (le_div_iff₀ hgt).mp hm.1; have h2 := (div_le_iff₀ hgt).mp hm.2
  have hlo' := div_le_div_of_nonneg_right (hmono hc₁g (hc₁g.trans h1) h1) hfg.le
  have hhi' := div_le_div_of_nonneg_right (hmono (hc₁g.trans h1) (hc₁g.trans (h1.trans h2)) h2)
    hfg.le; dsimp only [Function.comp_apply] at hlo hhi; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlo, hlo', hε], by linarith only [hhi, hhi', hε]⟩
private lemma intervalIntegrable_rate_sub {r : ℝ → ℝ} {ρ t a b : ℝ}
    (hrate : IsAsymptoticPoissonRate r ρ) (hab : a ≤ b) (hbt : b ≤ t) :
    IntervalIntegrable (fun u ↦ r (t - u)) volume a b :=
  have hr : IntervalIntegrable r volume (t - b) (t - a) := ⟨((hrate.2.1.mono_set (fun _ h ↦
    (sub_nonneg.mpr hbt).trans h.1 : Icc (t - b) (t - a) ⊆ Ici 0)).integrableOn_isCompact
    isCompact_Icc).mono_set Ioc_subset_Icc_self,
    by simp [Ioc_eq_empty_of_le (sub_le_sub_left hab t)]⟩
  by simpa only [sub_sub_cancel] using (hr.comp_sub_left t).symm
private lemma intervalIntegrable_rate_mul_survivalTailQ {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ ρ : ℝ} {L r : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (hrate : IsAsymptoticPoissonRate r ρ)
    {t s a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (hs : s ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ r (t - u) * survivalTailQ μ ν_ξ ν_I u s) volume a b :=
  IntervalIntegrable.congr_ae ⟨(intervalIntegrable_rate_sub hrate hab hbt).1.bdd_mul (c := 1)
    (((continuousOn_survivalTailQ_left (ν_I := ν_I) hμ hoff hs.1 hs.2).mono (fun _ h ↦
      ha.trans h.1.le : Ioc a b ⊆ Ici 0)).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
      (Real.norm_of_nonneg (survivalTailQ_nonneg (ν_I := ν_I) hμ hoff (ha.trans hu.1.le)
        hs.1 hs.2)).symm ▸ survivalTailQ_le_one hμ hoff (ha.trans hu.1.le) hs.1 hs.2),
    by simp [Ioc_eq_empty_of_le hab]⟩ (Eventually.of_forall fun _ ↦ mul_comm _ _)
private lemma tendsto_mbpnpiExponentI_of_sandwich {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ}
    {L l r : ℝ → ℝ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    {s : ℝ → ℝ} (hs : ∀ᶠ t in atTop, s t ∈ Icc (0 : ℝ) 1) {L₀ : ℝ}
    (hbound : ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T ≥ (0 : ℝ),
      (∀ᶠ t in atTop, L₀ - ε < ρ * (1 - δ) *
        ∫ u in (0 : ℝ)..(t - T), survivalTailQ μ ν_ξ ν_I u (s t)) ∧
      (∀ᶠ t in atTop, ρ * (1 + δ) *
        ∫ u in (0 : ℝ)..(t - T), survivalTailQ μ ν_ξ ν_I u (s t) < L₀ + ε)) :
    Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t (s t)) atTop (𝓝 L₀) := by
  have : IsProbabilityMeasure ν_I := himm.1; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, ⟨hδ, _⟩, hTfn⟩ := hbound (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp <|
    hrate.2.2.2.eventually (Metric.ball_mem_nhds ρ (mul_pos hrate.1 hδ))
  let T := max 0 T₀; have hT : 0 ≤ T := le_max_left _ _; obtain ⟨hlo, hhi⟩ := hTfn T hT
  have hql : Tendsto (fun t ↦ zeroSurvivalTailQ μ ν_ξ ν_I (t - T) * ∫ u in (0 : ℝ)..T, r u)
      atTop (𝓝 0) := by
    simpa only [zero_mul, sub_eq_add_neg, id_eq, Function.comp_apply] using
      ((tendsto_zeroSurvivalTailQ_atTop hμ hoff himm).comp (tendsto_atTop_add_const_right atTop
        (-T) tendsto_id)).mul_const (∫ u in (0 : ℝ)..T, r u)
  filter_upwards [eventually_ge_atTop T, hs, hlo, hhi,
    hql.eventually (eventually_lt_nhds (half_pos hε))] with t hTt hst h₁ h₂ hq
  have htT := sub_nonneg.mpr hTt; have hqi := intervalIntegrable_survivalTailQ hμ ν_I hoff htT hst
  have hi1 := intervalIntegrable_rate_mul_survivalTailQ (ν_I := ν_I) hμ hoff hrate le_rfl htT
    (sub_le_self t hT) hst
  have hi2 := intervalIntegrable_rate_mul_survivalTailQ (ν_I := ν_I) hμ hoff hrate htT
    (sub_le_self t hT) le_rfl hst
  have hsp := (mbpnpiExponentI_def μ ν_ξ ν_I r t (s t)).symm ▸
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hqn u (hu : 0 ≤ u) := survivalTailQ_nonneg (ν_I := ν_I) hμ hoff hu hst.1 hst.2
  have hr u (hu : T ≤ u) := abs_lt.mp (Real.dist_eq _ _ ▸ hT₀ u ((le_max_right _ _).trans hu))
  have hI1₁ := (intervalIntegral.integral_const_mul (ρ * (1 - δ)) _).symm.trans_le <|
    intervalIntegral.integral_mono_on htT (hqi.const_mul _) hi1 fun u hu ↦
      mul_le_mul_of_nonneg_right (by linarith only [(hr (t - u) (by linarith [hu.2])).1])
        (hqn u hu.1)
  have hI1₂ := (intervalIntegral.integral_mono_on htT hi1 (hqi.const_mul (ρ * (1 + δ)))
    fun u hu ↦ mul_le_mul_of_nonneg_right (by linarith only [(hr (t - u) (by linarith [hu.2])).2])
      (hqn u hu.1)).trans_eq (intervalIntegral.integral_const_mul _ _)
  have hI2₁ := intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hT) fun u hu ↦
    mul_nonneg (hrate.2.2.1 (t - u) (sub_nonneg.mpr hu.2)) (hqn u (htT.trans hu.1))
  have hI2₂ := (intervalIntegral.integral_mono_on (sub_le_self t hT) hi2
    ((intervalIntegrable_rate_sub hrate (sub_le_self t hT) le_rfl).const_mul
      (zeroSurvivalTailQ μ ν_ξ ν_I (t - T))) fun u hu ↦ (mul_comm (r (t - u)) _).le.trans
      (mul_le_mul_of_nonneg_right ((survivalTailQ_le_zeroSurvivalTailQ (ν_I := ν_I) hμ hoff
        (htT.trans hu.1) hst.1 hst.2).trans (antitoneOn_survivalTailQ_left (ν_I := ν_I) hμ hoff
        le_rfl zero_le_one htT (htT.trans hu.1) hu.1)) (hrate.2.2.1 (t - u)
        (sub_nonneg.mpr hu.2)))).trans_eq ((intervalIntegral.integral_const_mul _ _).trans
      (congrArg _ (by simpa only [sub_sub_cancel, sub_self] using
        intervalIntegral.integral_comp_sub_left r t (a := t - T) (b := t))))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [h₁, hsp, hI1₁, hI2₁, hε], by linarith only [h₂, hsp, hI1₂, hI2₂, hq, hε]⟩

/-! ### 2. Regime (i) (`\label{thm4.6}`(i)): Heavy-Tail Immigrant Regime ($t q(t) \to \infty$) -/

private lemma tendsto_immigScalePsi_inv_div {ν_I : Measure ℕ} {α ρ : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hρ : 0 < ρ) :
    Tendsto (fun t ↦ immigScalePsi ν_I (invImmigScalePsi ν_I (ρ * t)) / (ρ * t)) atTop (𝓝 1) :=
  ((Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono fun _ hx ↦ hx.ne')).mp
    (isAsymptoticInverseAtTop_invImmigScalePsi himm).2).comp (tendsto_id.const_mul_atTop hρ)

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ γ α ρ C : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ} {Y : ℝ → Ω → ℕ}
  (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
  (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
include hμ hoff himm
/-- Scale ratio comparison $W(\mu t) / \overleftarrow{\Psi}(\rho t) \to 0$ when
$t q(t) \to \infty$. -/
theorem tendsto_invScaleW_div_invImmigScalePsi_zero (hρ : 0 < ρ)
    (htq : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop atTop) :
    Tendsto (fun t ↦ invScaleW ν_ξ (μ * t) / invImmigScalePsi ν_I (ρ * t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let c := min (ε / 2) 1; have hc : 0 < c := lt_min (half_pos hε) zero_lt_one
  have hcα : 0 < c ^ α := Real.rpow_pos_of_pos hc α
  have hg : Tendsto (fun t ↦ invImmigScalePsi ν_I (ρ * t)) atTop atTop :=
    (tendsto_invImmigScalePsi_atTop himm).comp (tendsto_id.const_mul_atTop hρ)
  have hrat : Tendsto (fun t ↦ immigScalePsi ν_I (invScaleW ν_ξ (μ * t)) /
      immigScalePsi ν_I (invImmigScalePsi ν_I (ρ * t))) atTop (𝓝 0) := by
    simpa only [inv_one, one_mul] using (((tendsto_immigScalePsi_inv_div himm hρ).inv₀
      one_ne_zero).mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (htq.const_mul_atTop hρ))).congr' ((eventually_gt_atTop 0).mono fun t ht ↦ by
        rw [zeroSurvivalTailQ_eq_inv_immigScalePsi hμ hoff himm ht.le]
        have h1 := (immigScalePsi_pos himm (one_le_invImmigScalePsi himm (mul_pos hρ ht))).ne'
        have h2 := (immigScalePsi_pos himm (one_le_invScaleW hoff (mul_nonneg hμ.le ht.le))).ne'
        field_simp [hρ.ne', ht.ne', h1, h2])
  filter_upwards [eventually_ge_atTop 0, hg.eventually (eventually_gt_atTop (1 / c)),
    hg.eventually (isRegularlyVarying_immigScalePsi himm).1,
    hrat.eventually (eventually_lt_nhds (half_pos hcα)),
    (((isRegularlyVarying_immigScalePsi himm).tendsto_div hc).comp hg).eventually
      (eventually_gt_nhds (half_lt_self hcα))] with t ht hgt hfg hfh hfc
  have hgp := (div_pos one_pos hc).trans hgt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (zero_le_one.trans
    (one_le_invScaleW hoff (mul_nonneg hμ.le ht))) hgp.le)]
  refine ((div_lt_iff₀ hgp).mpr (lt_of_not_ge fun hge ↦ absurd (monotoneOn_immigScalePsi himm
    (mul_comm _ c ▸ ((div_lt_iff₀ hc).mp hgt).le) (one_le_invScaleW hoff (mul_nonneg hμ.le ht))
    hge) (not_le.mpr ((div_lt_div_iff_of_pos_right hfg).mp (hfh.trans
      (by simpa using hfc)))))).trans_le ((min_le_left _ _).trans (half_lt_self hε).le)

section
include hrate
/-- Asymptotic limit $I(t; \mathrm{e}^{-\lambda / \overleftarrow{\Psi}(\rho t)}) \to
\lambda^\alpha$ in the heavy-tail immigrant regime ($t q(t) \to \infty$). -/
theorem tendsto_mbpnpiExponentI_regime_i
    (htq : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop atTop)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t
        (Real.exp (-lam / invImmigScalePsi ν_I (ρ * t)))) atTop (𝓝 (lam ^ α)) := by
  have : IsProbabilityMeasure ν_I := himm.1; rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [himm.2.1.1.ne', branchingPgf_one_right]
  let w t := invImmigScalePsi ν_I (ρ * t); let s t := Real.exp (-lam / w t)
  have hw : Tendsto w atTop atTop :=
    (tendsto_invImmigScalePsi_atTop himm).comp (tendsto_id.const_mul_atTop hrate.1)
  have hsm : ∀ᶠ t in atTop, s t ∈ Ico (0 : ℝ) 1 := (hw.eventually (eventually_gt_atTop 0)).mono
    fun _ h ↦ ⟨(Real.exp_pos _).le,
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam_pos) h)⟩
  have h1sd := (tendsto_exp_scale_ratios hw hlam_pos).2
  have h1st : Tendsto (fun t ↦ 1 / (1 - s t)) atTop atTop := (Tendsto.pos_mul_atTop
    (inv_pos.mpr hlam_pos) h1sd hw).congr'
    ((hw.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ div_mul_cancel₀ _ h.ne')
  have hVt : Tendsto (fun t ↦ scaleV ν_ξ (1 / (1 - s t))) atTop atTop :=
    (tendsto_scaleV_atTop hoff).comp h1st
  have hμV : Tendsto (fun t ↦ μ * t / scaleV ν_ξ (1 / (1 - s t))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; let c := (ε / 2) ^ γ⁻¹; have hc : 0 < c := by positivity
    have hlt : c ^ γ < ε := by
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hoff.2.1.1.ne', Real.rpow_one]; linarith
    have hWc : Tendsto (fun t ↦ invScaleW ν_ξ (μ * t) / (1 / (1 - s t))) atTop (𝓝 0) := by
      simpa only [zero_div] using ((tendsto_invScaleW_div_invImmigScalePsi_zero hμ hoff himm
        hrate.1 htq).div h1sd (inv_ne_zero hlam_pos.ne')).congr'
        ((hw.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ div_div_div_cancel_right₀ h.ne' _ _)
    filter_upwards [eventually_ge_atTop 0, h1st.eventually (isRegularlyVarying_scaleV hoff).1,
      h1st.eventually (eventually_gt_atTop 0), hWc.eventually (eventually_le_nhds hc),
      (((isRegularlyVarying_scaleV hoff).tendsto_div hc).comp h1st).eventually
        (eventually_lt_nhds hlt)] with t ht hVp h1s hle hl
    have hWle := one_le_invScaleW hoff (mul_nonneg hμ.le ht); have hle' := (div_le_iff₀ h1s).mp hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hμ.le ht) hVp.le)]
    exact (scaleV_invScaleW hoff (mul_nonneg hμ.le ht) ▸ div_le_div_of_nonneg_right
      ((strictMonoOn_scaleV hoff).monotoneOn hWle (hWle.trans hle') hle') hVp.le).trans_lt
      (by simpa using hl)
  have hWa : Tendsto (fun t ↦ invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s t))) /
      (1 / (1 - s t))) atTop (𝓝 1) := by
    have h1p : Tendsto (fun t ↦ (μ * t + scaleV ν_ξ (1 / (1 - s t))) /
        scaleV ν_ξ (1 / (1 - s t))) atTop (𝓝 1) := by
      simpa only [zero_add] using (hμV.add_const (1 : ℝ)).congr'
        ((hVt.eventually (eventually_gt_atTop 0)).mono fun _ hv ↦ by rw [add_div, div_self hv.ne'])
    simpa only [Real.one_rpow] using (tendsto_comp_div_of_monotoneOn_rv
      (strictMonoOn_invScaleW hoff).monotoneOn (isRegularlyVarying_invScaleW hoff) hVt zero_lt_one
      h1p).congr' ((h1st.eventually (eventually_ge_atTop 1)).mono fun _ h ↦ by
        rw [invScaleW_scaleV hoff h])
  have hq (u : ℝ → ℝ) (hu : ∀ᶠ t in atTop, 0 ≤ u t)
      (hdiv : Tendsto (fun t ↦ invScaleW ν_ξ (μ * u t + scaleV ν_ξ (1 / (1 - s t))) / w t)
        atTop (𝓝 lam⁻¹)) :
      Tendsto (fun t ↦ ρ * t * survivalTailQ μ ν_ξ ν_I (u t) (s t)) atTop (𝓝 (lam ^ α)) := by
    simpa only [one_mul, Real.inv_rpow hlam_pos.le, inv_inv] using (((tendsto_immigScalePsi_inv_div
      himm hrate.1).mul (tendsto_comp_div_of_monotoneOn_rv (monotoneOn_immigScalePsi himm)
      (isRegularlyVarying_immigScalePsi himm) hw (inv_pos.mpr hlam_pos) hdiv)).inv₀
      (mul_ne_zero one_ne_zero (Real.rpow_pos_of_pos (inv_pos.mpr hlam_pos) α).ne')).congr' (by
        filter_upwards [hsm, eventually_gt_atTop 0, hu, hw.eventually (eventually_ge_atTop 1),
          h1st.eventually (eventually_ge_atTop 1)] with t hst ht0 hut hw1 h1s
        have hΨw := (immigScalePsi_pos himm hw1).ne'
        dsimp only [w] at *; rw [survivalTailQ_eq_inv_immigScalePsi hμ hoff himm hut hst]
        field_simp [(mul_pos hrate.1 ht0).ne', hΨw, (immigScalePsi_pos himm (one_le_invScaleW hoff
          (add_nonneg (mul_nonneg hμ.le hut) (scaleV_nonneg hoff h1s)))).ne'])
  have hq0 := hq (fun _ ↦ 0) (Eventually.of_forall fun _ ↦ le_rfl) (h1sd.congr'
    ((h1st.eventually (eventually_ge_atTop 1)).mono fun _ h ↦ by
      dsimp; rw [mul_zero, zero_add, invScaleW_scaleV hoff h]))
  have hqt := hq (fun t ↦ t) (eventually_ge_atTop 0) (by
    simpa only [one_mul] using (hWa.mul h1sd).congr'
      ((h1st.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ div_mul_div_cancel₀ h.ne'))
  refine tendsto_mbpnpiExponentI_of_sandwich hμ hoff himm hrate
    (hsm.mono fun _ h ↦ ⟨h.1, h.2.le⟩) fun ε hε ↦ ?_
  obtain ⟨δ, ⟨hδ, hδh⟩, hlo, hhi⟩ := exists_pm_bounds (lam ^ α) hε
  refine ⟨δ, ⟨hδ, hδh⟩, fun T hT ↦ ?_⟩
  have hmul (f : ℝ → ℝ) (c : ℝ) (hf : Tendsto (fun t ↦ ρ * t * f t) atTop (𝓝 (lam ^ α))) :
      Tendsto (fun t ↦ (ρ * c) * ((t - T) * f t)) atTop (𝓝 (c * lam ^ α)) := by
    simpa only [sub_zero, mul_one] using ((((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := T)).div_atTop tendsto_id)).const_mul c).mul hf).congr'
      ((eventually_gt_atTop 0).mono fun _ ht ↦ by dsimp; field_simp [hrate.1.ne', ht.ne'])
  have hJ := ((eventually_ge_atTop T).and hsm).mono fun t ⟨htT, hst⟩ ↦ by
    have hq' := intervalIntegrable_survivalTailQ hμ ν_I hoff (sub_nonneg.mpr htT) ⟨hst.1, hst.2.le⟩
    have hIc (c : ℝ) : ∫ _ in (0 : ℝ)..(t - T), c = (t - T) * c := by simp
    exact And.intro ((hIc (survivalTailQ μ ν_ξ ν_I t (s t))).symm.trans_le <|
        intervalIntegral.integral_mono_on (sub_nonneg.mpr htT) intervalIntegrable_const hq' fun u
          hu ↦ antitoneOn_survivalTailQ_left hμ hoff hst.1 hst.2.le hu.1 (hT.trans htT)
            (hu.2.trans (sub_le_self t hT))) ((intervalIntegral.integral_mono_on
        (sub_nonneg.mpr htT) hq' intervalIntegrable_const fun u hu ↦
          antitoneOn_survivalTailQ_left hμ hoff hst.1 hst.2.le le_rfl hu.1 hu.1).trans_eq
        (hIc (survivalTailQ μ ν_ξ ν_I 0 (s t))))
  exact ⟨(hJ.and ((hmul _ (1 - δ) hqt).eventually (eventually_gt_nhds hlo))).mono fun _ ⟨hj, h⟩ ↦
      h.trans_le (mul_le_mul_of_nonneg_left hj.1 (by nlinarith [hrate.1, hδ])),
    (hJ.and ((hmul _ (1 + δ) hq0).eventually (eventually_lt_nhds hhi))).mono fun _ ⟨hj, h⟩ ↦
      (mul_le_mul_of_nonneg_left hj.2 (by nlinarith [hrate.1, hδ])).trans_lt h⟩

/-- Laplace transform convergence in the heavy-tail immigrant regime (`\label{thm4.6}`(i)). -/
theorem tendsto_laplace_regime_i
    (htq : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop atTop)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ TauCeti.laplaceTransform
        (normalizedProcessLaw P Y (fun u ↦ invImmigScalePsi ν_I (ρ * u)) t) lam)
      atTop (𝓝 (Real.exp (-(lam ^ α)))) :=
  tendsto_laplace_of_tendsto_mbpnpiExponentI hμ hoff himm hrate hY hlam
    ((eventually_gt_atTop 0).mono fun _ ht ↦
      ⟨ht.le, zero_lt_one.trans_le (one_le_invImmigScalePsi himm (mul_pos hrate.1 ht))⟩)
    (tendsto_mbpnpiExponentI_regime_i hμ hoff himm hrate htq hlam)

/-- Weak convergence in the heavy-tail immigrant regime (`\label{thm4.6}`(i)) to
`stableProbMeasureAlpha`. -/
theorem tendsto_law_regime_i (htq : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop atTop)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) :
    Tendsto (clampedNormalizedProbMeasure P Y (fun u ↦ invImmigScalePsi ν_I (ρ * u)) hY)
      atTop (𝓝 (stableProbMeasureAlpha himm.2.1.1 himm.2.1.2)) :=
  tendsto_clampedNormalizedProbMeasure _ hY _ fun lam hlam ↦ by
    rw [coe_stableProbMeasureAlpha, laplaceTransform_stableLawAlpha himm.2.1.1 himm.2.1.2 hlam]
    exact tendsto_laplace_regime_i hμ hoff himm hrate htq hY hlam
end
end

/-- Tail asymptotics $1 - D_\alpha(x) \sim x^{-\alpha} / \Gamma(1 - \alpha)$ for the positive
$\alpha$-stable limit law when $\alpha < 1$ (`\label{thm4.6}`(i)). -/
theorem isEquivalent_tail_regime_i {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hα1 : α < 1) :
    (fun x : ℝ ↦ (stableLawAlpha α).real (Ioi x.toNNReal)) ~[atTop]
      (fun x ↦ x ^ (-α) / Real.Gamma (1 - α)) := isEquivalent_tail_stableLawAlpha himm.2.1.1 hα1

/-! ### 3. Critical Boundary Regime ($t q(t) \to C \in (0, \infty)$, `\label{thm4.6}`(ii)) -/

private lemma intervalIntegrable_inv_affine {μ C b y : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hy : 0 < y) :
    IntervalIntegrable (fun u ↦ (μ * C) / (μ * u + y)) volume 0 b :=
  ContinuousOn.intervalIntegrable_of_Icc hb (continuousOn_const.div ((continuousOn_const.mul
    continuousOn_id).add continuousOn_const) fun _ hu ↦
      (add_pos_of_nonneg_of_pos (mul_nonneg hμ.le hu.1) hy).ne')
private lemma integral_inv_affine {μ C b y : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hy : 0 < y) :
    ∫ u in (0 : ℝ)..b, (μ * C) / (μ * u + y) = C * Real.log (1 + μ * b / y) := by
  have hd u (hu : u ∈ uIcc (0 : ℝ) b) : HasDerivAt (fun x ↦ C * Real.log (μ * x + y))
      ((μ * C) / (μ * u + y)) u := by
    have hp := add_pos_of_nonneg_of_pos (mul_nonneg hμ.le (uIcc_of_le hb ▸ hu).1) hy
    convert (((hasDerivAt_id u).const_mul μ).add_const y |>.log hp.ne').const_mul C
      using 1 <;> [simp only [id_eq]; (dsimp only [id_eq]; ring)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_inv_affine hμ hb hy),
    mul_zero, zero_add, ← mul_sub, ← Real.log_div (add_pos_of_nonneg_of_pos (mul_nonneg hμ.le hb)
      hy).ne' hy.ne']; congr 2; rw [add_div, div_self hy.ne']; ring

/-- The $\mu^{1/\gamma}$-scaled limit measure on $\mathbb{R}_{\ge 0}$ for literal-$W(t)$
normalization in the critical boundary regime, with Laplace transform
$(1 + \mu \lambda^\gamma)^{-c}$. -/
noncomputable def gammaDomainScaledLaw (μ γ c : ℝ) : Measure ℝ≥0 :=
  (gammaDomainLaw γ c).map (fun x : ℝ≥0 ↦ (μ ^ (1 / γ)).toNNReal * x)

/-- Definitional unfolding of `gammaDomainScaledLaw`. -/
lemma gammaDomainScaledLaw_def (μ γ c : ℝ) : gammaDomainScaledLaw μ γ c =
    (gammaDomainLaw γ c).map (fun x : ℝ≥0 ↦ (μ ^ (1 / γ)).toNNReal * x) := rfl

/-- `gammaDomainScaledLaw` is a probability measure for `γ ∈ (0, 1]` and `c ≥ 0`. -/
lemma isProbabilityMeasure_gammaDomainScaledLaw (μ : ℝ) {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc : 0 ≤ c) : IsProbabilityMeasure (gammaDomainScaledLaw μ γ c) :=
  have := isProbabilityMeasure_gammaDomainLaw hγ0 hγ1 hc
  (Measure.isProbabilityMeasure_map_iff (continuous_const_mul _).measurable.aemeasurable).mpr
    inferInstance

/-- Laplace transform of `gammaDomainScaledLaw μ γ c` at `lam ≥ 0`. -/
lemma laplaceTransform_gammaDomainScaledLaw {μ γ c lam : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hc : 0 ≤ c) (hlam : 0 ≤ lam) :
    TauCeti.laplaceTransform (gammaDomainScaledLaw μ γ c) lam = (1 + μ * lam ^ γ) ^ (-c) := by
  rw [gammaDomainScaledLaw_def, TauCeti.laplaceTransform_map_const_mul,
    laplaceTransform_gammaDomainLaw hγ0 hγ1 hc (mul_nonneg (NNReal.coe_nonneg _) hlam),
    Real.coe_toNNReal _ (Real.rpow_nonneg hμ.le _), Real.mul_rpow (Real.rpow_nonneg hμ.le _) hlam,
    ← Real.rpow_mul hμ.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ γ α ρ C : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ} {Y : ℝ → Ω → ℕ}
  (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
  (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
include hμ hoff himm
/-- Index identity $\alpha = \gamma$ in Regime (ii) ($t q(t) \to C \in (0, \infty)$). -/
theorem regime_ii_alpha_eq_gamma (hC : 0 < C)
    (htqC : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 C)) : α = γ := by
  have hrv : Asymptotics.IsRegularlyVarying (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t)
      (1 + -(α / γ)) :=
    ((Asymptotics.isRegularlyVarying_rpow 1).mul (isRegularlyVarying_zeroSurvivalTailQ hμ hoff
      himm)).congr ((eventually_gt_atTop 0).mono fun _ _ ↦ by dsimp only; rw [Real.rpow_one])
  exact (div_eq_one_iff_eq hoff.2.1.1.ne').mp (by
    linarith only [hrv.index_unique (Asymptotics.isRegularlyVarying_zero_iff.mpr
      (Asymptotics.IsSlowlyVarying.of_tendsto_nhds hC htqC))])

private lemma tendsto_integral_survivalTailQ_regime_ii {T a : ℝ} (hC : 0 < C)
    (htqC : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 C)) (ha : 0 < a) :
    Tendsto (fun t ↦ ∫ u in (0 : ℝ)..(t - T), survivalTailQ μ ν_ξ ν_I u
      (1 - a / invScaleW ν_ξ (μ * t))) atTop (𝓝 (C * Real.log (1 + a ^ γ))) := by
  have : IsProbabilityMeasure ν_I := himm.1; let G z := immigScalePsi ν_I (invScaleW ν_ξ z)
  have hGd : Tendsto (fun z ↦ z / G z) atTop (𝓝 (μ * C)) :=
    ((htqC.comp (tendsto_id.atTop_div_const hμ)).const_mul μ).congr'
      ((eventually_gt_atTop 0).mono fun z hz ↦ by
        dsimp only [Function.comp_apply, id_eq, G]; rw [zeroSurvivalTailQ_eq_inv_immigScalePsi hμ
          hoff himm (div_pos hz hμ).le, mul_div_cancel₀ z hμ.ne']; field_simp [hμ.ne'])
  have hWμ : Tendsto (fun t ↦ invScaleW ν_ξ (μ * t)) atTop atTop :=
    (tendsto_invScaleW_atTop hoff).comp (tendsto_id.const_mul_atTop hμ)
  let ya t := scaleV ν_ξ (invScaleW ν_ξ (μ * t) / a)
  have hy : Tendsto ya atTop atTop := (tendsto_scaleV_atTop hoff).comp (hWμ.atTop_div_const ha)
  have hyd : Tendsto (fun t ↦ ya t / (μ * t)) atTop (𝓝 (a ^ (-γ))) := by
    simpa only [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le] using
      (((isRegularlyVarying_scaleV hoff).tendsto_div (inv_pos.mpr ha)).comp hWμ).congr'
      ((eventually_gt_atTop 0).mono fun _ ht ↦ by
        dsimp only [Function.comp_apply, ya]; rw [inv_mul_eq_div, div_eq_mul_inv (invScaleW ν_ξ _),
          scaleV_invScaleW hoff (mul_pos hμ ht).le])
  have harg : Tendsto (fun t ↦ 1 + μ * (t - T) / ya t) atTop (𝓝 (1 + a ^ γ)) := by
    simpa only [sub_zero, one_div, Real.rpow_neg ha.le, inv_inv] using ((((tendsto_const_nhds
      (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := T)).div_atTop tendsto_id)).div hyd
      (Real.rpow_pos_of_pos ha (-γ)).ne').const_add (1 : ℝ)).congr' ((eventually_gt_atTop 0).mono
      fun _ ht ↦ by dsimp only [id_eq, Pi.div_apply]; field_simp [hμ.ne', ht.ne'])
  have hlog : Tendsto (fun t ↦ C * Real.log (1 + μ * (t - T) / ya t)) atTop
      (𝓝 (C * Real.log (1 + a ^ γ))) :=
    ((Real.continuousAt_log (by positivity : 1 + a ^ γ ≠ 0)).tendsto.comp harg).const_mul C
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, ⟨hη, _⟩, hη₁, hη₂⟩ := exists_pm_bounds (C * Real.log (1 + a ^ γ)) hε
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp <|
    hGd.eventually (Metric.ball_mem_nhds (μ * C) (mul_pos (mul_pos hμ hC) hη))
  filter_upwards [eventually_ge_atTop (max 1 T), hWμ.eventually (eventually_gt_atTop (max a 1)),
    hy.eventually (eventually_ge_atTop (max 1 Z₀)), (hlog.const_mul (1 - η)).eventually
      (eventually_gt_nhds hη₁), (hlog.const_mul (1 + η)).eventually (eventually_lt_nhds hη₂)]
    with t ht hWg hy_ hlo hhi; have hTt0 := sub_nonneg.mpr ((le_max_right 1 T).trans ht)
  have hyp := zero_lt_one.trans_le ((le_max_left 1 Z₀).trans hy_)
  have hWa : a < invScaleW ν_ξ (μ * t) := (le_max_left a 1).trans_lt hWg
  have hst : 1 - a / invScaleW ν_ξ (μ * t) ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr
    ((div_le_one (ha.trans hWa)).mpr hWa.le), sub_lt_self 1 (div_pos ha (ha.trans hWa))⟩
  have hGb u (hu : u ∈ Icc (0 : ℝ) (t - T)) : (1 - η) * ((μ * C) / (μ * u + ya t)) ≤
      survivalTailQ μ ν_ξ ν_I u (1 - a / invScaleW ν_ξ (μ * t)) ∧
      survivalTailQ μ ν_ξ ν_I u (1 - a / invScaleW ν_ξ (μ * t)) ≤
      (1 + η) * ((μ * C) / (μ * u + ya t)) := by
    have hz := add_pos_of_nonneg_of_pos (mul_nonneg hμ.le hu.1) hyp
    have hd := abs_lt.mp (Real.dist_eq _ _ ▸ hZ₀ _ (((le_max_right 1 Z₀).trans hy_).trans
      (le_add_of_nonneg_left (mul_nonneg hμ.le hu.1))))
    rw [survivalTailQ_eq_inv_immigScalePsi hμ hoff himm hu.1 hst, sub_sub_cancel, one_div_div,
      show 1 / G (μ * u + ya t) = ((μ * u + ya t) / G (μ * u + ya t)) / (μ * u + ya t) by
        field_simp [hz.ne'], ← mul_div_assoc, ← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (by linarith only [hd.1]) hz.le,
      div_le_div_of_nonneg_right (by linarith only [hd.2]) hz.le⟩
  have hii := intervalIntegrable_inv_affine (C := C) hμ hTt0 hyp
  have hiq := intervalIntegrable_survivalTailQ hμ ν_I hoff hTt0 ⟨hst.1, hst.2.le⟩
  have hI₁ := (intervalIntegral.integral_const_mul _ _).symm.trans_le <|
    intervalIntegral.integral_mono_on hTt0 (hii.const_mul (1 - η)) hiq fun u h ↦ (hGb u h).1
  have hI₂ := (intervalIntegral.integral_mono_on hTt0 hiq (hii.const_mul (1 + η)) fun u h ↦
    (hGb u h).2).trans_eq (intervalIntegral.integral_const_mul _ _)
  rw [integral_inv_affine hμ hTt0 hyp] at hI₁ hI₂; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlo, hI₁], by linarith only [hhi, hI₂]⟩

section
include hrate
/-- Exponent limit $I(t; \mathrm{e}^{-\lambda/W(\mu t)}) \to C\rho\log(1+\lambda^\gamma)$. -/
theorem tendsto_mbpnpiExponentI_regime_ii (hC : 0 < C)
    (htqC : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 C))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t (Real.exp (-lam / invScaleW ν_ξ (μ * t))))
      atTop (𝓝 (C * ρ * Real.log (1 + lam ^ γ))) := by
  have : IsProbabilityMeasure ν_I := himm.1; rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [hoff.2.1.1.ne', branchingPgf_one_right]
  let w t := invScaleW ν_ξ (μ * t); let s t := Real.exp (-lam / w t)
  have hw : Tendsto w atTop atTop :=
    (tendsto_invScaleW_atTop hoff).comp (tendsto_id.const_mul_atTop hμ)
  have hsm : ∀ᶠ t in atTop, s t ∈ Icc (0 : ℝ) 1 := (hw.eventually (eventually_gt_atTop 0)).mono
    fun _ h ↦ exp_neg_div_mem_Icc hlam h
  refine tendsto_mbpnpiExponentI_of_sandwich hμ hoff himm hrate hsm fun ε hε ↦ ?_
  have hc : ContinuousAt (fun c : ℝ ↦ ρ * c * (C * Real.log (1 + (lam * c) ^ γ))) 1 :=
    (continuous_const.mul continuous_id).continuousAt.mul (continuousAt_const.mul (ContinuousAt.log
      (continuousAt_const.add ((continuous_const.mul continuous_id).continuousAt.rpow_const
        (Or.inl (mul_ne_zero hlam_pos.ne' one_ne_zero))))
      (add_pos zero_lt_one (Real.rpow_pos_of_pos (mul_pos hlam_pos one_pos) γ)).ne'))
  obtain ⟨δ, ⟨hδ, hδh⟩, hb, ht_⟩ := exists_nhds_one_pm hc (C * ρ * Real.log (1 + lam ^ γ))
    (by simp only [mul_one]; ring) hε
  have h1δ : 0 < 1 - δ := by linarith only [hδh]
  refine ⟨δ, ⟨hδ, hδh⟩, fun T _ ↦ ?_⟩
  let J x t := ∫ u in (0 : ℝ)..(t - T), survivalTailQ μ ν_ξ ν_I u x
  have hJ c (hc : 0 < c) := (tendsto_integral_survivalTailQ_regime_ii (T := T)
    hμ hoff himm hC htqC (mul_pos hlam_pos hc)).const_mul (ρ * c)
  have hEv : ∀ᶠ t in atTop, J (1 - lam * (1 - δ) / w t) t ≤ J (s t) t ∧
      J (s t) t ≤ J (1 - lam * (1 + δ) / w t) t := by
    filter_upwards [eventually_ge_atTop T, hw.eventually (eventually_gt_atTop (lam * (1 + δ))),
      (tendsto_exp_scale_ratios hw hlam_pos).1.eventually (Icc_mem_nhds
        (by linarith only [hδ] : 1 - δ < 1) (by linarith only [hδ] : 1 < 1 + δ)), hsm]
      with t hTt hWg h1s hst
    have hWp : 0 < w t := (mul_pos hlam_pos (by linarith only [hδ])).trans hWg
    have h_lo := (le_div_iff₀ hWp).mpr ((div_le_iff₀ hlam_pos).mp h1s.2)
    have h_hi := (div_le_iff₀ hWp).mpr ((le_div_iff₀ hlam_pos).mp h1s.1)
    rw [mul_comm (1 + δ) lam] at h_lo; rw [mul_comm (1 - δ) lam] at h_hi
    have hsp {c : ℝ} (hc0 : 0 < c) (hcw : c ≤ w t) : 1 - c / w t ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one hWp).mpr hcw), (sub_lt_self 1 (div_pos hc0 hWp)).le⟩
    have hm {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Icc (0 : ℝ) 1) (h₂ : s₂ ∈ Icc (0 : ℝ) 1) (hle : s₁ ≤ s₂) :
        J s₂ t ≤ J s₁ t := intervalIntegral.integral_mono_on (sub_nonneg.mpr hTt)
      (intervalIntegrable_survivalTailQ hμ ν_I hoff (sub_nonneg.mpr hTt) h₂)
      (intervalIntegrable_survivalTailQ hμ ν_I hoff (sub_nonneg.mpr hTt) h₁) fun u hu ↦
        antitoneOn_survivalTailQ_right hμ hoff hu.1 h₁ h₂ hle
    exact ⟨hm hst (hsp (mul_pos hlam_pos h1δ) (by nlinarith)) (by linarith only [h_hi]),
      hm (hsp (mul_pos hlam_pos (by linarith)) hWg.le) hst (by linarith only [h_lo])⟩
  exact ⟨(hEv.and ((hJ (1 - δ) h1δ).eventually (eventually_gt_nhds hb))).mono fun _ ⟨hs, h⟩ ↦
      h.trans_le (mul_le_mul_of_nonneg_left hs.1 (mul_nonneg hrate.1.le h1δ.le)),
    (hEv.and ((hJ (1 + δ) (by linarith)).eventually (eventually_lt_nhds ht_))).mono fun _ ⟨hs, h⟩ ↦
      (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hrate.1.le (by linarith))).trans_lt h⟩

/-- Laplace transform convergence in the critical boundary regime (`\label{thm4.6}`(ii)) under
$W(\mu t)$. -/
theorem tendsto_laplace_regime_ii (hC : 0 < C)
    (htqC : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 C))
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ TauCeti.laplaceTransform
        (normalizedProcessLaw P Y (fun u ↦ invScaleW ν_ξ (μ * u)) t) lam)
      atTop (𝓝 ((1 + lam ^ γ) ^ (-(C * ρ)))) :=
  exp_neg_mul_log (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hlam γ)) ▸
    tendsto_laplace_of_tendsto_mbpnpiExponentI hμ hoff himm hrate hY hlam
      ((eventually_ge_atTop 0).mono fun _ ht ↦
        ⟨ht, zero_lt_one.trans_le (one_le_invScaleW hoff (mul_nonneg hμ.le ht))⟩)
      (tendsto_mbpnpiExponentI_regime_ii hμ hoff himm hrate hC htqC hlam)

/-- Weak convergence in the critical boundary regime (`\label{thm4.6}`(ii)) under $W(\mu t)$ to
`gammaDomainProbMeasure`. -/
theorem tendsto_law_regime_ii (hC : 0 < C)
    (htqC : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 C))
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) :
    Tendsto (clampedNormalizedProbMeasure P Y (fun u ↦ invScaleW ν_ξ (μ * u)) hY)
      atTop (𝓝 (gammaDomainProbMeasure hoff.2.1.1 hoff.2.1.2 (mul_pos hC hrate.1).le)) :=
  tendsto_clampedNormalizedProbMeasure _ hY _ fun lam hlam ↦ by
    rw [coe_gammaDomainProbMeasure,
      laplaceTransform_gammaDomainLaw hoff.2.1.1 hoff.2.1.2 (mul_pos hC hrate.1).le hlam]
    exact tendsto_laplace_regime_ii hμ hoff himm hrate hC htqC hY hlam

/-- Exponent integral convergence in the critical boundary regime under the literal `W(t)`
normalization: $I(t; \mathrm{e}^{-\lambda / W(t)}) \to C \rho \log(1 + \mu \lambda^\gamma)$. -/
theorem tendsto_mbpnpiExponentI_regime_ii_literalW (hC : 0 < C)
    (htqC : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 C))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t (Real.exp (-lam / invScaleW ν_ξ t)))
      atTop (𝓝 (C * ρ * Real.log (1 + μ * lam ^ γ))) := by
  have : IsProbabilityMeasure ν_I := himm.1; rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [hoff.2.1.1.ne', branchingPgf_one_right]
  let κ := μ ^ (1 / γ); have hκ : 0 < κ := Real.rpow_pos_of_pos hμ _
  have hκp : κ ^ γ = μ := by
    rw [← Real.rpow_mul hμ.le, one_div_mul_cancel hoff.2.1.1.ne', Real.rpow_one]
  rw [Metric.tendsto_nhds]; intro ε hε
  have hc : ContinuousAt (fun c : ℝ ↦ C * ρ * Real.log (1 + (c * lam * κ) ^ γ)) 1 :=
    continuousAt_const.mul (ContinuousAt.log (continuousAt_const.add (((continuous_id.mul
      continuous_const).mul continuous_const).continuousAt.rpow_const
        (Or.inl (mul_ne_zero (mul_ne_zero one_ne_zero hlam_pos.ne') hκ.ne'))))
      (add_pos zero_lt_one (Real.rpow_pos_of_pos (mul_pos (mul_pos one_pos hlam_pos) hκ) γ)).ne')
  obtain ⟨δ, ⟨hδ, hδh⟩, hlo, hhi⟩ := exists_nhds_one_pm hc (C * ρ * Real.log (1 + μ * lam ^ γ))
    (by rw [one_mul, Real.mul_rpow hlam_pos.le hκ.le, hκp, mul_comm (lam ^ γ) μ]) hε
  have ⟨h1δ, h1p⟩ : 0 < 1 - δ ∧ 0 ≤ 1 + δ := ⟨by linarith only [hδh], by linarith only [hδ]⟩
  have hI c (hc : 0 ≤ c) := tendsto_mbpnpiExponentI_regime_ii hμ hoff himm hrate hC htqC
    (lam := c * lam * κ) (mul_nonneg (mul_nonneg hc hlam_pos.le) hκ.le)
  filter_upwards [eventually_ge_atTop 0, ((isRegularlyVarying_invScaleW hoff).tendsto_div
    hμ).eventually (Icc_mem_nhds (by nlinarith : (1 - δ) * κ < κ) (by nlinarith : κ < (1 + δ) * κ)),
    (hI (1 - δ) h1δ.le).eventually (eventually_gt_nhds hlo),
    (hI (1 + δ) h1p).eventually (eventually_lt_nhds hhi)] with t ht0 hrat h₁ h₂
  have hWp := zero_lt_one.trans_le (one_le_invScaleW hoff ht0)
  have hWμ := zero_lt_one.trans_le (one_le_invScaleW hoff (mul_nonneg hμ.le ht0))
  have ha : AntitoneOn (mbpnpiExponentI μ ν_ξ ν_I r t) (Icc 0 1) := fun _ hs₁ _ hs₂ hs12 ↦
    intervalIntegral.integral_mono_on ht0
      (intervalIntegrable_rate_mul_survivalTailQ hμ hoff hrate le_rfl ht0 le_rfl hs₂)
      (intervalIntegrable_rate_mul_survivalTailQ hμ hoff hrate le_rfl ht0 le_rfl hs₁) fun u hu ↦
      mul_le_mul_of_nonneg_left (antitoneOn_survivalTailQ_right hμ hoff hu.1 hs₁ hs₂ hs12)
        (hrate.2.2.1 (t - u) (sub_nonneg.mpr hu.2))
  have hlo' := ha (exp_neg_div_mem_Icc hlam hWp) (exp_neg_div_mem_Icc
    (mul_nonneg (mul_nonneg h1δ.le hlam_pos.le) hκ.le) hWμ) (Real.exp_le_exp.mpr <| by
      rw [div_le_div_iff₀ hWp hWμ]; nlinarith [hlam_pos, (le_div_iff₀ hWp).mp hrat.1])
  have hhi' := ha (exp_neg_div_mem_Icc (mul_nonneg (mul_nonneg h1p hlam_pos.le) hκ.le) hWμ)
    (exp_neg_div_mem_Icc hlam hWp) (Real.exp_le_exp.mpr <| by
      rw [div_le_div_iff₀ hWμ hWp]; nlinarith [hlam_pos, (div_le_iff₀ hWp).mp hrat.2])
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [h₁, hlo'], by linarith only [h₂, hhi']⟩

/-- Laplace transform convergence in the critical boundary regime (`\label{thm4.6}`(ii)) under
literal $W(t)$ normalization: $\mathbf{E}[\mathrm{e}^{-\lambda Y(t)/W(t)}] \to
(1+\mu\lambda^\gamma)^{-C\rho}$. -/
theorem tendsto_laplace_regime_ii_literalW (hC : 0 < C)
    (htqC : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 C))
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ TauCeti.laplaceTransform (normalizedProcessLaw P Y (invScaleW ν_ξ) t) lam)
      atTop (𝓝 ((1 + μ * lam ^ γ) ^ (-(C * ρ)))) :=
  exp_neg_mul_log (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hμ.le
    (Real.rpow_nonneg hlam γ))) ▸ tendsto_laplace_of_tendsto_mbpnpiExponentI hμ hoff himm hrate hY
      hlam ((eventually_ge_atTop 0).mono fun _ ht ↦
        ⟨ht, zero_lt_one.trans_le (one_le_invScaleW hoff ht)⟩)
      (tendsto_mbpnpiExponentI_regime_ii_literalW hμ hoff himm hrate hC htqC hlam)

/-- Weak convergence in the critical boundary regime (`\label{thm4.6}`(ii)) under literal $W(t)$
normalization to `(gammaDomainLaw γ (C * ρ)).map ((μ ^ (1 / γ)).toNNReal * ·)`. -/
theorem tendsto_law_regime_ii_literalW (hC : 0 < C)
    (htqC : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 C))
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) :
    Tendsto (clampedNormalizedProbMeasure P Y (invScaleW ν_ξ) hY) atTop
      (𝓝 ⟨gammaDomainScaledLaw μ γ (C * ρ), isProbabilityMeasure_gammaDomainScaledLaw μ
        hoff.2.1.1 hoff.2.1.2 (mul_pos hC hrate.1).le⟩) :=
  tendsto_clampedNormalizedProbMeasure _ hY _ fun lam hlam ↦ by
    change Tendsto _ atTop (𝓝 (TauCeti.laplaceTransform (gammaDomainScaledLaw μ γ (C * ρ)) lam))
    rw [laplaceTransform_gammaDomainScaledLaw hμ hoff.2.1.1 hoff.2.1.2 (mul_pos hC hrate.1).le hlam]
    exact tendsto_laplace_regime_ii_literalW hμ hoff himm hrate hC htqC hY hlam
end
end

/-- Tail asymptotics for the limit law of the critical boundary regime (`\label{thm4.6}`(ii)) under
$W(\mu t)$ normalization when $\gamma \in (0, 1)$. -/
theorem isEquivalent_tail_regime_ii {ν_ξ : Measure ℕ} {γ ρ C : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (hγ1 : γ < 1) (hC : 0 < C) (hρ : 0 < ρ) :
    (fun x : ℝ ↦ (gammaDomainLaw γ (C * ρ)).real (Ioi x.toNNReal)) ~[atTop]
      (fun x ↦ (C * ρ) * x ^ (-γ) / Real.Gamma (1 - γ)) :=
  isEquivalent_tail_gammaDomainLaw hoff.2.1.1 hγ1 (mul_pos hC hρ)

/-- Tail asymptotics for the $\mu^{1/\gamma}$-rescaled limit law of the critical boundary regime
(`\label{thm4.6}`(ii)) under literal $W(t)$ normalization when $\gamma \in (0, 1)$. -/
theorem isEquivalent_tail_regime_ii_literalW {ν_ξ : Measure ℕ} {μ γ ρ C : ℝ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (hγ1 : γ < 1)
    (hC : 0 < C) (hρ : 0 < ρ) :
    (fun x : ℝ ↦ (gammaDomainScaledLaw μ γ (C * ρ)).real (Ioi x.toNNReal)) ~[atTop]
      (fun x ↦ (μ * C * ρ) * x ^ (-γ) / Real.Gamma (1 - γ)) := by
  let κ := μ ^ (1 / γ); have hκ : 0 < κ := Real.rpow_pos_of_pos hμ _
  have hκγ : κ ^ γ = μ := by
    rw [← Real.rpow_mul hμ.le, one_div_mul_cancel hoff.2.1.1.ne', Real.rpow_one]
  refine (((isEquivalent_tail_regime_ii hoff hγ1 hC hρ).comp_tendsto
    (tendsto_id.atTop_div_const hκ)).congr_left
      ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)).congr_right
      ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  · have hpre : (fun y : ℝ≥0 ↦ κ.toNNReal * y) ⁻¹' Ioi x.toNNReal = Ioi (x / κ).toNNReal := by
      ext y; simp only [mem_preimage, mem_Ioi, ← NNReal.coe_lt_coe, NNReal.coe_mul,
        Real.coe_toNNReal _ hκ.le, Real.coe_toNNReal _ hx.le,
        Real.coe_toNNReal _ (div_pos hx hκ).le, div_lt_iff₀' hκ]
    dsimp only [Function.comp_apply, id_eq]; symm
    rw [gammaDomainScaledLaw_def, Measure.real_def, Measure.map_apply
      (continuous_const_mul _).measurable measurableSet_Ioi, hpre, ← Measure.real_def]
  · dsimp only [Function.comp_apply, id_eq]
    rw [Real.div_rpow hx.le hκ.le, Real.rpow_neg hκ.le, div_inv_eq_mul, hκγ]; ring

/-! ### 4. Integrable-Tail Conditional Discrete Limit ($Q < \infty$, `\label{thm4.6}`(iii)) -/

/-- Limiting tail integral $\Delta(s) = \int_0^\infty q(u; s)\,\mathrm{d}u$. -/
noncomputable def deltaTail (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (s : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), survivalTailQ μ ν_ξ ν_I u s

/-- Definitional unfolding of `deltaTail`. -/
lemma deltaTail_def (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (s : ℝ) :
    deltaTail μ ν_ξ ν_I s = ∫ u in Ioi (0 : ℝ), survivalTailQ μ ν_ξ ν_I u s := rfl

/-- Evaluation lemma for `deltaTail`. -/
@[simp, grind =] lemma deltaTail_apply (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (s : ℝ) :
    deltaTail μ ν_ξ ν_I s = ∫ u in Ioi (0 : ℝ), survivalTailQ μ ν_ξ ν_I u s := rfl

/-- Value of `deltaTail` at $s = 0$: $\Delta(0) = \int_0^\infty q(u)\,\mathrm{d}u$. -/
lemma deltaTail_zero (μ : ℝ) (ν_ξ ν_I : Measure ℕ) :
    deltaTail μ ν_ξ ν_I 0 = ∫ u in Ioi (0 : ℝ), zeroSurvivalTailQ μ ν_ξ ν_I u := rfl

/-- Limiting conditional generating function
$H(s) = 1 - \frac{1 - \exp(-\rho \Delta(s))}{1 - \exp(-\rho \Delta(0))}$ in the integrable
regime. -/
noncomputable def condGeneratingFuncLimit (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (ρ s : ℝ) : ℝ :=
  1 - (1 - Real.exp (-(ρ * deltaTail μ ν_ξ ν_I s))) /
    (1 - Real.exp (-(ρ * deltaTail μ ν_ξ ν_I 0)))

/-- Definitional unfolding of `condGeneratingFuncLimit`. -/
lemma condGeneratingFuncLimit_def (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (ρ s : ℝ) :
    condGeneratingFuncLimit μ ν_ξ ν_I ρ s = 1 - (1 - Real.exp (-(ρ * deltaTail μ ν_ξ ν_I s))) /
      (1 - Real.exp (-(ρ * deltaTail μ ν_ξ ν_I 0))) := rfl

/-- Evaluation lemma for `condGeneratingFuncLimit`. -/
@[simp, grind =] lemma condGeneratingFuncLimit_apply (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (ρ s : ℝ) :
    condGeneratingFuncLimit μ ν_ξ ν_I ρ s = 1 - (1 - Real.exp (-(ρ * deltaTail μ ν_ξ ν_I s))) /
      (1 - Real.exp (-(ρ * deltaTail μ ν_ξ ν_I 0))) := rfl

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ} {Y : ℝ → Ω → ℕ}
  (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
  (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
include hμ hoff himm
/-- Integrability of $u \mapsto q(u; s)$ on $(0, \infty)$ for $s \in [0, 1]$ when $q \in L^1$. -/
theorem integrableOn_survivalTailQ_Ioi
    (hQint : IntegrableOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ioi 0) volume)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun u ↦ survivalTailQ μ ν_ξ ν_I u s) (Ioi 0) volume :=
  have : IsProbabilityMeasure ν_I := himm.1
  hQint.mono' (((continuousOn_survivalTailQ_left hμ hoff hs.1 hs.2).mono
    Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [Real.norm_of_nonneg (survivalTailQ_nonneg hμ hoff hu.le hs.1 hs.2)]
      exact survivalTailQ_le_zeroSurvivalTailQ hμ hoff hu.le hs.1 hs.2)

section
include hrate
/-- Convergence $I(t; s) \to \rho \Delta(s)$ for $s \in [0, 1]$ in Regime (iii). -/
theorem tendsto_mbpnpiExponentI_regime_iii
    (hQint : IntegrableOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ioi 0) volume) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t s) atTop (𝓝 (ρ * deltaTail μ ν_ξ ν_I s)) := by
  have : IsProbabilityMeasure ν_I := himm.1
  refine tendsto_mbpnpiExponentI_of_sandwich hμ hoff himm hrate (Eventually.of_forall fun _ ↦ hs)
    fun ε hε ↦ ?_
  obtain ⟨δ, ⟨hδ, hδh⟩, h_lo, h_hi⟩ := exists_pm_bounds (ρ * deltaTail μ ν_ξ ν_I s) hε
  have hL T c : Tendsto (fun t ↦ ρ * c * ∫ u in (0 : ℝ)..(t - T), survivalTailQ μ ν_ξ ν_I u s)
      atTop (𝓝 (c * (ρ * deltaTail μ ν_ξ ν_I s))) := by
    simpa only [← mul_assoc, mul_comm c ρ, Function.comp_apply, id_eq, ← sub_eq_add_neg,
      ← deltaTail_def] using ((intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_survivalTailQ_Ioi hμ hoff himm hQint hs) tendsto_id).comp
        (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_mul (ρ * c)
  exact ⟨δ, ⟨hδ, hδh⟩, fun T _ ↦ ⟨(hL T (1 - δ)).eventually (eventually_gt_nhds h_lo),
    (hL T (1 + δ)).eventually (eventually_lt_nhds h_hi)⟩⟩

/-- Exact conditional p.g.f. identity when $\mathbf{P}\{Y(t) > 0\} > 0$:
$\mathbf{E}[s^{Y(t)} \mid Y(t) > 0] = 1 - \frac{1 - \Phi(t; s)}{1 - \Phi(t; 0)}$. -/
theorem cond_pgf_pos_eq (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {t s : ℝ} (ht : 0 ≤ t)
    (hpos : P.real {ω | 0 < Y t ω} ≠ 0) (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf (Y t) (P[|{ω | 0 < Y t ω}]) s =
      1 - (1 - mbpnpiPgf μ ν_ξ ν_I r t s) / (1 - mbpnpiPgf μ ν_ξ ν_I r t 0) := by
  have hm := mbpnpiProcess_aemeasurable hY ht; let N := hm.mk (Y t)
  have hae : Y t =ᵐ[P] N := hm.ae_eq_mk; let E' := (N ⁻¹' {0})ᶜ
  have hEm : MeasurableSet E' := (hm.measurable_mk (measurableSet_singleton 0)).compl
  have hsae : {ω | 0 < Y t ω} =ᵐ[P] E' := hae.mono fun _ h ↦ by simp [E', h, Nat.pos_iff_ne_zero]
  have hPE' : P.real E' = 1 - mbpnpiPgf μ ν_ξ ν_I r t 0 :=
    measureReal_congr hsae ▸ prob_pos_eq hμ hoff himm hrate hY ht
  have hden : 1 - mbpnpiPgf μ ν_ξ ν_I r t 0 ≠ 0 := by rwa [← hPE', ← measureReal_congr hsae]
  have hcompl : ∫ ω in E'ᶜ, s ^ N ω ∂P = mbpnpiPgf μ ν_ξ ν_I r t 0 := by
    rw [setIntegral_congr_fun hEm.compl (g := fun _ ↦ (1 : ℝ)) fun ω hω ↦ by
        dsimp only; rw [show N ω = 0 by simpa [E'] using hω, pow_zero],
      setIntegral_const, smul_eq_mul, mul_one, measureReal_compl hEm, probReal_univ, hPE']; ring
  have hE' : ∫ ω in E', s ^ N ω ∂P = mbpnpiPgf μ ν_ξ ν_I r t s - mbpnpiPgf μ ν_ξ ν_I r t 0 := by
    have hfull : ∫ ω, s ^ N ω ∂P = mbpnpiPgf μ ν_ξ ν_I r t s := by
      rw [← TauCeti.Probability.pgf_def, ← congrFun (TauCeti.Probability.pgf_congr_ae hae) s]
      exact hY.pgf_eq hμ hoff himm hrate ht hs
    linarith only [integral_add_compl hEm (TauCeti.Probability.integrable_pow_of_abs_le_one
      (μ := P) hm.measurable_mk.aemeasurable (abs_le.mpr ⟨by linarith only [hs.1], hs.2⟩)),
      hfull, hcompl]
  rw [show P[|{ω | 0 < Y t ω}] = P[|E'] by rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
      measure_congr hsae, Measure.restrict_congr_set hsae],
    TauCeti.Probability.pgf_congr_ae (ProbabilityTheory.cond_absolutelyContinuous hae),
    TauCeti.Probability.pgf_def, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← Measure.real_def, hPE', hE', smul_eq_mul]; field_simp [hden]; ring

/-- Conditional discrete limit in the integrable-tail regime (`\label{thm4.6}`(iii)): when
$Q < \infty$, for every $s \in [0, 1]$, $\lim_{t \to \infty} \mathbf{E}[s^{Y(t)} \mid Y(t) > 0] =
1 - \frac{1 - \mathrm{e}^{-\rho \Delta(s)}}{1 - \mathrm{e}^{-\rho \Delta(0)}}$. -/
theorem tendsto_cond_pgf_regime_iii
    (hQint : IntegrableOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ioi 0) volume)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ TauCeti.Probability.pgf (Y t) (P[|{ω | 0 < Y t ω}]) s)
      atTop (𝓝 (condGeneratingFuncLimit μ ν_ξ ν_I ρ s)) := by
  have hΦ u (hu : u ∈ Icc (0 : ℝ) 1) := (Real.continuous_exp.tendsto _).comp
    (tendsto_mbpnpiExponentI_regime_iii hμ hoff himm hrate hQint hu).neg
  refine (tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hΦ s hs)).div
    (tendsto_const_nhds.sub (hΦ 0 ⟨le_rfl, zero_le_one⟩)) (sub_ne_zero.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hrate.1
        (integral_zeroSurvivalTailQ_pos_of_integrableOn hμ hoff himm hQint)))).ne'))).congr'
    ((eventually_ge_atTop 0).and (eventually_prob_pos_pos_of_integrableOn hμ hoff himm hrate hY
      hQint) |>.mono fun _ ⟨ht, hp⟩ ↦ (cond_pgf_pos_eq hμ hoff himm hrate hY ht hp.ne' hs).symm)
end
end

end Papers.arxiv_2501_02277
