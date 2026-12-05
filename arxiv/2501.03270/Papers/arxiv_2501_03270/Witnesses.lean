module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "Markov
   branching process with infinite variance and non-homogeneous immigration with infinite mean",
   arXiv:2501.03270, https://arxiv.org/abs/2501.03270v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedSibuya.Basic
public import Papers.arxiv_2501_03270.LimitTheoremsCritical
public import Papers.arxiv_2501_03270.NonExtinction
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.MarkovBranching.RegularVariationConvolution
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Degenerate Domain Instantiations (Anti-Vacuity Witnesses)

Constructs concrete, non-degenerate instances of `IsCriticalMBPNPI` across every parameter regime
and verifies that the canonical marked Poisson random measure
`((immigrationIntensity ...).poissonLaw, id)` jointly satisfies all hypotheses of the main
theorems in Sections 3–5 under standard Lean axioms:

- **Critical binary offspring law**: `criticalBinaryPMF = (1/2) δ₀ + (1/2) δ₂` with $\gamma = 1$,
  $L(x) \equiv 1/2$, finite variance, and $f(s) = s + \frac{1}{2}(1 - s)^2$.
- **Infinite-variance Sibuya-integrated offspring law**: `sibuyaOffspringPMF hγ` for
  $\gamma \in (0, 1]$, defined by integrating `genSibuyaMeasure 1 γ`, with PGF
  $f(s) = s + \frac{1}{\gamma + 1}(1 - s)^{\gamma + 1}$ on $[0, 1]$.
- **Sibuya immigrant batch law**: `sibuyaImmigrantPMF hα` normalized from `genSibuyaMeasure 1 α`
  for $\alpha \in (0, 1]$, with PGF $g(s) = 1 - (1 - s)^\alpha$ on $[0, 1]$.
- **Power-law arrival intensity**: $r(t) = c (t + 1)^{-\theta}$ for $c, \theta > 0$, with
  $L_R(t) = c (t / (t + 1))^\theta$.
- **Joint regime witnesses** for Theorems 4.1–4.3 and 5.1–5.5, including finite-variance /
  finite-mean boundary witnesses, $\theta = \alpha / \gamma = 1$ with finite limit $d = 1$, and
  the $\theta + \alpha / \gamma = 1$ boundary with finite limit $K = 1$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2501_03270

/-! ### 1. Concrete Offspring, Immigrant, and Intensity Components -/

/-- Exact Sibuya immigrant batch PMF on $\mathbb{N}$ of index $\alpha \in (0, 1]$, with PGF
$g(s) = 1 - (1 - s)^\alpha$ for all $s \in [0, 1]$. -/
def sibuyaImmigrantPMF {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) : PMF ℕ :=
  have _ := isProbabilityMeasure_genSibuyaMeasure (m := 1) le_rfl hα.1 (by norm_num; exact hα.2)
  (genSibuyaMeasure 1 α).toPMF

/-- The probability measure of `sibuyaImmigrantPMF hα` coincides with `genSibuyaMeasure 1 α`. -/
theorem toMeasure_sibuyaImmigrantPMF {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    (sibuyaImmigrantPMF hα).toMeasure = genSibuyaMeasure 1 α := by
  have _ := isProbabilityMeasure_genSibuyaMeasure (m := 1) le_rfl hα.1 (by norm_num; exact hα.2)
  rw [sibuyaImmigrantPMF, Measure.toPMF_toMeasure]

/-- Exact PGF $g(s) = 1 - (1 - s)^\alpha$ for `sibuyaImmigrantPMF hα` on $[0, 1]$. -/
theorem pgf_sibuyaImmigrantPMF {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (sibuyaImmigrantPMF hα).toMeasure s = 1 - (1 - s) ^ α := by
  rw [toMeasure_sibuyaImmigrantPMF]
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have h := pow_mul_pgf_id_genSibuyaMeasure (m := 1) le_rfl
    (by norm_num; exact hα.1) (by norm_num; exact hα.2) hs_abs
  simpa using h

private noncomputable def sibuyaOffspringWeights (γ : ℝ) : ℕ → ℝ
  | 0 => 1 / (γ + 1)
  | 1 => 0
  | n + 2 => genSibuyaPMF 1 γ (n + 1) / ((n : ℝ) + 2)

private lemma sibuyaOffspringWeights_nonneg {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ sibuyaOffspringWeights γ k := by
  rcases k with _ | _ | n <;> simp only [sibuyaOffspringWeights]
  · exact div_nonneg zero_le_one (by linarith [hγ.1])
  · exact le_rfl
  · exact div_nonneg (genSibuyaPMF_nonneg (m := 1) le_rfl hγ.1.le (by norm_num; exact hγ.2) _)
      (by positivity)

private lemma summable_sibuyaOffspringWeights {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) :
    Summable (sibuyaOffspringWeights γ) := by
  have hS := summable_genSibuyaPMF_mul_pow (m := 1) le_rfl hγ.1 (by norm_num; exact hγ.2)
    (u := 1) (by simp)
  rw [← summable_nat_add_iff 2]
  exact (hS.comp_injective Nat.succ_injective).of_nonneg_of_le
    (fun n ↦ sibuyaOffspringWeights_nonneg hγ (n + 2)) fun n ↦ by
      simp only [sibuyaOffspringWeights, Function.comp_apply, one_pow, mul_one]
      exact div_le_self (genSibuyaPMF_nonneg (m := 1) le_rfl hγ.1.le (by norm_num; exact hγ.2) _)
        (by norm_cast; omega)

private lemma summable_sibuyaOffspringWeights_mul_pow {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) {s : ℝ}
    (hs : |s| ≤ 1) :
    Summable (fun k : ℕ ↦ sibuyaOffspringWeights γ k * s ^ k) := by
  refine (summable_sibuyaOffspringWeights hγ).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sibuyaOffspringWeights_nonneg hγ k), abs_pow]
  exact mul_le_of_le_one_right (sibuyaOffspringWeights_nonneg hγ k)
    (pow_le_one₀ (abs_nonneg s) hs)

private lemma tsum_sibuyaOffspringWeights_mul_pow {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∑' k : ℕ, sibuyaOffspringWeights γ k * s ^ k =
      s + (1 - s) ^ (γ + 1) * (1 / (γ + 1)) := by
  let S : ℕ → ℝ → ℝ := fun N u ↦ ∑ n ∈ Finset.range N, genSibuyaPMF 1 γ n * u ^ n
  have hγ_le : γ ≤ ((1 : ℕ) : ℝ) := by norm_num; exact hγ.2
  have hγ_gt : ((1 : ℕ) : ℝ) - 1 < γ := by norm_num; exact hγ.1
  have h_dom : Tendsto (fun N : ℕ ↦ ∫ u in Ioc (0 : ℝ) s, S N u) atTop
      (𝓝 (∫ u in Ioc (0 : ℝ) s, (1 - (1 - u) ^ γ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ by fun_prop)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · refine fun N ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hs.2⟩
      have hS_nn : 0 ≤ S N u := Finset.sum_nonneg fun n _ ↦
        mul_nonneg (genSibuyaPMF_nonneg (m := 1) le_rfl hγ.1.le hγ_le n) (pow_nonneg hu01.1 n)
      have hS_le1 : S N u ≤ 1 := by
        calc S N u ≤ ∑ n ∈ Finset.range N, genSibuyaPMF 1 γ n :=
              Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right
                (genSibuyaPMF_nonneg (m := 1) le_rfl hγ.1.le hγ_le n)
                (pow_le_one₀ hu01.1 hu01.2)
          _ ≤ ∑' n : ℕ, genSibuyaPMF 1 γ n :=
              (hasSum_genSibuyaPMF (m := 1) le_rfl hγ.1 hγ_le).summable.sum_le_tsum _
                fun n _ ↦ genSibuyaPMF_nonneg (m := 1) le_rfl hγ.1.le hγ_le n
          _ = 1 := (hasSum_genSibuyaPMF (m := 1) le_rfl hγ.1 hγ_le).tsum_eq
      rw [Real.norm_eq_abs, abs_of_nonneg hS_nn]
      exact hS_le1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hsum := summable_genSibuyaPMF_mul_pow (m := 1) le_rfl hγ.1 hγ_le
        (u := u) (abs_le.mpr ⟨by linarith [hu.1], hu.2.trans hs.2⟩)
      have hpow := pow_mul_tsum_genSibuyaPMF_real (m := 1) le_rfl hγ_gt hγ_le
        (abs_le.mpr ⟨by linarith [hu.1], hu.2.trans hs.2⟩)
      simp only [Nat.sub_self, pow_zero, one_mul, genSibuyaTruncPoly_one_left, inv_one] at hpow
      simpa [S, hpow] using hsum.hasSum.tendsto_sum_nat
  have h_dom_int : Tendsto (fun N : ℕ ↦ ∫ u in (0 : ℝ)..s, S N u) atTop
      (𝓝 (∫ u in (0 : ℝ)..s, (1 - (1 - u) ^ γ))) := by
    simpa only [intervalIntegral.integral_of_le hs.1] using h_dom
  have h_int_S : ∀ N : ℕ, ∫ u in (0 : ℝ)..s, S N u =
      ∑ n ∈ Finset.range N, (genSibuyaPMF 1 γ n / ((n : ℝ) + 1)) * s ^ (n + 1) := fun N ↦ by
    dsimp only [S]
    induction N with
    | zero => simp
    | succ N ih =>
      have h_split :
          (fun u : ℝ ↦ ∑ n ∈ Finset.range (N + 1), genSibuyaPMF 1 γ n * u ^ n) =
            (fun u : ℝ ↦ (∑ n ∈ Finset.range N, genSibuyaPMF 1 γ n * u ^ n) +
              genSibuyaPMF 1 γ N * u ^ N) := by
        ext u; exact Finset.sum_range_succ _ N
      rw [h_split]
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u : ℝ ↦
          ∑ n ∈ Finset.range N, genSibuyaPMF 1 γ n * u ^ n).intervalIntegrable 0 s)
        ((by fun_prop : Continuous fun u : ℝ ↦
          genSibuyaPMF 1 γ N * u ^ N).intervalIntegrable 0 s),
        ih, Finset.sum_range_succ]
      congr 1
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero N), sub_zero]
      ring
  have h_int_rhs : ∫ u in (0 : ℝ)..s, (1 - (1 - u) ^ γ) =
      s + (1 - s) ^ (γ + 1) * (1 / (γ + 1)) - 1 / (γ + 1) := by
    let F : ℝ → ℝ := fun u ↦ u + (1 - u) ^ (γ + 1) * (1 / (γ + 1))
    have hF_deriv : ∀ u ∈ Ioo (0 : ℝ) s, HasDerivAt F (1 - (1 - u) ^ γ) u := fun u hu ↦ by
      have h1u : 0 < 1 - u := by linarith [hu.2, hs.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (γ + 1))
          (-((γ + 1) * (1 - u) ^ γ)) u := by
        have hb := HasDerivAt.rpow_const ((hasDerivAt_id u).const_sub 1) (p := γ + 1)
          (Or.inl h1u.ne')
        rw [show γ + 1 - 1 = γ by ring] at hb
        refine hb.congr_deriv ?_
        dsimp only [id_eq]
        ring
      have hd2 : HasDerivAt F (1 + (-((γ + 1) * (1 - u) ^ γ)) * (1 / (γ + 1))) u :=
        (hasDerivAt_id u).add (hd1.mul_const (1 / (γ + 1)))
      refine hd2.congr_deriv ?_
      have h1γ : γ + 1 ≠ 0 := by linarith [hγ.1]
      field_simp [h1γ]
      ring
    have hF_cont : ContinuousOn F (Icc 0 s) := by
      refine continuousOn_id.add ((ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun u _ ↦ Or.inr (by linarith [hγ.1])).mul
        continuousOn_const)
    have hint_rhs : IntervalIntegrable (fun u ↦ 1 - (1 - u) ^ γ) volume 0 s :=
      (continuous_const.sub (Continuous.rpow_const (continuous_const.sub continuous_id)
        fun _ ↦ Or.inr hγ.1.le)).intervalIntegrable 0 s
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hF_cont hF_deriv
      hint_rhs
    simpa [F, sub_zero, Real.one_rpow] using h_ftc
  have h_sum_lim : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range (N + 1), (genSibuyaPMF 1 γ n / ((n : ℝ) + 1)) * s ^ (n + 1))
      atTop (𝓝 (s + (1 - s) ^ (γ + 1) * (1 / (γ + 1)) - 1 / (γ + 1))) := by
    have h1 := h_dom_int.comp (tendsto_add_atTop_nat 1)
    rw [h_int_rhs] at h1
    exact h1.congr fun N ↦ h_int_S (N + 1)
  have h_sum_shift : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 2), sibuyaOffspringWeights γ k * s ^ k =
        1 / (γ + 1) + ∑ n ∈ Finset.range (N + 1),
          (genSibuyaPMF 1 γ n / ((n : ℝ) + 1)) * s ^ (n + 1) := fun N ↦ by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', sibuyaOffspringWeights, pow_zero, mul_one,
      sibuyaOffspringWeights, zero_mul, add_zero, Finset.sum_range_succ' (f := fun n ↦ _),
      genSibuyaPMF_zero, zero_div, zero_mul, add_zero]
    rw [add_comm (1 / (γ + 1))]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [sibuyaOffspringWeights, Nat.cast_add, Nat.cast_one]
    ring_nf
  have h_tsum_lim := ((summable_sibuyaOffspringWeights_mul_pow hγ
    (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 2)
  have h_rhs_lim := (tendsto_const_nhds (x := 1 / (γ + 1))).add h_sum_lim
  rw [add_sub_cancel] at h_rhs_lim
  exact tendsto_nhds_unique h_tsum_lim (h_rhs_lim.congr fun N ↦ (h_sum_shift N).symm)

/-- Infinite-variance critical offspring PMF on $\mathbb{N}$ of index $\gamma \in (0, 1]$ with
PGF $f(s) = s + \frac{1}{\gamma + 1} (1 - s)^{\gamma + 1}$ on $[0, 1]$. -/
def sibuyaOffspringPMF {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (sibuyaOffspringWeights γ k), by
    have h1 := tsum_sibuyaOffspringWeights_mul_pow hγ (s := 1) ⟨zero_le_one, le_rfl⟩
    simp only [one_pow, mul_one, sub_self, Real.zero_rpow (by linarith [hγ.1] : γ + 1 ≠ 0),
      zero_mul, add_zero] at h1
    have h_sum1 : ∑' k : ℕ, ENNReal.ofReal (sibuyaOffspringWeights γ k) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (sibuyaOffspringWeights_nonneg hγ)
        (summable_sibuyaOffspringWeights hγ), h1, ENNReal.ofReal_one]
    exact h_sum1 ▸ Summable.hasSum CompleteLattice.summable⟩

/-- Exact PGF $f(s) = s + \frac{1}{\gamma + 1} (1 - s)^{\gamma + 1}$ for `sibuyaOffspringPMF hγ`
on $[0, 1]$. -/
theorem pgf_sibuyaOffspringPMF {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (sibuyaOffspringPMF hγ).toMeasure s =
      s + (1 - s) ^ (γ + 1) * (1 / (γ + 1)) := by
  have h_real : ∀ k : ℕ,
      (sibuyaOffspringPMF hγ).toMeasure.real {k} = sibuyaOffspringWeights γ k := fun k ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
    exact ENNReal.toReal_ofReal (sibuyaOffspringWeights_nonneg hγ k)
  rw [TauCeti.Probability.pgf_eq_tsum _ (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)]
  simpa only [h_real] using tsum_sibuyaOffspringWeights_mul_pow hγ hs

/-- Exact power-law Poisson immigration intensity $r(t) = c (t + 1)^{-\theta}$ on $[0, \infty)$ for
$c > 0$ and $\theta > 0$, with $r(t) = t^{-\theta} L_R(t)$ and $L_R(t) = c (t / (t + 1))^\theta$
for $t > 0$. -/
def shiftedPowerIntensity (c θ t : ℝ) : ℝ :=
  if 0 ≤ t then c * (t + 1) ^ (-θ) else 0

/-- Slowly varying companion $L_R(t) = c (t / (t + 1))^\theta$ for `shiftedPowerIntensity`. -/
def shiftedPowerLR (c θ t : ℝ) : ℝ :=
  if 0 < t then c * (t / (t + 1)) ^ θ else c

private lemma isSlowlyVarying_shiftedPowerLR {c θ : ℝ} (hc : 0 < c) :
    IsSlowlyVarying (shiftedPowerLR c θ) := by
  have h1 : Tendsto (shiftedPowerLR c θ) atTop (𝓝 c) := by
    have hfrac : Tendsto (fun t : ℝ ↦ t / (t + 1)) atTop (𝓝 1) := by
      have h_eq : (fun t : ℝ ↦ t / (t + 1)) =ᶠ[atTop] fun t ↦ (1 + t⁻¹)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne', (by linarith : t + 1 ≠ 0)]
      have h_lim : Tendsto (fun t : ℝ ↦ (1 + t⁻¹)⁻¹) atTop (𝓝 ((1 + (0 : ℝ))⁻¹)) :=
        ((tendsto_const_nhds.add tendsto_inv_atTop_zero).inv₀ (by norm_num))
      rw [add_zero, inv_one] at h_lim
      exact h_lim.congr' h_eq.symm
    have hpow : Tendsto (fun t : ℝ ↦ c * (t / (t + 1)) ^ θ) atTop (𝓝 (c * (1 : ℝ) ^ θ)) :=
      (tendsto_const_nhds.mul (hfrac.rpow_const (Or.inl one_ne_zero)))
    rw [Real.one_rpow, mul_one] at hpow
    exact hpow.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [shiftedPowerLR]; rw [ite_eq_left ht])
  exact IsSlowlyVarying.of_tendsto_nhds hc h1

private lemma measurable_shiftedPowerIntensity (c θ : ℝ) :
    Measurable (shiftedPowerIntensity c θ) :=
  Measurable.ite measurableSet_Ici
    (measurable_const.mul ((measurable_id.add measurable_const).pow_const (-θ))) measurable_const

private lemma continuousOn_shiftedPowerIntensity (c θ : ℝ) :
    ContinuousOn (shiftedPowerIntensity c θ) (Ici 0) :=
  ((continuousOn_const.mul ((continuousOn_id.add continuousOn_const).rpow_const
    fun t ht ↦ Or.inl (by linarith [mem_Ici.mp ht] : t + 1 ≠ 0))).congr
    fun _ ht ↦ by rw [shiftedPowerIntensity, ite_eq_left (mem_Ici.mp ht)]; rfl)

/-- Explicit constructor showing that `(μ, sibuyaOffspringPMF hγ, sibuyaImmigrantPMF hα,
shiftedPowerIntensity c θ)` forms a genuine `IsCriticalMBPNPI` across every $\mu > 0$,
$\gamma \in (0, 1]$, $\alpha \in (0, 1]$, $\theta > 0$, and $c > 0$. -/
theorem isCriticalMBPNPI_sibuya {μ c γ α θ : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1) (hθ : 0 < θ) :
    IsCriticalMBPNPI μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα)
      (shiftedPowerIntensity c θ) γ α θ
      (fun _ ↦ 1 / (γ + 1)) (fun _ ↦ 1) (shiftedPowerLR c θ) where
  hμ := hμ
  hγ := hγ
  hL := isSlowlyVarying_const (div_pos zero_lt_one (by linarith [hγ.1]))
  hf s hs := pgf_sibuyaOffspringPMF hγ (Ico_subset_Icc_self hs)
  hα := hα
  hl := isSlowlyVarying_const zero_lt_one
  hg s hs := by rw [pgf_sibuyaImmigrantPMF hα (Ico_subset_Icc_self hs), mul_one]
  hθ := hθ
  hr_meas := measurable_shiftedPowerIntensity c θ
  hr_loc := (continuousOn_shiftedPowerIntensity c θ).locallyIntegrableOn measurableSet_Ici
  hr_nn t ht := by
    rw [shiftedPowerIntensity, ite_eq_left ht]
    exact mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
  hLR := isSlowlyVarying_shiftedPowerLR hc
  hr_eq t ht := by
    rw [shiftedPowerIntensity, ite_eq_left ht.le, shiftedPowerLR, ite_eq_left ht]
    have h1t : 0 < t + 1 := by linarith
    rw [Real.div_rpow ht.le h1t.le, Real.rpow_neg ht.le, Real.rpow_neg h1t.le]
    field_simp [(Real.rpow_pos_of_pos ht θ).ne']
  hr_tendsto_zero := by
    have hpow : Tendsto (fun t : ℝ ↦ c * (t + 1) ^ (-θ)) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hθ).comp (tendsto_id.atTop_add
        tendsto_const_nhds))
    rw [mul_zero] at hpow
    exact hpow.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [shiftedPowerIntensity]; rw [ite_eq_left ht])

/-- Explicit constructor with `criticalBinaryPMF` ($\gamma = 1$, $L \equiv 1/2$, finite offspring
variance) and `sibuyaImmigrantPMF hα`. -/
theorem isCriticalMBPNPI_binary {μ c α θ : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hα : α ∈ Ioc (0 : ℝ) 1) (hθ : 0 < θ) :
    IsCriticalMBPNPI μ criticalBinaryPMF (sibuyaImmigrantPMF hα)
      (shiftedPowerIntensity c θ) 1 α θ
      (fun _ ↦ 1 / 2) (fun _ ↦ 1) (shiftedPowerLR c θ) where
  hμ := hμ
  hγ := ⟨zero_lt_one, le_rfl⟩
  hL := isSlowlyVarying_const (by norm_num)
  hf s _ := pgf_criticalBinaryPMF s
  hα := hα
  hl := isSlowlyVarying_const zero_lt_one
  hg s hs := by rw [pgf_sibuyaImmigrantPMF hα (Ico_subset_Icc_self hs), mul_one]
  hθ := hθ
  hr_meas := measurable_shiftedPowerIntensity c θ
  hr_loc := (continuousOn_shiftedPowerIntensity c θ).locallyIntegrableOn measurableSet_Ici
  hr_nn t ht := by
    rw [shiftedPowerIntensity, ite_eq_left ht]
    exact mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
  hLR := isSlowlyVarying_shiftedPowerLR hc
  hr_eq t ht := by
    rw [shiftedPowerIntensity, ite_eq_left ht.le, shiftedPowerLR, ite_eq_left ht]
    have h1t : 0 < t + 1 := by linarith
    rw [Real.div_rpow ht.le h1t.le, Real.rpow_neg ht.le, Real.rpow_neg h1t.le]
    field_simp [(Real.rpow_pos_of_pos ht θ).ne']
  hr_tendsto_zero := by
    have hpow : Tendsto (fun t : ℝ ↦ c * (t + 1) ^ (-θ)) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hθ).comp (tendsto_id.atTop_add
        tendsto_const_nhds))
    rw [mul_zero] at hpow
    exact hpow.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [shiftedPowerIntensity]; rw [ite_eq_left ht])

/-! ### 2. Joint Theorem Instantiations Across All Regimes -/

/-- The canonical marked Poisson random measure `id` under `Λ.poissonLaw` satisfies
`TauCeti.Probability.IsPoissonRandomMeasure` for every critical MBPNPI intensity measure
`immigrationIntensity μ ν η r`. -/
theorem isPoissonRandomMeasure_canonical {μ : ℝ} {ν η : PMF ℕ} {r : ℝ → ℝ} {γ α θ : ℝ}
    {L l LR : ℝ → ℝ} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    have _ : SigmaFinite (immigrationIntensity μ ν η r) :=
      sigmaFinite_immigrationIntensity h.hμ ν η h.hr_meas
    TauCeti.Probability.IsPoissonRandomMeasure
      (immigrationIntensity μ ν η r).poissonLaw id (immigrationIntensity μ ν η r) := by
  have _ : SigmaFinite (immigrationIntensity μ ν η r) :=
    sigmaFinite_immigrationIntensity h.hμ ν η h.hr_meas
  exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (immigrationIntensity μ ν η r)

/-- Exact closed-form formula for $V(x)$ on `sibuyaOffspringPMF`:
$V(x) = \frac{\gamma + 1}{\gamma} (x^\gamma - 1)$ for $x \ge 1$. -/
theorem witness_sibuya_scaleV {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) {x : ℝ} (hx : 1 ≤ x) :
    branchingScaleV (sibuyaOffspringPMF hγ) x = (γ + 1) / γ * (x ^ γ - 1) := by
  have hmod := isCriticalMBPNPI_sibuya (μ := (1 : ℝ)) (c := 1) zero_lt_one zero_lt_one hγ
    ⟨zero_lt_one, le_rfl⟩ zero_lt_one
  rw [hmod.scaleV_eq_integral hx]
  have heq : (fun v : ℝ ↦ v ^ (γ - 1) / (1 / (γ + 1))) = fun v ↦ (γ + 1) * v ^ (γ - 1) := by
    ext v; rw [one_div, div_inv_eq_mul, mul_comm]
  rw [heq, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [hγ.1]))]
  simp only [show γ - 1 + 1 = γ by ring, Real.one_rpow]
  field_simp [hγ.1.ne']

/-- Closed-form inversion for `sibuyaOffspringPMF`: $W(y) = (1 + \frac{\gamma}{\gamma + 1}
y)^{1/\gamma}$ for all $y \ge 0$, hence $q(t) = (1 + \frac{\gamma}{\gamma + 1} \mu
t)^{-\alpha/\gamma}$. -/
theorem witness_sibuya_qZero {μ c γ α θ : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1) (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    qZero μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) t =
      (1 + γ / (γ + 1) * (μ * t)) ^ (-(α / γ)) := by
  have hmod := isCriticalMBPNPI_sibuya hμ hc hγ hα hθ
  have hW_ge : 1 ≤ branchingScaleW (sibuyaOffspringPMF hγ) (μ * t) :=
    one_le_branchingScaleW _ _
  have hV_W : branchingScaleV (sibuyaOffspringPMF hγ)
      (branchingScaleW (sibuyaOffspringPMF hγ) (μ * t)) = μ * t :=
    branchingScaleV_branchingScaleW hmod.offspringMean_eq_one hmod.nu_one_lt_one
      (mul_nonneg hμ.le ht)
  rw [witness_sibuya_scaleV hγ hW_ge] at hV_W
  have hW_pow : (branchingScaleW (sibuyaOffspringPMF hγ) (μ * t)) ^ γ =
      1 + γ / (γ + 1) * (μ * t) := by
    have h1γ : γ + 1 ≠ 0 := by linarith [hγ.1]
    have hγne : γ ≠ 0 := hγ.1.ne'
    have h1 : (branchingScaleW (sibuyaOffspringPMF hγ) (μ * t)) ^ γ - 1 =
        γ / (γ + 1) * (μ * t) := by
      calc (branchingScaleW (sibuyaOffspringPMF hγ) (μ * t)) ^ γ - 1
          = (γ / (γ + 1)) * ((γ + 1) / γ *
              ((branchingScaleW (sibuyaOffspringPMF hγ) (μ * t)) ^ γ - 1)) := by
            field_simp [h1γ, hγne]
        _ = γ / (γ + 1) * (μ * t) := by rw [hV_W]
    linarith
  have hW_val : branchingScaleW (sibuyaOffspringPMF hγ) (μ * t) =
      (1 + γ / (γ + 1) * (μ * t)) ^ γ⁻¹ := by
    calc branchingScaleW (sibuyaOffspringPMF hγ) (μ * t)
        = ((branchingScaleW (sibuyaOffspringPMF hγ) (μ * t)) ^ γ) ^ γ⁻¹ := by
          rw [← Real.rpow_mul (zero_le_one.trans hW_ge), mul_inv_cancel₀ hγ.1.ne', Real.rpow_one]
      _ = (1 + γ / (γ + 1) * (μ * t)) ^ γ⁻¹ := by rw [hW_pow]
  have hq : qZero μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) t =
      (branchingScaleW (sibuyaOffspringPMF hγ) (μ * t)) ^ (-α) := by
    have hW_eq : (branchingScaleW (sibuyaOffspringPMF hγ) (μ * t))⁻¹ =
        1 - continuousBranchingPGF μ (sibuyaOffspringPMF hγ) t 0 := by
      rw [← hmod.inv_one_sub_pgf_zero_eq ht, inv_inv]
    change branchingImmigrationQ μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) t 0 = _
    rw [branchingImmigrationQ_def,
      pgf_sibuyaImmigrantPMF hα ⟨continuousBranchingPGF_nonneg _ _ t le_rfl,
        continuousBranchingPGF_le_one hμ _ t ⟨le_rfl, zero_le_one⟩⟩,
      sub_sub_cancel, ← hW_eq, Real.inv_rpow (zero_le_one.trans hW_ge), Real.rpow_neg
        (zero_le_one.trans hW_ge)]
  have hbase_pos : 0 < 1 + γ / (γ + 1) * (μ * t) := by
    have := hγ.1; positivity
  rw [hq, hW_val, ← Real.rpow_mul hbase_pos.le]
  congr 1; ring

/-- Exact closed-form evaluation of $q(t)$ on `isCriticalMBPNPI_binary` ($\gamma = 1$, $L \equiv
1/2$): since $f(s) = s + \frac{1}{2}(1 - s)^2$, $V(x) = 2(x - 1)$ and $W(y) = 1 + y / 2$, so
$q(t) = (1 + \mu t / 2)^{-\alpha}$. -/
theorem witness_binary_qZero {μ c α θ : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hα : α ∈ Ioc (0 : ℝ) 1) (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    qZero μ criticalBinaryPMF (sibuyaImmigrantPMF hα) t = (1 + μ * t / 2) ^ (-α) := by
  have hmod := isCriticalMBPNPI_binary hμ hc hα hθ
  have hW_ge : 1 ≤ branchingScaleW criticalBinaryPMF (μ * t) := one_le_branchingScaleW _ _
  have hV_W : branchingScaleV criticalBinaryPMF
      (branchingScaleW criticalBinaryPMF (μ * t)) = μ * t :=
    branchingScaleV_branchingScaleW hmod.offspringMean_eq_one hmod.nu_one_lt_one
      (mul_nonneg hμ.le ht)
  rw [hmod.scaleV_eq_integral hW_ge] at hV_W
  have hV_eq : ∫ v in (1 : ℝ)..(branchingScaleW criticalBinaryPMF (μ * t)),
      v ^ ((1 : ℝ) - 1) / (1 / 2 : ℝ) =
      2 * (branchingScaleW criticalBinaryPMF (μ * t) - 1) := by
    simp only [sub_self, Real.rpow_zero, one_div, div_inv_eq_mul, one_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hV_eq] at hV_W
  have hW_val : branchingScaleW criticalBinaryPMF (μ * t) = 1 + μ * t / 2 := by linarith
  have hW_eq : (branchingScaleW criticalBinaryPMF (μ * t))⁻¹ =
      1 - continuousBranchingPGF μ criticalBinaryPMF t 0 := by
    rw [← hmod.inv_one_sub_pgf_zero_eq ht, inv_inv]
  change branchingImmigrationQ μ criticalBinaryPMF (sibuyaImmigrantPMF hα) t 0 = _
  rw [branchingImmigrationQ_def,
    pgf_sibuyaImmigrantPMF hα ⟨continuousBranchingPGF_nonneg _ _ t le_rfl,
      continuousBranchingPGF_le_one hμ _ t ⟨le_rfl, zero_le_one⟩⟩,
    sub_sub_cancel, ← hW_eq, hW_val, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

private lemma tendsto_rpow_ratio_one {a c p : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (c + a * t) ^ p / t ^ p) atTop (𝓝 (a ^ p)) := by
  have heq : (fun t : ℝ ↦ (c + a * t) ^ p / t ^ p) =ᶠ[atTop]
      fun t ↦ (a + c / t) ^ p := by
    filter_upwards [eventually_gt_atTop (max 0 (-c / a))] with t ht
    have ht0 : 0 < t := (le_max_left 0 _).trans_lt ht
    have h_pos : 0 < c + a * t := by
      have h1 : -c / a < t := (le_max_right 0 _).trans_lt ht
      have h2 : -c < a * t := (div_lt_iff₀' ha).mp h1
      linarith
    rw [← Real.div_rpow h_pos.le ht0.le]
    congr 1
    field_simp [ht0.ne']
    ring
  refine (Tendsto.rpow_const ?_ (Or.inl ha.ne')).congr' heq.symm
  have h1 : Tendsto (fun t : ℝ ↦ a + c / t) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rwa [add_zero] at h1

private lemma tendsto_div_add_one_atTop :
    Tendsto (fun t : ℝ ↦ t / (t + 1)) atTop (𝓝 1) := by
  have h_eq : (fun t : ℝ ↦ t / (t + 1)) =ᶠ[atTop] fun t ↦ (1 + t⁻¹)⁻¹ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      field_simp [ht.ne', (by linarith : t + 1 ≠ 0)]
  have h1 : Tendsto (fun t : ℝ ↦ (1 + t⁻¹)⁻¹) atTop (𝓝 ((1 + (0 : ℝ))⁻¹)) :=
    (tendsto_const_nhds.add tendsto_inv_atTop_zero).inv₀ (by norm_num)
  rw [add_zero, inv_one] at h1
  exact h1.congr' h_eq.symm

/-- Joint witness satisfying ALL hypotheses of Theorems 4.1 and 5.1-(i) in the integrable
stationary regime ($\theta = 3/2 \ge 1, \alpha/\gamma = 2 > 1$, $R < \infty$, $Q < \infty$,
$q(t) = o(r(t))$): on the concrete process `(sibuyaOffspringPMF, sibuyaImmigrantPMF,
shiftedPowerIntensity 1 (3/2))` under `immigrationIntensity.poissonLaw`, the conditional PMF
$\mathbb{P}\{Y(t) = k \mid Y(t) > 0\}$ converges to the stationary law $\pi(\{k\})$. -/
theorem witness_regime_4_1_and_5_1_i :
    let γ : ℝ := 1 / 2
    let α : ℝ := 1
    let θ : ℝ := 3 / 2
    let μ : ℝ := 1
    let c : ℝ := 1
    let hγ : γ ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hα : α ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let h := isCriticalMBPNPI_sibuya (μ := μ) (c := c) zero_lt_one zero_lt_one hγ hα
      (by norm_num : (0 : ℝ) < θ)
    let Λ := immigrationIntensity μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα)
      (shiftedPowerIntensity c θ)
    (1 ≤ θ ∧ 1 ≤ α / γ ∧ IntegrableOn (shiftedPowerIntensity c θ) (Ioi 0) volume ∧
      IntegrableOn (qZero μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα)) (Ioi 0) volume ∧
      qZero μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) =o[atTop]
        shiftedPowerIntensity c θ) ∧
    (∀ k : ℕ, Tendsto (fun t ↦
      have _ : SigmaFinite Λ := sigmaFinite_immigrationIntensity h.hμ _ _ h.hr_meas
      ((Λ.poissonLaw)[| {ω | 0 < immigrationBranchingCount t ω}]).real
        {ω | immigrationBranchingCount t ω = k})
      atTop (𝓝 (((h.stationaryLimitPMF
        (h.integrableOn_qZero_of_one_lt_div (by norm_num))).toMeasure.real {k})))) := by
  dsimp only
  have hγ : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := isCriticalMBPNPI_sibuya (μ := (1 : ℝ)) (c := 1) zero_lt_one zero_lt_one hγ hα
    (by norm_num : (0 : ℝ) < 3 / 2)
  have _ : SigmaFinite (immigrationIntensity 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα)
      (shiftedPowerIntensity 1 (3 / 2))) :=
    sigmaFinite_immigrationIntensity h.hμ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα)
      h.hr_meas
  have hN := isPoissonRandomMeasure_canonical h
  have hR_int : IntegrableOn (shiftedPowerIntensity 1 (3 / 2)) (Ioi 0) volume :=
    Asymptotics.integrableOn_Ioi_of_gt_one (by norm_num : (1 : ℝ) < 3 / 2)
      (isSlowlyVarying_shiftedPowerLR zero_lt_one) h.hr_meas h.hr_loc (fun t ht ↦ h.hr_eq t ht)
  have hQ_int : IntegrableOn (qZero 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα))
      (Ioi 0) volume :=
    h.integrableOn_qZero_of_one_lt_div (by norm_num)
  have hqr : qZero 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) =o[atTop]
      shiftedPowerIntensity 1 (3 / 2) := by
    rw [isLittleO_iff_tendsto']
    · have h_eq : (fun t ↦ qZero 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) t /
          shiftedPowerIntensity 1 (3 / 2) t) =ᶠ[atTop]
          fun t ↦ ((1 + (1 / 3 : ℝ) * t) ^ (-(2 : ℝ)) / t ^ (-(2 : ℝ))) *
            (((t + 1) / t) ^ (3 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [shiftedPowerIntensity, ite_eq_left ht.le, one_mul,
          witness_sibuya_qZero zero_lt_one zero_lt_one hγ hα (by norm_num : (0 : ℝ) < 3 / 2)
            ht.le]
        have h13 : (1 / 2 : ℝ) / (1 / 2 + 1) * (1 * t) = 1 / 3 * t := by ring
        have h_exp : -((1 : ℝ) / (1 / 2 : ℝ)) = -(2 : ℝ) := by norm_num
        have h1t : 0 < t + 1 := by linarith
        rw [h13, h_exp, Real.rpow_neg h1t.le, Real.div_rpow h1t.le ht.le, Real.rpow_neg ht.le]
        have ht_sq : t ^ (2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = t ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add ht]; norm_num
        field_simp [(Real.rpow_pos_of_pos ht _).ne', (Real.rpow_pos_of_pos h1t _).ne']
        exact ht_sq.symm
      have hq_lim := tendsto_rpow_ratio_one (a := (1 / 3 : ℝ)) (c := 1) (p := -(2 : ℝ))
        (by norm_num)
      have hfrac : Tendsto (fun t : ℝ ↦ ((t + 1) / t) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun t : ℝ ↦ (t + 1) / t) atTop (𝓝 1) := by
          simpa only [inv_div, inv_one] using tendsto_div_add_one_atTop.inv₀ one_ne_zero
        simpa using h1.rpow_const (Or.inl one_ne_zero)
      have hprod : Tendsto (fun t ↦ ((1 + (1 / 3 : ℝ) * t) ^ (-(2 : ℝ)) / t ^ (-(2 : ℝ))) *
          (((t + 1) / t) ^ (3 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))))
          atTop (𝓝 ((1 / 3 : ℝ) ^ (-(2 : ℝ)) * (1 * 0))) :=
        hq_lim.mul (hfrac.mul (tendsto_rpow_neg_atTop (by norm_num)))
      rw [mul_zero, mul_zero] at hprod
      exact hprod.congr' h_eq.symm
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
      rw [shiftedPowerIntensity, ite_eq_left ht.le] at h0
      exact absurd h0 (mul_pos zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)).ne'
  refine ⟨⟨by norm_num, by norm_num, hR_int, hQ_int, hqr⟩, fun k ↦ ?_⟩
  have hres := (h.theorem_5_1_i hN (by norm_num) (by norm_num) hR_int hQ_int hqr).2 k
  refine hres.trans ?_
  simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]

/-- Joint witness in the Theorem 4.3-(ii) & Theorem 5.5-(ii) boundary regime ($\theta + \alpha /
\gamma = 1$, $0 < \theta < 1$, $0 < \alpha / \gamma < 1$, $t r(t) q(t) \to K \in (0, \infty)$):
take $\gamma = 1/2$, $\alpha = 1/4$ (so $\alpha / \gamma = 1/2$), $\theta = 1/2$, $\mu = 1$, and
$c = 1$; then $q(t) = (1 + \frac{1}{3} t)^{-1/2}$ and $r(t) = (t + 1)^{-1/2}$, so
$t r(t) q(t) \to \sqrt{3} \in (0, \infty)$, jointly witnessing Theorems 4.3-(ii) and 5.5-(ii) on
a genuine stochastic process. -/
theorem witness_regime_4_3_ii_and_5_5_ii :
    let γ : ℝ := 1 / 2
    let α : ℝ := 1 / 4
    let θ : ℝ := 1 / 2
    let μ : ℝ := 1
    let c : ℝ := 1
    let hγ : γ ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hα : α ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let h := isCriticalMBPNPI_sibuya (μ := μ) (c := c) zero_lt_one zero_lt_one hγ hα
      (by norm_num : (0 : ℝ) < θ)
    let Λ := immigrationIntensity μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα)
      (shiftedPowerIntensity c θ)
    Tendsto (fun t ↦ t * shiftedPowerIntensity c θ t *
        qZero μ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) t)
      atTop (𝓝 (Real.sqrt 3)) ∧
    Tendsto (fun t ↦
      have _ : SigmaFinite Λ := sigmaFinite_immigrationIntensity h.hμ _ _ h.hr_meas
      Λ.poissonLaw.real {ω | 0 < immigrationBranchingCount t ω})
      atTop (𝓝 (1 - Real.exp (-(Real.sqrt 3 * Real.pi / Real.sin (Real.pi * θ))))) := by
  dsimp only
  have hγ : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := isCriticalMBPNPI_sibuya (μ := (1 : ℝ)) (c := 1) zero_lt_one zero_lt_one hγ hα
    (by norm_num : (0 : ℝ) < 1 / 2)
  have _ : SigmaFinite (immigrationIntensity 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα)
      (shiftedPowerIntensity 1 (1 / 2))) :=
    sigmaFinite_immigrationIntensity h.hμ (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα)
      h.hr_meas
  have hN := isPoissonRandomMeasure_canonical h
  have hK : Tendsto (fun t ↦ t * shiftedPowerIntensity 1 (1 / 2) t *
      qZero 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) t)
      atTop (𝓝 (Real.sqrt 3)) := by
    have heq : (fun t ↦ t * shiftedPowerIntensity 1 (1 / 2) t *
        qZero 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) t) =ᶠ[atTop]
        fun t ↦ (t / (t + 1)) ^ (1 / 2 : ℝ) * ((1 + (1 / 3 : ℝ) * t) ^ (-(1 / 2 : ℝ)) /
          t ^ (-(1 / 2 : ℝ))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [shiftedPowerIntensity, ite_eq_left ht.le, one_mul,
        witness_sibuya_qZero zero_lt_one zero_lt_one hγ hα (by norm_num : (0 : ℝ) < 1 / 2) ht.le]
      have h13 : (1 / 2 : ℝ) / (1 / 2 + 1) * (1 * t) = 1 / 3 * t := by ring
      have h12 : -(1 / 4 / (1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
      rw [h13, h12]
      have h1t : 0 < t + 1 := by linarith
      rw [Real.div_rpow ht.le h1t.le, Real.rpow_neg h1t.le, Real.rpow_neg ht.le]
      have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
        rw [← Real.rpow_add ht]; norm_num
      field_simp [(Real.rpow_pos_of_pos ht _).ne', (Real.rpow_pos_of_pos h1t _).ne']
      rw [sq]; exact hsq.symm
    have hfrac : Tendsto (fun t : ℝ ↦ (t / (t + 1)) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_div_add_one_atTop.rpow_const (Or.inl one_ne_zero)
    have hq_lim := tendsto_rpow_ratio_one (a := (1 / 3 : ℝ)) (c := 1) (p := -(1 / 2 : ℝ))
      (by norm_num)
    have hsqrt : (1 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 := by
      rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
        Real.sqrt_eq_rpow]
    rw [hsqrt] at hq_lim
    simpa [one_mul] using (hfrac.mul hq_lim).congr' heq.symm
  refine ⟨hK, ?_⟩
  have hq_asymp : qZero 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) ~[atTop]
      fun t ↦ t ^ (-(1 / 4 : ℝ) / (1 / 2 : ℝ)) * Real.sqrt 3 := by
    have h12 : -(1 / 4 : ℝ) / (1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [h12]
    refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (mul_pos (Real.rpow_pos_of_pos ht _) (Real.sqrt_pos.mpr (by norm_num))).ne'
    · have h_eq : (fun t : ℝ ↦ qZero 1 (sibuyaOffspringPMF hγ) (sibuyaImmigrantPMF hα) t /
          (t ^ (-(1 / 2 : ℝ)) * Real.sqrt 3)) =ᶠ[atTop]
          fun t ↦ ((1 + (1 / 3 : ℝ) * t) ^ (-(1 / 2 : ℝ)) / t ^ (-(1 / 2 : ℝ))) /
            Real.sqrt 3 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [witness_sibuya_qZero zero_lt_one zero_lt_one hγ hα (by norm_num : (0 : ℝ) < 1 / 2)
          ht.le]
        have h13 : (1 / 2 : ℝ) / (1 / 2 + 1) * (1 * t) = 1 / 3 * t := by ring
        have h12' : -(1 / 4 / (1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
        rw [h13, h12', div_div]
      have hq_lim := tendsto_rpow_ratio_one (a := (1 / 3 : ℝ)) (c := 1) (p := -(1 / 2 : ℝ))
        (by norm_num)
      have hsqrt : (1 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 := by
        rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
          Real.sqrt_eq_rpow]
      rw [hsqrt] at hq_lim
      have hdiv := hq_lim.div_const (Real.sqrt 3)
      rw [div_self (Real.sqrt_pos.mpr (by norm_num)).ne'] at hdiv
      exact hdiv.congr' h_eq.symm
  have hLR_lim : Tendsto (fun t ↦ shiftedPowerLR 1 (1 / 2) t * Real.sqrt 3) atTop
      (𝓝 (Real.sqrt 3)) := by
    have h_eq : (fun t ↦ shiftedPowerLR 1 (1 / 2) t * Real.sqrt 3) =ᶠ[atTop]
        fun t ↦ (t / (t + 1)) ^ (1 / 2 : ℝ) * Real.sqrt 3 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [shiftedPowerLR, ite_eq_left ht, one_mul]
    have h2 : Tendsto (fun t : ℝ ↦ (t / (t + 1)) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_div_add_one_atTop.rpow_const (Or.inl one_ne_zero)
    simpa using (h2.mul_const (Real.sqrt 3)).congr' h_eq.symm
  have hres := h.theorem_4_3_ii hN (by norm_num) (by norm_num) (by norm_num) hq_asymp
    (by simpa [mul_comm] using hLR_lim)
  simpa [neg_div] using hres

end Papers.arxiv_2501_03270

