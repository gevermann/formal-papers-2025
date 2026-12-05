module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song, "A
   Framework for Covariate-Adjusted Bivariate Causal Discovery", arXiv:2502.10317 (v1),
   https://arxiv.org/abs/2502.10317. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.Regression
public import Papers.arxiv_2502_10317.Estimation
public import Papers.arxiv_2502_10317.KcdeConsistency

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Density

/-!
# Interior-Uniform Consistency Bridge and End-to-End NW-KCDE Entropy Theorems

Formalization under standard Lean axioms of the asymptotic bridge from interior-uniform almost-sure
consistency plus boundary-safe uniform density bounds on compact intervals $[a, b]$ to almost-sure
convergence of the cross-fitted conditional differential entropy and conditional asymmetry
estimators (`crossFittedCondEntropy`, `crossFittedCondAsymmetry`), together with the end-to-end
strong consistency theorems, concrete marginal-sampling disproof of Equation (7), and joint
probability-space non-vacuity witness for the Nadaraya–Watson kernel conditional density estimator
(`nwCondDensity`).

Compactly supported densities bounded below by $m_0 > 0$ on $[a, b]$ have jump discontinuities at
the boundary $\{a, b\}$, so kernel conditional density estimators (such as Nadaraya–Watson) are
uniformly consistent on every interior subinterval $[a + \delta, b - \delta]$ ($\delta > 0$) while
remaining uniformly bounded in $[m_{\mathrm{low}}, M_{\mathrm{hi}}]$ on $[a, b]$. Combining the
strong law of large numbers for boundary-strip occupancy frequencies with the Lipschitz bound for
$\log$ on $[m_{\mathrm{low}} \wedge m_0, \infty)$ bridges this interior-uniform regime to
almost-sure convergence of `crossFittedCondEntropy` and `crossFittedCondAsymmetry`, as well as to
the marginal-sampling counterexample for Equation (7).

## Main declarations

- `tendsto_crossFittedCondEntropy_sub_oracle_zero_of_interior_unif_ae`:
  almost-sure convergence of the estimator-minus-oracle difference of `crossFittedCondEntropy` to
  $0$ under interior-uniform a.s. consistency and boundary-safe uniform bounds on $[a, b]$.
- `tendsto_crossFittedCondEntropy_ae_of_interior_unif`:
  repaired conditional-sample strong consistency of `crossFittedCondEntropy` under interior-uniform
  consistency and boundary-safe bounds.
- `tendsto_crossFittedCondAsymmetry_ae_of_interior_unif`:
  repaired conditional-sample strong consistency of `crossFittedCondAsymmetry` under
  interior-uniform consistency and boundary-safe bounds on $[a_X, b_X]$ and $[a_Y, b_Y]$.
- `errata_tendsto_crossFittedCondEntropy_marginal_ne_of_interior_unif`:
  generalized marginal-sampling counterexample showing that even for interior-uniformly consistent,
  boundary-bounded estimators on $[0, 1]$, the unweighted Equation (7) estimator converges almost
  surely to the marginal cross-entropy rather than $H(X \mid Z = z)$ for $z \ne \frac{1}{2}$.
- `nwCondDensity_Ico_eq_nadarayaWatsonEstimator`, `integral_nwCondDensity_eq_one`:
  canonical bridge from `nwCondDensity` on contiguous index blocks to
  `ProbabilityTheory.nadarayaWatsonEstimator` and proof of unit integral normalization over
  $\mathbb{R}$.
- `tendsto_crossFittedCondEntropy_nwCondDensity_ae`,
  `tendsto_crossFittedCondAsymmetry_nwCondDensity_ae`:
  end-to-end repaired strong consistency of `crossFittedCondEntropy` and `crossFittedCondAsymmetry`
  built directly from two-split Nadaraya–Watson KCDE without external estimator-consistency
  assumptions.
- `errata_tendsto_crossFittedCondEntropy_nwCondDensity_marginal_ne`,
  `exists_end_to_end_nw_witness`:
  end-to-end concrete disproof of unweighted marginal Equation (7) evaluation for two-split
  Nadaraya–Watson KCDE and a canonical product-space witness realizing both marginal failure and
  conditional-sample strong consistency simultaneously at $z = 3 / 4$.
-/

public section
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology
noncomputable section
namespace Papers.arxiv_2502_10317

private lemma abs_log_le_max_of_mem_Icc {m₀ M₀ y : ℝ} (hm₀ : 0 < m₀) (hlo : m₀ ≤ y)
    (hhi : y ≤ M₀) : |log y| ≤ max |log m₀| |log M₀| := by
  have hy : 0 < y := hm₀.trans_le hlo
  have h1 : log m₀ ≤ log y := log_le_log hm₀ hlo
  have h2 : log y ≤ log M₀ := log_le_log hy hhi
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (log m₀), le_max_left |log m₀| |log M₀|],
    h2.trans ((le_abs_self (log M₀)).trans (le_max_right |log m₀| |log M₀|))⟩

private lemma abs_log_sub_log_le_div {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |log x - log y| ≤ |x - y| / m := by
  have hx0 : 0 < x := hm.trans_le hx
  have hy0 : 0 < y := hm.trans_le hy
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx hy0 hx0 (le_of_not_ge hxy)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (log_le_log hx0 hxy)),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), ← log_div hy0.ne' hx0.ne']
  calc log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    _ = (y - x) / x := by field_simp [hx0.ne']
    _ ≤ (y - x) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hm hx

private lemma tendsto_second_half_sum_of_tendsto_avg {Y : ℕ → ℝ} {L : ℝ}
    (havg : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, Y (m + i)) atTop (𝓝 L) := by
  have h2m_top : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h2m : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), Y i)
      atTop (𝓝 L) := havg.comp h2m_top
  have hcomb : Tendsto (fun m : ℕ ↦
        2 * (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), Y i) -
          (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, Y i)
      atTop (𝓝 (2 * L - L)) := (h2m.const_mul 2).sub havg
  rw [two_mul, add_sub_cancel_left] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv, two_mul m, Finset.sum_range_add Y m m]
  field_simp [hm_ne]; ring

private lemma ae_forall_mem_Icc_of_withDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} {f_eval : ℝ → ℝ}
    (hf_eval : IsCondDensityOn (fun x (_ : Unit) ↦ f_eval x) (fun _ ↦ Set.Icc a b) ())
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (f_eval x))) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, X k ω ∈ Set.Icc a b := by
  rw [ae_all_iff]; intro k; rw [ae_iff]; change μ ((X k) ⁻¹' (Set.Icc a b)ᶜ) = 0
  rw [← Measure.map_apply (hX_meas k) measurableSet_Icc.compl, hX_law k,
    withDensity_apply _ measurableSet_Icc.compl]
  have hzero : ∀ x ∈ (Set.Icc a b)ᶜ, ENNReal.ofReal (f_eval x) = 0 := fun x hx ↦ by
    rw [hf_eval.eq_zero_of_notMem hx, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Icc.compl hzero, lintegral_zero]

private lemma boundary_setIntegral_le {a b δ M_eval : ℝ} {f_eval : ℝ → ℝ}
    (hf_eval : IsCondDensityOn (fun x (_ : Unit) ↦ f_eval x) (fun _ ↦ Set.Icc a b) ())
    (hM_eval_pos : 0 < M_eval) (hf_eval_ub : ∀ x ∈ Set.Icc a b, f_eval x ≤ M_eval)
    (hδ : 0 < δ) :
    ∫ x in Set.Icc a b \ Set.Icc (a + δ) (b - δ), f_eval x ≤ 2 * M_eval * δ := by
  set B : Set ℝ := Set.Icc a b \ Set.Icc (a + δ) (b - δ)
  have hB_meas : MeasurableSet B := measurableSet_Icc.diff measurableSet_Icc
  have hB_sub : B ⊆ Set.Icc a (a + δ) ∪ Set.Icc (b - δ) b := by
    intro x hx
    rcases hx with ⟨⟨hax, hxb⟩, hnot⟩
    by_cases h1 : x < a + δ
    · exact Or.inl ⟨hax, h1.le⟩
    · push Not at h1
      have h2 : b - δ < x := by
        by_contra hle; push Not at hle; exact hnot ⟨h1, hle⟩
      exact Or.inr ⟨h2.le, hxb⟩
  have hvol_le : volume B ≤ ENNReal.ofReal (2 * δ) := by
    calc volume B ≤ volume (Set.Icc a (a + δ) ∪ Set.Icc (b - δ) b) := measure_mono hB_sub
      _ ≤ volume (Set.Icc a (a + δ)) + volume (Set.Icc (b - δ) b) := measure_union_le _ _
      _ = ENNReal.ofReal ((a + δ) - a) + ENNReal.ofReal (b - (b - δ)) := by
          rw [Real.volume_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal δ + ENNReal.ofReal δ := by ring_nf
      _ = ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
  have hvol_fin : volume B < ⊤ := lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top
  have hvol_real_le : volume.real B ≤ 2 * δ := by
    have h1 : (volume B).toReal ≤ (ENNReal.ofReal (2 * δ)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    simpa only [Measure.real, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * δ)] using h1
  calc ∫ x in B, f_eval x ≤ ∫ _ in B, M_eval :=
        setIntegral_mono_on hf_eval.integrable.integrableOn (integrableOn_const hvol_fin.ne)
          hB_meas (fun x hx ↦ hf_eval_ub x hx.1)
    _ = volume.real B * M_eval := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (2 * δ) * M_eval := mul_le_mul_of_nonneg_right hvol_real_le hM_eval_pos.le
    _ = 2 * M_eval * δ := by ring

private lemma tendsto_boundary_freq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} {f_eval : ℝ → ℝ}
    (hf_eval : IsCondDensityOn (fun x (_ : Unit) ↦ f_eval x) (fun _ ↦ Set.Icc a b) ())
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (f_eval x)))
    {B : Set ℝ} (hB_meas : MeasurableSet B) :
    let L := ∫ x in B, f_eval x
    ∀ᵐ ω ∂μ,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        B.indicator (fun _ ↦ (1 : ℝ)) (X i ω)) atTop (𝓝 L) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        B.indicator (fun _ ↦ (1 : ℝ)) (X (m + i) ω)) atTop (𝓝 L) := by
  intro L
  let g : ℝ → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hB_meas
  have hmul_eq : (fun x : ℝ ↦ f_eval x • g x) = B.indicator f_eval := by
    ext x; dsimp only [g]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_eq_mul, mul_zero]
  have hint : Integrable (fun ω ↦ g (X 0 ω)) μ := by
    change Integrable (g ∘ X 0) μ
    rw [← integrable_map_measure hg_meas.aestronglyMeasurable (hX_meas 0).aemeasurable, hX_law 0,
      integrable_withDensity_ofReal_iff hf_eval.integrable.aemeasurable
        (ae_of_all _ hf_eval.nonneg),
      hmul_eq]
    exact hf_eval.integrable.indicator hB_meas
  have hident : ∀ k, IdentDistrib (X k) (X 0) μ μ := fun k ↦
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, by rw [hX_law k, hX_law 0]⟩
  have hslln := ProbabilityTheory.strong_law_ae_real (fun k ω ↦ g (X k ω)) hint
    (fun i j hij ↦ (hindep hij).comp hg_meas hg_meas) (fun k ↦ (hident k).comp hg_meas)
  have hexp : ∫ ω, g (X 0 ω) ∂μ = L := by
    change ∫ ω, (g ∘ X 0) ω ∂μ = L
    rw [Function.comp_def, ← integral_map (hX_meas 0).aemeasurable hg_meas.aestronglyMeasurable,
      hX_law 0, integral_withDensity_ofReal hf_eval.integrable.aemeasurable
        (ae_of_all _ hf_eval.nonneg),
      hmul_eq, integral_indicator hB_meas]
  filter_upwards [hslln] with ω hω
  rw [hexp] at hω
  have havg : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g (X i ω)) atTop (𝓝 L) := by
    simpa only [div_eq_inv_mul] using hω
  exact ⟨havg, tendsto_second_half_sum_of_tendsto_avg havg⟩

private lemma abs_inv_mul_sum_log_sub_split_le {m : ℕ} (hm : 1 ≤ m) {a b δ : ℝ}
    {Y : ℕ → ℝ} (hY : ∀ i, Y i ∈ Set.Icc a b) {g f : ℝ → ℝ} {m_low M_hi m₀ M₀ η : ℝ}
    (hm_low : 0 < m_low) (hm₀ : 0 < m₀) (hη : 0 ≤ η)
    (hg_bdd : ∀ x ∈ Set.Icc a b, m_low ≤ g x ∧ g x ≤ M_hi)
    (hf_bdd : ∀ x ∈ Set.Icc a b, m₀ ≤ f x ∧ f x ≤ M₀)
    (hunif : ∀ x ∈ Set.Icc (a + δ) (b - δ), |g x - f x| ≤ min m_low m₀ * η) :
    (m : ℝ)⁻¹ * |∑ i ∈ Finset.range m, (log (g (Y i)) - log (f (Y i)))| ≤
      η + (max |log m_low| |log M_hi| + max |log m₀| |log M₀|) *
        ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
          (Set.Icc a b \ Set.Icc (a + δ) (b - δ)).indicator (fun _ ↦ (1 : ℝ)) (Y i)) := by
  set B : Set ℝ := Set.Icc a b \ Set.Icc (a + δ) (b - δ)
  set C : ℝ := max |log m_low| |log M_hi| + max |log m₀| |log M₀|
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_min_pos : 0 < min m_low m₀ := lt_min hm_low hm₀
  have hpt : ∀ i ∈ Finset.range m,
      |log (g (Y i)) - log (f (Y i))| ≤ η + C * B.indicator (fun _ ↦ (1 : ℝ)) (Y i) := by
    intro i _
    have hYi : Y i ∈ Set.Icc a b := hY i
    by_cases hint : Y i ∈ Set.Icc (a + δ) (b - δ)
    · have hnotB : Y i ∉ B := fun h ↦ h.2 hint
      rw [Set.indicator_of_notMem hnotB, mul_zero, add_zero]
      calc |log (g (Y i)) - log (f (Y i))|
          ≤ |g (Y i) - f (Y i)| / min m_low m₀ :=
            abs_log_sub_log_le_div hm_min_pos
              ((min_le_left _ _).trans (hg_bdd _ hYi).1)
              ((min_le_right _ _).trans (hf_bdd _ hYi).1)
        _ ≤ (min m_low m₀ * η) / min m_low m₀ :=
            div_le_div_of_nonneg_right (hunif _ hint) hm_min_pos.le
        _ = η := mul_div_cancel_left₀ η hm_min_pos.ne'
    · have hB : Y i ∈ B := ⟨hYi, hint⟩
      rw [Set.indicator_of_mem hB, mul_one]
      have hlg : |log (g (Y i))| ≤ max |log m_low| |log M_hi| :=
        abs_log_le_max_of_mem_Icc hm_low (hg_bdd _ hYi).1 (hg_bdd _ hYi).2
      have hlf : |log (f (Y i))| ≤ max |log m₀| |log M₀| :=
        abs_log_le_max_of_mem_Icc hm₀ (hf_bdd _ hYi).1 (hf_bdd _ hYi).2
      have hsub : |log (g (Y i)) - log (f (Y i))| ≤ |log (g (Y i))| + |log (f (Y i))| :=
        abs_sub _ _
      linarith
  have hsum : |∑ i ∈ Finset.range m, (log (g (Y i)) - log (f (Y i)))| ≤
      (m : ℝ) * η + C * ∑ i ∈ Finset.range m, B.indicator (fun _ ↦ (1 : ℝ)) (Y i) := by
    calc |∑ i ∈ Finset.range m, (log (g (Y i)) - log (f (Y i)))|
        ≤ ∑ i ∈ Finset.range m, |log (g (Y i)) - log (f (Y i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range m, (η + C * B.indicator (fun _ ↦ (1 : ℝ)) (Y i)) :=
          Finset.sum_le_sum hpt
      _ = (m : ℝ) * η + C * ∑ i ∈ Finset.range m, B.indicator (fun _ ↦ (1 : ℝ)) (Y i) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
  calc (m : ℝ)⁻¹ * |∑ i ∈ Finset.range m, (log (g (Y i)) - log (f (Y i)))|
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) * η +
          C * ∑ i ∈ Finset.range m, B.indicator (fun _ ↦ (1 : ℝ)) (Y i)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    _ = η + C * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, B.indicator (fun _ ↦ (1 : ℝ)) (Y i)) := by
        rw [mul_add, inv_mul_cancel_left₀ hm_pos.ne' η, mul_left_comm]

private lemma abs_split_sub_lt {m : ℕ} (hm : 1 ≤ m) {a b δ : ℝ}
    {Y : ℕ → ℝ} (hY : ∀ i, Y i ∈ Set.Icc a b) {g f : ℝ → ℝ} {m_low M_hi m₀ M₀ L ρ ε : ℝ}
    (hm_low : 0 < m_low) (hm₀ : 0 < m₀) (hε : 0 < ε)
    (hg_bdd : ∀ x ∈ Set.Icc a b, m_low ≤ g x ∧ g x ≤ M_hi)
    (hf_bdd : ∀ x ∈ Set.Icc a b, m₀ ≤ f x ∧ f x ≤ M₀)
    (hunif : ∀ x ∈ Set.Icc (a + δ) (b - δ), |g x - f x| ≤ min m_low m₀ * (ε / 4))
    (hCL_lt : (max |log m_low| |log M_hi| + max |log m₀| |log M₀|) * L < ε / 4)
    (hCρ_le : (max |log m_low| |log M_hi| + max |log m₀| |log M₀|) * ρ ≤ ε / 4)
    (hfreq : (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
      (Set.Icc a b \ Set.Icc (a + δ) (b - δ)).indicator (fun _ ↦ (1 : ℝ)) (Y i) < L + ρ) :
    |(-(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, log (g (Y i))) -
      (-(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, log (f (Y i)))| < ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set C : ℝ := max |log m_low| |log M_hi| + max |log m₀| |log M₀|
  have hC_nn : 0 ≤ C :=
    add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) ((abs_nonneg _).trans (le_max_left _ _))
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hm_pos)]
  have hle := abs_inv_mul_sum_log_sub_split_le hm hY hm_low hm₀ (by positivity)
    hg_bdd hf_bdd hunif
  have hC_bound : C * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
      (Set.Icc a b \ Set.Icc (a + δ) (b - δ)).indicator (fun _ ↦ (1 : ℝ)) (Y i)) ≤
      C * L + C * ρ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hfreq.le hC_nn
  have hsum_lt : C * L + C * ρ < ε / 4 + ε / 4 := add_lt_add_of_lt_of_le hCL_lt hCρ_le
  have h1 : (m : ℝ)⁻¹ * |∑ i ∈ Finset.range m, (log (g (Y i)) - log (f (Y i)))| ≤
      ε / 4 + (C * L + C * ρ) := hle.trans (add_le_add le_rfl hC_bound)
  linarith

private lemma tendsto_crossFittedCondEntropy_sub_oracle_zero_det {Z : Type*} {a b M_eval : ℝ}
    (hM_eval_pos : 0 < M_eval) {f : ℝ → Z → ℝ} {z : Z} {m₀ M₀ : ℝ}
    (hbdd : IsBoundedCondDensityOn f (fun _ ↦ Set.Icc a b) z m₀ M₀)
    {X : ℕ → ℝ} (hX : ∀ i, X i ∈ Set.Icc a b) {f_hat₁ f_hat₂ : ℕ → ℝ → Z → ℝ} {m_low M_hi : ℝ}
    (hm_low : 0 < m_low) {δ L : ℕ → ℝ} (hδ_bound : ∀ k : ℕ, δ k ≤ ((k : ℝ) + 1)⁻¹)
    (hL_nn : ∀ k : ℕ, 0 ≤ L k) (hL_le : ∀ k : ℕ, L k ≤ 2 * M_eval * δ k)
    (hb₁ : ∀ᶠ m in atTop, ∀ x ∈ Set.Icc a b, m_low ≤ f_hat₁ m x z ∧ f_hat₁ m x z ≤ M_hi)
    (hb₂ : ∀ᶠ m in atTop, ∀ x ∈ Set.Icc a b, m_low ≤ f_hat₂ m x z ∧ f_hat₂ m x z ≤ M_hi)
    (hu₁ : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a + δ k) (b - δ k), |f_hat₁ m x z - f x z| < ε)
    (hu₂ : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a + δ k) (b - δ k), |f_hat₂ m x z - f x z| < ε)
    (hfreq : ∀ k : ℕ,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        (Set.Icc a b \ Set.Icc (a + δ k) (b - δ k)).indicator (fun _ ↦ (1 : ℝ)) (X i))
        atTop (𝓝 (L k)) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        (Set.Icc a b \ Set.Icc (a + δ k) (b - δ k)).indicator (fun _ ↦ (1 : ℝ)) (X (m + i)))
        atTop (𝓝 (L k))) :
    Tendsto (fun m : ℕ ↦
      crossFittedCondEntropy m X (f_hat₁ m) (f_hat₂ m) z -
        crossFittedCondEntropy m X f f z) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := max |log m_low| |log M_hi| + max |log m₀| |log M₀|
  have hC_nn : 0 ≤ C :=
    add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) ((abs_nonneg _).trans (le_max_left _ _))
  have hC1_pos : 0 < C + 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * M_eval * (C + 1) / ε)
  have hδk_lt : δ k < ε / (8 * M_eval * (C + 1)) := by
    have hk1 : 8 * M_eval * (C + 1) / ε < (k : ℝ) + 1 := by linarith
    have hpos_num : 0 < 8 * M_eval * (C + 1) := by positivity
    have hinv : ((k : ℝ) + 1)⁻¹ < ε / (8 * M_eval * (C + 1)) := by
      rw [← inv_div (8 * M_eval * (C + 1)) ε]
      exact inv_strictAnti₀ (div_pos hpos_num hε) hk1
    exact (hδ_bound k).trans_lt hinv
  have hCL_lt : C * L k < ε / 4 := by
    have h1 : 2 * M_eval * δ k * (C + 1) < ε / 4 := by
      have hmul := mul_lt_mul_of_pos_left hδk_lt (by positivity : 0 < 2 * M_eval * (C + 1))
      have hsimp : 2 * M_eval * (C + 1) * (ε / (8 * M_eval * (C + 1))) = ε / 4 := by
        field_simp [hM_eval_pos.ne', hC1_pos.ne']; ring
      linarith
    have h2 : C * L k ≤ (C + 1) * (2 * M_eval * δ k) :=
      mul_le_mul (by linarith) (hL_le k) (hL_nn k) hC1_pos.le
    linarith
  let B_k : Set ℝ := Set.Icc a b \ Set.Icc (a + δ k) (b - δ k)
  let ρ : ℝ := ε / (4 * (C + 1))
  have hρ_pos : 0 < ρ := by positivity
  have hmin_pos : 0 < min m_low m₀ := lt_min hm_low hbdd.m₀_pos
  have hCρ_le : C * ρ ≤ ε / 4 := by
    have h1 : C * ρ ≤ (C + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ_pos.le
    have h2 : (C + 1) * ρ = ε / 4 := by
      dsimp only [ρ]; field_simp [hC1_pos.ne']
    linarith
  have hfreq₁ : ∀ᶠ m : ℕ in atTop,
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, B_k.indicator (fun _ ↦ (1 : ℝ)) (X i) < L k + ρ := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (hfreq k).1 ρ hρ_pos)] with m hm
    have hdist : |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, B_k.indicator (fun _ ↦ (1 : ℝ)) (X i) -
        L k| < ρ := by simpa only [Real.dist_eq] using hm
    linarith [(abs_sub_lt_iff.mp hdist).1]
  have hfreq₂ : ∀ᶠ m : ℕ in atTop,
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, B_k.indicator (fun _ ↦ (1 : ℝ)) (X (m + i)) <
        L k + ρ := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (hfreq k).2 ρ hρ_pos)] with m hm
    have hdist : |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, B_k.indicator (fun _ ↦ (1 : ℝ)) (X (m + i)) -
        L k| < ρ := by simpa only [Real.dist_eq] using hm
    linarith [(abs_sub_lt_iff.mp hdist).1]
  have hev : ∀ᶠ m : ℕ in atTop,
      |crossFittedCondEntropy m X (f_hat₁ m) (f_hat₂ m) z -
        crossFittedCondEntropy m X f f z| < ε := by
    filter_upwards [Filter.eventually_ge_atTop 1, hb₁, hb₂,
      hu₁ k (min m_low m₀ * (ε / 4)) (mul_pos hmin_pos (by positivity)),
      hu₂ k (min m_low m₀ * (ε / 4)) (mul_pos hmin_pos (by positivity)),
      hfreq₁, hfreq₂] with m hm hb₁' hb₂' hu₁' hu₂' hf₁ hf₂
    have hsplit₁ : |splitCondEntropy1 m X (f_hat₂ m) z - splitCondEntropy1 m X f z| < ε := by
      rw [splitCondEntropy1_def, splitCondEntropy1_def]
      exact abs_split_sub_lt (Y := X) (g := fun x ↦ f_hat₂ m x z) (f := fun x ↦ f x z)
        hm hX hm_low hbdd.m₀_pos hε hb₂' (fun x hx ↦ hbdd.2.2 x hx)
        (fun x hx ↦ (hu₂' x hx).le) hCL_lt hCρ_le hf₁
    have hsplit₂ : |splitCondEntropy2 m X (f_hat₁ m) z - splitCondEntropy2 m X f z| < ε := by
      rw [splitCondEntropy2_def, splitCondEntropy2_def]
      exact abs_split_sub_lt (Y := fun i ↦ X (m + i)) (g := fun x ↦ f_hat₁ m x z)
        (f := fun x ↦ f x z) hm (fun i ↦ hX (m + i)) hm_low hbdd.m₀_pos hε hb₁'
        (fun x hx ↦ hbdd.2.2 x hx) (fun x hx ↦ (hu₁' x hx).le) hCL_lt hCρ_le hf₂
    rw [crossFittedCondEntropy_def, crossFittedCondEntropy_def]
    have hrew : 2⁻¹ * (splitCondEntropy1 m X (f_hat₂ m) z + splitCondEntropy2 m X (f_hat₁ m) z) -
        2⁻¹ * (splitCondEntropy1 m X f z + splitCondEntropy2 m X f z) =
        2⁻¹ * ((splitCondEntropy1 m X (f_hat₂ m) z - splitCondEntropy1 m X f z) +
          (splitCondEntropy2 m X (f_hat₁ m) z - splitCondEntropy2 m X f z)) := by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith [abs_add_le
      (splitCondEntropy1 m X (f_hat₂ m) z - splitCondEntropy1 m X f z)
      (splitCondEntropy2 m X (f_hat₁ m) z - splitCondEntropy2 m X f z)]
  exact Filter.eventually_atTop.mp (hev.mono fun _ hm ↦ by simpa only [Real.dist_eq, sub_zero])

/-- **Interior-uniform estimator-minus-oracle consistency bridge**: for any pairwise-independent
evaluation sample $X_k$ drawn from a bounded probability density $f_{\mathrm{eval}}$ supported on
$[a, b]$ ($a < b$), any target conditional density $f(\cdot \mid \mathbf{z})$ bounded in
$[m_0, M_0]$ on $[a, b]$, and any pair of split estimators $\hat{f}_1, \hat{f}_2$ that are
uniformly consistent almost surely on every interior subinterval $[a + \delta, b - \delta]$ and
eventually uniformly bounded in $[m_{\mathrm{low}}, M_{\mathrm{hi}}]$ ($0 < m_{\mathrm{low}}$) on
$[a, b]$, the difference between the estimated and oracle cross-fitted conditional entropy
estimators converges almost surely to $0$. -/
theorem tendsto_crossFittedCondEntropy_sub_oracle_zero_of_interior_unif_ae {Ω Z : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {a b : ℝ} (hab : a < b) {f_eval : ℝ → ℝ} {M_eval : ℝ}
    (hf_eval : IsCondDensityOn (fun x (_ : Unit) ↦ f_eval x) (fun _ ↦ Set.Icc a b) ())
    (hM_eval_pos : 0 < M_eval) (hf_eval_ub : ∀ x ∈ Set.Icc a b, f_eval x ≤ M_eval)
    {f : ℝ → Z → ℝ} {z : Z} {m₀ M₀ : ℝ}
    (hbdd : IsBoundedCondDensityOn f (fun _ ↦ Set.Icc a b) z m₀ M₀)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (f_eval x)))
    {f_hat₁ f_hat₂ : ℕ → Ω → ℝ → Z → ℝ} {m_low M_hi : ℝ} (hm_low : 0 < m_low)
    (hhat₁_int : ∀ δ > 0, a + δ ≤ b - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a + δ) (b - δ), |f_hat₁ m ω x z - f x z| < ε)
    (hhat₂_int : ∀ δ > 0, a + δ ≤ b - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a + δ) (b - δ), |f_hat₂ m ω x z - f x z| < ε)
    (hhat₁_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc a b, m_low ≤ f_hat₁ m ω x z ∧ f_hat₁ m ω x z ≤ M_hi)
    (hhat₂_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc a b, m_low ≤ f_hat₂ m ω x z ∧ f_hat₂ m ω x z ≤ M_hi) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) z -
        crossFittedCondEntropy m (fun k ↦ X k ω) f f z) atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun k ↦ min ((b - a) / 4) (((k : ℝ) + 1)⁻¹)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦
    lt_min (by linarith) (inv_pos.mpr (by positivity))
  have hδ_le : ∀ k : ℕ, a + δ k ≤ b - δ k := fun k ↦ by
    have h1 : δ k ≤ (b - a) / 4 := min_le_left _ _
    linarith
  let B : ℕ → Set ℝ := fun k ↦ Set.Icc a b \ Set.Icc (a + δ k) (b - δ k)
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun _ ↦
    measurableSet_Icc.diff measurableSet_Icc
  let L : ℕ → ℝ := fun k ↦ ∫ x in B k, f_eval x
  have hmem_ae : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω ∈ Set.Icc a b :=
    ae_forall_mem_Icc_of_withDensity hf_eval hX_meas hX_law
  have hhat₁_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a + δ k) (b - δ k), |f_hat₁ m ω x z - f x z| < ε :=
    ae_all_iff.mpr fun k ↦ hhat₁_int (δ k) (hδ_pos k) (hδ_le k)
  have hhat₂_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a + δ k) (b - δ k), |f_hat₂ m ω x z - f x z| < ε :=
    ae_all_iff.mpr fun k ↦ hhat₂_int (δ k) (hδ_pos k) (hδ_le k)
  have hfreq_all : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        (B k).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) atTop (𝓝 (L k)) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        (B k).indicator (fun _ ↦ (1 : ℝ)) (X (m + i) ω)) atTop (𝓝 (L k)) :=
    ae_all_iff.mpr fun k ↦ tendsto_boundary_freq_ae hf_eval hX_meas hindep hX_law (hB_meas k)
  filter_upwards [hmem_ae, hhat₁_bdd, hhat₂_bdd, hhat₁_all, hhat₂_all, hfreq_all] with
    ω hω_mem hω_b₁ hω_b₂ hω_u₁ hω_u₂ hω_freq
  exact tendsto_crossFittedCondEntropy_sub_oracle_zero_det hM_eval_pos hbdd hω_mem hm_low
    (fun k ↦ min_le_right _ _)
    (fun k ↦ setIntegral_nonneg (hB_meas k) fun x _ ↦ hf_eval.nonneg x)
    (fun k ↦ boundary_setIntegral_le hf_eval hM_eval_pos hf_eval_ub (hδ_pos k))
    hω_b₁ hω_b₂ hω_u₁ hω_u₂ hω_freq

/-- **Repaired strong consistency of `crossFittedCondEntropy` under interior-uniform consistency**:
under pairwise-independent conditional observations $X_k \sim f_X(\cdot \mid \mathbf{z})$ on
$[a, b]$ ($a < b$) with bounded conditional density $f_X(\cdot \mid \mathbf{z}) \in [m_0, M_0]$, if
the split estimators $\hat{f}_1, \hat{f}_2$ are uniformly consistent almost surely on every interior
subinterval $[a + \delta, b - \delta]$ and eventually uniformly bounded in
$[m_{\mathrm{low}}, M_{\mathrm{hi}}]$ ($0 < m_{\mathrm{low}}$) on $[a, b]$, then
`crossFittedCondEntropy` converges almost surely to `condDiffEntropy f_X (fun _ ↦ Set.Icc a b) z`.
-/
theorem tendsto_crossFittedCondEntropy_ae_of_interior_unif {Ω Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b : ℝ} (hab : a < b) {f_X : ℝ → Z → ℝ} {z : Z} {m₀ M₀ : ℝ}
    (hf : IsCondDensityOn f_X (fun _ ↦ Set.Icc a b) z)
    (hbdd : IsBoundedCondDensityOn f_X (fun _ ↦ Set.Icc a b) z m₀ M₀)
    (hf_meas : Measurable (fun x ↦ f_X x z)) {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (f_X x z)))
    {f_hat₁ f_hat₂ : ℕ → Ω → ℝ → Z → ℝ} {m_low M_hi : ℝ} (hm_low : 0 < m_low)
    (hhat₁_int : ∀ δ > 0, a + δ ≤ b - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a + δ) (b - δ), |f_hat₁ m ω x z - f_X x z| < ε)
    (hhat₂_int : ∀ δ > 0, a + δ ≤ b - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a + δ) (b - δ), |f_hat₂ m ω x z - f_X x z| < ε)
    (hhat₁_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc a b, m_low ≤ f_hat₁ m ω x z ∧ f_hat₁ m ω x z ≤ M_hi)
    (hhat₂_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc a b, m_low ≤ f_hat₂ m ω x z ∧ f_hat₂ m ω x z ≤ M_hi) :
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) z) atTop
      (𝓝 (condDiffEntropy f_X (fun _ ↦ Set.Icc a b) z)) := by
  have horacle := tendsto_crossFittedCondEntropy_true_ae hf hbdd hf_meas hX_meas hindep hX_law
  have hf_eval : IsCondDensityOn (fun x (_ : Unit) ↦ f_X x z) (fun _ ↦ Set.Icc a b) () :=
    ⟨hf.measurableSet, hf.nonneg, fun _ hx ↦ hf.eq_zero_of_notMem hx,
      hf.integrable, hf.setIntegral_eq_one⟩
  have hM₀_pos : 0 < M₀ := hbdd.m₀_pos.trans_le hbdd.2.1
  have hdiff := tendsto_crossFittedCondEntropy_sub_oracle_zero_of_interior_unif_ae hab hf_eval
    hM₀_pos (fun _ hx ↦ hbdd.ge_of_mem hx) hbdd hX_meas hindep hX_law hm_low
    hhat₁_int hhat₂_int hhat₁_bdd hhat₂_bdd
  filter_upwards [horacle, hdiff] with ω hω_or hω_diff
  simpa only [sub_add_cancel, zero_add] using hω_diff.add hω_or.2.2

/-- **Strong consistency of `crossFittedCondAsymmetry` under interior-uniform consistency**:
under conditional sampling $X_k \sim f_X(\cdot \mid \mathbf{z})$ on $[a_X, b_X]$ and
$Y_k \sim f_Y(\cdot \mid \mathbf{z})$ on $[a_Y, b_Y]$, interior-uniform almost-sure consistency and
boundary-safe uniform bounds for the split conditional density estimators imply almost-sure
convergence of `crossFittedCondAsymmetry` to `pointwiseCondAsymmetry`. -/
theorem tendsto_crossFittedCondAsymmetry_ae_of_interior_unif {Ω Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a_X b_X a_Y b_Y : ℝ} (hab_X : a_X < b_X) (hab_Y : a_Y < b_Y)
    {f_X f_Y : ℝ → Z → ℝ} {z : Z} {m₀_X M₀_X m₀_Y M₀_Y : ℝ}
    (hf_X : IsCondDensityOn f_X (fun _ ↦ Set.Icc a_X b_X) z)
    (hbdd_X : IsBoundedCondDensityOn f_X (fun _ ↦ Set.Icc a_X b_X) z m₀_X M₀_X)
    (hf_X_meas : Measurable (fun x ↦ f_X x z))
    (hf_Y : IsCondDensityOn f_Y (fun _ ↦ Set.Icc a_Y b_Y) z)
    (hbdd_Y : IsBoundedCondDensityOn f_Y (fun _ ↦ Set.Icc a_Y b_Y) z m₀_Y M₀_Y)
    (hf_Y_meas : Measurable (fun y ↦ f_Y y z))
    {X Y : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep_X : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hindep_Y : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (f_X x z)))
    (hY_law : ∀ k, μ.map (Y k) = volume.withDensity (fun y ↦ ENNReal.ofReal (f_Y y z)))
    {f_X₁ f_X₂ f_Y₁ f_Y₂ : ℕ → Ω → ℝ → Z → ℝ} {m_low_X M_hi_X m_low_Y M_hi_Y : ℝ}
    (hm_low_X : 0 < m_low_X) (hm_low_Y : 0 < m_low_Y)
    (hX₁_int : ∀ δ > 0, a_X + δ ≤ b_X - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a_X + δ) (b_X - δ), |f_X₁ m ω x z - f_X x z| < ε)
    (hX₂_int : ∀ δ > 0, a_X + δ ≤ b_X - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (a_X + δ) (b_X - δ), |f_X₂ m ω x z - f_X x z| < ε)
    (hX₁_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc a_X b_X, m_low_X ≤ f_X₁ m ω x z ∧ f_X₁ m ω x z ≤ M_hi_X)
    (hX₂_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc a_X b_X, m_low_X ≤ f_X₂ m ω x z ∧ f_X₂ m ω x z ≤ M_hi_X)
    (hY₁_int : ∀ δ > 0, a_Y + δ ≤ b_Y - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ y ∈ Set.Icc (a_Y + δ) (b_Y - δ), |f_Y₁ m ω y z - f_Y y z| < ε)
    (hY₂_int : ∀ δ > 0, a_Y + δ ≤ b_Y - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ y ∈ Set.Icc (a_Y + δ) (b_Y - δ), |f_Y₂ m ω y z - f_Y y z| < ε)
    (hY₁_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ y ∈ Set.Icc a_Y b_Y, m_low_Y ≤ f_Y₁ m ω y z ∧ f_Y₁ m ω y z ≤ M_hi_Y)
    (hY₂_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ y ∈ Set.Icc a_Y b_Y, m_low_Y ≤ f_Y₂ m ω y z ∧ f_Y₂ m ω y z ≤ M_hi_Y) :
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondAsymmetry m (fun k ↦ X k ω) (fun k ↦ Y k ω)
        (f_X₁ m ω) (f_X₂ m ω) (f_Y₁ m ω) (f_Y₂ m ω) z) atTop
      (𝓝 (pointwiseCondAsymmetry f_X (fun _ ↦ Set.Icc a_X b_X)
        f_Y (fun _ ↦ Set.Icc a_Y b_Y) z)) := by
  have hX := tendsto_crossFittedCondEntropy_ae_of_interior_unif hab_X hf_X hbdd_X hf_X_meas
    hX_meas hindep_X hX_law hm_low_X hX₁_int hX₂_int hX₁_bdd hX₂_bdd
  have hY := tendsto_crossFittedCondEntropy_ae_of_interior_unif hab_Y hf_Y hbdd_Y hf_Y_meas
    hY_meas hindep_Y hY_law hm_low_Y hY₁_int hY₂_int hY₁_bdd hY₂_bdd
  filter_upwards [hX, hY] with ω hωX hωY
  rw [pointwiseCondAsymmetry_def]
  exact hωX.sub hωY

/-- **Generalized erratum convergence theorem for interior-uniformly consistent estimators**: under
pairwise-independent marginal observations $X_k \sim \mathcal{U}(0, 1)$, for every $z \in [0, 1]$
with $z \ne \frac{1}{2}$ and any split conditional density estimators $\hat{f}_1, \hat{f}_2$ that
converge uniformly on every interior subinterval $[\delta, 1 - \delta]$ ($\delta > 0$) to
`errataCondDensity · z` almost surely and remain eventually uniformly bounded in
$[m_{\mathrm{low}}, M_{\mathrm{hi}}]$ ($0 < m_{\mathrm{low}}$) on $[0, 1]$, the unweighted
cross-fitted estimator converges almost surely to
$-\int_0^1 \log(\mathrm{errataCondDensity}(x, z))\,\mathrm{d}x \ne H(X \mid Z = z)$. -/
theorem errata_tendsto_crossFittedCondEntropy_marginal_ne_of_interior_unif {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hz_ne : z ≠ 2⁻¹)
    (hX_meas : ∀ k, Measurable (X k)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦
      ENNReal.ofReal (uniformCondDensity 0 1 x)))
    {f_hat₁ f_hat₂ : ℕ → Ω → ℝ → ℝ → ℝ} {m_low M_hi : ℝ} (hm_low : 0 < m_low)
    (hhat₁_int : ∀ δ > 0, δ ≤ 1 - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc δ (1 - δ), |f_hat₁ m ω x z - errataCondDensity x z| < ε)
    (hhat₂_int : ∀ δ > 0, δ ≤ 1 - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc δ (1 - δ), |f_hat₂ m ω x z - errataCondDensity x z| < ε)
    (hhat₁_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, m_low ≤ f_hat₁ m ω x z ∧ f_hat₁ m ω x z ≤ M_hi)
    (hhat₂_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, m_low ≤ f_hat₂ m ω x z ∧ f_hat₂ m ω x z ≤ M_hi) :
    (∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) z) atTop
      (𝓝 (-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z)))) ∧
    (∀ᵐ ω ∂μ, ¬ Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) z) atTop
      (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) z))) := by
  have horacle :=
    (errata_tendsto_crossFittedCondEntropy_marginal_ne hz hz_ne hX_meas hindep hX_law).1
  have hunif_base := isCondDensityOn_uniform_Icc_zero_one z
  have hf_eval : IsCondDensityOn (fun x (_ : Unit) ↦ uniformCondDensity 0 1 x)
      (fun _ ↦ Set.Icc (0 : ℝ) 1) () :=
    ⟨hunif_base.measurableSet, hunif_base.nonneg, fun _ hx ↦ hunif_base.eq_zero_of_notMem hx,
      hunif_base.integrable, hunif_base.setIntegral_eq_one⟩
  have hf_eval_ub : ∀ x ∈ Set.Icc (0 : ℝ) 1, uniformCondDensity 0 1 x ≤ 1 := fun x hx ↦ by
    rw [uniformCondDensity_of_mem zero_lt_one hx, sub_zero, inv_one]
  have hdiff := tendsto_crossFittedCondEntropy_sub_oracle_zero_of_interior_unif_ae
    (a := (0 : ℝ)) (b := 1) zero_lt_one hf_eval zero_lt_one hf_eval_ub
    (isBoundedCondDensityOn_errataCondDensity hz) hX_meas hindep hX_law hm_low
    (fun δ hδ hle ↦ by simpa only [zero_add] using hhat₁_int δ hδ (by linarith))
    (fun δ hδ hle ↦ by simpa only [zero_add] using hhat₂_int δ hδ (by linarith))
    hhat₁_bdd hhat₂_bdd
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) z) atTop
      (𝓝 (-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z))) := by
    filter_upwards [horacle, hdiff] with ω hω_or hω_diff
    simpa only [sub_add_cancel, zero_add] using hω_diff.add hω_or
  refine ⟨hae_lim, ?_⟩
  filter_upwards [hae_lim] with ω hω hcontra
  exact errata_unweighted_limit_ne_condDiffEntropy hz hz_ne (tendsto_nhds_unique hω hcontra)

/-! ### Canonical Nadaraya–Watson Bridge and Normalization -/

/-- Over any contiguous index block `Finset.Ico a (a + m)`, for a symmetric covariate kernel `W`
and positive bandwidth `h > 0`, `nwCondDensity` coincides pointwise with the canonical
`PaperLib` Nadaraya–Watson kernel regression estimator
`ProbabilityTheory.nadarayaWatsonEstimator` applied to responses
`i ↦ scaledKernel K b (X (a + i) - x)` and covariates `i ↦ Z (a + i)`. -/
theorem nwCondDensity_Ico_eq_nadarayaWatsonEstimator (K W : ℝ → ℝ) (b : ℝ) {h : ℝ}
    (hW_sym : ∀ u, W (-u) = W u) (hh : 0 < h) (a m : ℕ) (X Z : ℕ → ℝ) (x z : ℝ) :
    nwCondDensity K W b h (Finset.Ico a (a + m)) X Z x z =
      ProbabilityTheory.nadarayaWatsonEstimator W h
        (fun i : Fin m ↦ Z (a + i))
        (fun i : Fin m ↦ ProbabilityTheory.scaledKernel K b (X (a + i) - x)) z := by
  have hW_abs : ∀ u : ℝ, W (|u| / h) = W (u / h) := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, neg_div, hW_sym]
  have hD_eq : nwMarginalDensity W h (Finset.Ico a (a + m)) Z z =
      ((m : ℝ)⁻¹ * h⁻¹) * nadarayaWatsonDenom W h (fun i : Fin m ↦ Z (a + i)) z := by
    rw [nwMarginalDensity_apply, nadarayaWatsonDenom_apply, Nat.card_Ico,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      Fin.sum_univ_eq_sum_range (fun k ↦ W (dist z (Z (a + k)) / h)) m, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : W (dist z (Z (a + i)) / h) = W ((Z (a + i) - z) / h) := by
      rw [Real.dist_eq, abs_sub_comm, hW_abs]
    rw [scaledKernel_apply, hi]
  have hJ_eq : nwJointDensity K W b h (Finset.Ico a (a + m)) X Z x z =
      ((m : ℝ)⁻¹ * h⁻¹) *
        ∑ i : Fin m, W (dist z (Z (a + i)) / h) * scaledKernel K b (X (a + i) - x) := by
    rw [nwJointDensity_apply, Nat.card_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      Fin.sum_univ_eq_sum_range (fun k ↦ W (dist z (Z (a + k)) / h) * scaledKernel K b (X (a +
        k) - x)) m,
      mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : W (dist z (Z (a + i)) / h) = W ((Z (a + i) - z) / h) := by
      rw [Real.dist_eq, abs_sub_comm, hW_abs]
    rw [scaledKernel_apply W, hi]; ring
  by_cases hD : nadarayaWatsonDenom W h (fun i : Fin m ↦ Z (a + i)) z = 0
  · rw [nwCondDensity_apply, hD_eq, hD, mul_zero, div_zero,
      nadarayaWatsonEstimator_of_denom_eq_zero _ hD]
  · have hm_ne : m ≠ 0 := by
      intro hm0; subst hm0; exact hD (by simp [nadarayaWatsonDenom_apply])
    have hc_ne : (m : ℝ)⁻¹ * h⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hm_ne)) (inv_ne_zero hh.ne')
    rw [nwCondDensity_apply, hJ_eq, hD_eq, mul_div_mul_left _ _ hc_ne,
      nadarayaWatsonEstimator_of_denom_ne_zero _ hD]

/-- Whenever the Nadaraya–Watson marginal covariate density denominator is nonzero, `nwCondDensity`
integrates to `1` over `ℝ` for every density kernel `K` and positive bandwidth `b > 0`. -/
theorem integral_nwCondDensity_eq_one {K W : ℝ → ℝ} (hK : ProbabilityTheory.IsDensityKernel K)
    {b : ℝ} (hb : 0 < b) (h : ℝ) (I : Finset ℕ) (X Z : ℕ → ℝ) (z : ℝ)
    (hne : nwMarginalDensity W h I Z z ≠ 0) :
    ∫ x, nwCondDensity K W b h I X Z x z = 1 := by
  have hterm_int : ∀ i,
      Integrable (fun x ↦ scaledKernel K b (X i - x) * scaledKernel W h (Z i - z)) volume :=
    fun i ↦ ((integrable_scaledKernel hK.integrable hb).comp_sub_left (X i)).mul_const _
  have hterm_val : ∀ i,
      ∫ x, scaledKernel K b (X i - x) * scaledKernel W h (Z i - z) =
        scaledKernel W h (Z i - z) := fun i ↦ by
    rw [integral_mul_const, integral_sub_left_eq_self (fun u ↦ scaledKernel K b u) volume (X i),
      integral_scaledKernel K hb, hK.integral_eq_one, one_mul]
  have hsum : ∀ s : Finset ℕ,
      Integrable (fun x ↦ ∑ i ∈ s, scaledKernel K b (X i - x) * scaledKernel W h (Z i - z))
        volume ∧
      ∫ x, (∑ i ∈ s, scaledKernel K b (X i - x) * scaledKernel W h (Z i - z)) =
        ∑ i ∈ s, scaledKernel W h (Z i - z) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hterm_int a).add ih.1, by rw [integral_add (hterm_int a) ih.1, hterm_val a, ih.2]⟩
  have hrew : (fun x ↦ nwCondDensity K W b h I X Z x z) =
      fun x ↦ ((I.card : ℝ)⁻¹ *
          ∑ i ∈ I, scaledKernel K b (X i - x) * scaledKernel W h (Z i - z)) /
        nwMarginalDensity W h I Z z := funext fun _ ↦ rfl
  rw [hrew, integral_div, integral_const_mul, (hsum I).2, ← nwMarginalDensity_apply, div_self hne]

/-! ### End-to-End Repaired Strong Consistency with Nadaraya–Watson KCDE -/

/-- **End-to-end repaired strong consistency of `crossFittedCondEntropy` with Nadaraya–Watson
KCDE**: given i.i.d. joint training pairs `(X_tr k, Z_tr k)` with joint density
`f_XZ (x, w) = f_X x w * f_Z w`, pairwise-independent conditional evaluation observations
`X_ev k ~ f_X(· | z)` supported on `[lo, hi]`, symmetric compactly supported Lipschitz density
kernels `K, W`, and a strongly consistent bandwidth pair `(b, h)`, the cross-fitted conditional
entropy estimator built from the two split Nadaraya–Watson estimators on `Finset.Ico 0 m` and
`Finset.Ico m (m + m)` converges almost surely to `condDiffEntropy f_X (fun _ ↦ Set.Icc lo hi) z`.
-/
theorem tendsto_crossFittedCondEntropy_nwCondDensity_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {lo hi r R m₀ M₀ M_fZ M_K M_W L_K : ℝ}
    (hlo : lo < hi) (hr : 0 < r) (hR : 0 < R) (hm₀ : 0 < m₀)
    (hM_K : 0 < M_K) (hM_W : 0 < M_W) (hL_K : 0 < L_K)
    {X_tr Z_tr X_ev : ℕ → Ω → ℝ}
    (hXtr_meas : ∀ k, Measurable (X_tr k)) (hZtr_meas : ∀ k, Measurable (Z_tr k))
    (hXZ_indep : iIndepFun (fun k ω ↦ (X_tr k ω, Z_tr k ω)) μ)
    (hXev_meas : ∀ k, Measurable (X_ev k))
    (hXev_indep : Pairwise fun i j ↦ IndepFun (X_ev i) (X_ev j) μ)
    {f_XZ : ℝ × ℝ → ℝ} {f_X : ℝ → ℝ → ℝ} {f_Z : ℝ → ℝ}
    (hfXZ_meas : Measurable f_XZ) (hfXZ_nn : ∀ p, 0 ≤ f_XZ p)
    (hfXZ_int : Integrable f_XZ (volume.prod volume))
    (hfXZ_one : ∫ p, f_XZ p ∂(volume.prod volume) = 1)
    (hfXZ_factor : ∀ x w, f_XZ (x, w) = f_X x w * f_Z w)
    (hXZ_law : ∀ k, μ.map (fun ω ↦ (X_tr k ω, Z_tr k ω)) =
      (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f_XZ p))
    (hZ_law : ∀ k, μ.map (Z_tr k) = volume.withDensity fun w ↦ ENNReal.ofReal (f_Z w))
    {z : ℝ} (hf_X : IsCondDensityOn f_X (fun _ ↦ Set.Icc lo hi) z)
    (hfX_meas : Measurable (fun x ↦ f_X x z))
    (hXev_law : ∀ k, μ.map (X_ev k) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x z))
    (hfX_bnd : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∈ Set.Icc lo hi,
      m₀ ≤ f_X x w ∧ f_X x w ≤ M₀)
    (hfX_zero : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∉ Set.Icc lo hi, f_X x w = 0)
    (hfXZ_cont : ContinuousOn f_XZ (Set.Icc lo hi ×ˢ Set.Icc (z - r / 2) (z + r / 2)))
    (hfZ_meas : Measurable f_Z) (hfZ_nn : ∀ w, 0 ≤ f_Z w) (hfZ_le : ∀ w, f_Z w ≤ M_fZ)
    (hfZ_cont : ContinuousAt f_Z z) (hfZ_pos : 0 < f_Z z)
    {K W : ℝ → ℝ} (hK_meas : Measurable K) (hW_meas : Measurable W)
    (hK_kern : IsDensityKernel K) (hW_kern : IsDensityKernel W)
    (hK_sym : ∀ u, K (-u) = K u) (hW_sym : ∀ u, W (-u) = W u)
    (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, R < |u| → K u = 0) (hW_supp : ∀ u, R < |u| → W u = 0)
    {b h : ℕ → ℝ} (hbw : IsStronglyConsistentBandwidthPair b h) :
    let f_hat₁ : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω x w ↦
      nwCondDensity K W (b m) (h m) (Finset.Ico 0 m) (fun k ↦ X_tr k ω) (fun k ↦ Z_tr k ω) x w
    let f_hat₂ : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω x w ↦
      nwCondDensity K W (b m) (h m) (Finset.Ico m (m + m))
        (fun k ↦ X_tr k ω) (fun k ↦ Z_tr k ω) x w
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X_ev k ω) (f_hat₁ m ω) (f_hat₂ m ω) z) atTop
      (𝓝 (condDiffEntropy f_X (fun _ ↦ Set.Icc lo hi) z)) := by
  intro f_hat₁ f_hat₂
  have hz_mem : z ∈ Set.Ioo (z - r) (z + r) := ⟨by linarith, by linarith⟩
  have hm₀_le_M₀ : m₀ ≤ M₀ := by
    have h := hfX_bnd z hz_mem lo ⟨le_rfl, hlo.le⟩; exact h.1.trans h.2
  have hbdd : IsBoundedCondDensityOn f_X (fun _ ↦ Set.Icc lo hi) z m₀ M₀ :=
    ⟨hm₀, hm₀_le_M₀, fun x hx ↦ hfX_bnd z hz_mem x hx⟩
  have hhat₁_int : ∀ δ > 0, lo + δ ≤ hi - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (lo + δ) (hi - δ), |f_hat₁ m ω x z - f_X x z| < ε := fun δ hδ _ ↦ by
    simpa only [f_hat₁, zero_add] using
      tendsto_nwCondDensity_interior_uniform_ae (fun _ ↦ 0) hlo hδ hr hR hm₀ hM_K hM_W hL_K
        hXtr_meas hZtr_meas hXZ_indep hfXZ_meas hfXZ_nn hfXZ_int hfXZ_one hfXZ_factor hXZ_law
        hZ_law hfX_bnd hfXZ_cont hfZ_meas hfZ_nn hfZ_le hfZ_cont hfZ_pos hK_meas hW_meas hK_kern
        hW_kern hW_sym hK_le hW_le hK_lip hK_supp hW_supp hbw
  have hhat₂_int : ∀ δ > 0, lo + δ ≤ hi - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (lo + δ) (hi - δ), |f_hat₂ m ω x z - f_X x z| < ε := fun δ hδ _ ↦
    tendsto_nwCondDensity_interior_uniform_ae (fun m ↦ m) hlo hδ hr hR hm₀ hM_K hM_W hL_K
      hXtr_meas hZtr_meas hXZ_indep hfXZ_meas hfXZ_nn hfXZ_int hfXZ_one hfXZ_factor hXZ_law
      hZ_law hfX_bnd hfXZ_cont hfZ_meas hfZ_nn hfZ_le hfZ_cont hfZ_pos hK_meas hW_meas hK_kern
      hW_kern hW_sym hK_le hW_le hK_lip hK_supp hW_supp hbw
  have hhat₁_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc lo hi, m₀ / 4 ≤ f_hat₁ m ω x z ∧ f_hat₁ m ω x z ≤ 2 * M₀ := by
    simpa only [f_hat₁, zero_add] using
      eventually_nwCondDensity_bounds_ae (fun _ ↦ 0) hlo hr hR hm₀ hM_K hM_W hL_K hXtr_meas
        hZtr_meas hXZ_indep hfXZ_meas hfXZ_nn hfXZ_int hfXZ_one hfXZ_factor hXZ_law hZ_law
        hfX_bnd hfX_zero hfZ_meas hfZ_nn hfZ_le hfZ_cont hfZ_pos hK_meas hW_meas hK_kern hW_kern
        hK_sym hW_sym hK_le hW_le hK_lip hK_supp hW_supp hbw
  have hhat₂_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc lo hi, m₀ / 4 ≤ f_hat₂ m ω x z ∧ f_hat₂ m ω x z ≤ 2 * M₀ :=
    eventually_nwCondDensity_bounds_ae (fun m ↦ m) hlo hr hR hm₀ hM_K hM_W hL_K hXtr_meas
      hZtr_meas hXZ_indep hfXZ_meas hfXZ_nn hfXZ_int hfXZ_one hfXZ_factor hXZ_law hZ_law
      hfX_bnd hfX_zero hfZ_meas hfZ_nn hfZ_le hfZ_cont hfZ_pos hK_meas hW_meas hK_kern hW_kern
      hK_sym hW_sym hK_le hW_le hK_lip hK_supp hW_supp hbw
  exact tendsto_crossFittedCondEntropy_ae_of_interior_unif hlo hf_X hbdd hfX_meas hXev_meas
    hXev_indep hXev_law (by positivity : (0 : ℝ) < m₀ / 4) hhat₁_int hhat₂_int hhat₁_bdd hhat₂_bdd

/-- **End-to-end repaired strong consistency of `crossFittedCondAsymmetry` with Nadaraya–Watson
KCDE**: combining `tendsto_crossFittedCondEntropy_nwCondDensity_ae` for `X` on `[lo_X, hi_X]` and
`Y` on `[lo_Y, hi_Y]` yields almost-sure convergence of the two-split Nadaraya–Watson cross-fitted
asymmetry estimator to `pointwiseCondAsymmetry`. -/
theorem tendsto_crossFittedCondAsymmetry_nwCondDensity_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {lo_X hi_X lo_Y hi_Y r R m₀_X M₀_X m₀_Y M₀_Y M_fZ M_K M_W L_K : ℝ}
    (hlo_X : lo_X < hi_X) (hlo_Y : lo_Y < hi_Y) (hr : 0 < r) (hR : 0 < R)
    (hm₀_X : 0 < m₀_X) (hm₀_Y : 0 < m₀_Y) (hM_K : 0 < M_K) (hM_W : 0 < M_W) (hL_K : 0 < L_K)
    {X_tr Y_tr Z_tr X_ev Y_ev : ℕ → Ω → ℝ}
    (hXtr_meas : ∀ k, Measurable (X_tr k)) (hYtr_meas : ∀ k, Measurable (Y_tr k))
    (hZtr_meas : ∀ k, Measurable (Z_tr k))
    (hXZ_indep : iIndepFun (fun k ω ↦ (X_tr k ω, Z_tr k ω)) μ)
    (hYZ_indep : iIndepFun (fun k ω ↦ (Y_tr k ω, Z_tr k ω)) μ)
    (hXev_meas : ∀ k, Measurable (X_ev k)) (hYev_meas : ∀ k, Measurable (Y_ev k))
    (hXev_indep : Pairwise fun i j ↦ IndepFun (X_ev i) (X_ev j) μ)
    (hYev_indep : Pairwise fun i j ↦ IndepFun (Y_ev i) (Y_ev j) μ)
    {f_XZ f_YZ : ℝ × ℝ → ℝ} {f_X f_Y : ℝ → ℝ → ℝ} {f_Z : ℝ → ℝ}
    (hfXZ_meas : Measurable f_XZ) (hfXZ_nn : ∀ p, 0 ≤ f_XZ p)
    (hfXZ_int : Integrable f_XZ (volume.prod volume))
    (hfXZ_one : ∫ p, f_XZ p ∂(volume.prod volume) = 1)
    (hfXZ_factor : ∀ x w, f_XZ (x, w) = f_X x w * f_Z w)
    (hXZ_law : ∀ k, μ.map (fun ω ↦ (X_tr k ω, Z_tr k ω)) =
      (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f_XZ p))
    (hfYZ_meas : Measurable f_YZ) (hfYZ_nn : ∀ p, 0 ≤ f_YZ p)
    (hfYZ_int : Integrable f_YZ (volume.prod volume))
    (hfYZ_one : ∫ p, f_YZ p ∂(volume.prod volume) = 1)
    (hfYZ_factor : ∀ y w, f_YZ (y, w) = f_Y y w * f_Z w)
    (hYZ_law : ∀ k, μ.map (fun ω ↦ (Y_tr k ω, Z_tr k ω)) =
      (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f_YZ p))
    (hZ_law : ∀ k, μ.map (Z_tr k) = volume.withDensity fun w ↦ ENNReal.ofReal (f_Z w))
    {z : ℝ} (hf_X : IsCondDensityOn f_X (fun _ ↦ Set.Icc lo_X hi_X) z)
    (hfX_meas : Measurable (fun x ↦ f_X x z))
    (hXev_law : ∀ k, μ.map (X_ev k) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x z))
    (hfX_bnd : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∈ Set.Icc lo_X hi_X,
      m₀_X ≤ f_X x w ∧ f_X x w ≤ M₀_X)
    (hfX_zero : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∉ Set.Icc lo_X hi_X, f_X x w = 0)
    (hfXZ_cont : ContinuousOn f_XZ (Set.Icc lo_X hi_X ×ˢ Set.Icc (z - r / 2) (z + r / 2)))
    (hf_Y : IsCondDensityOn f_Y (fun _ ↦ Set.Icc lo_Y hi_Y) z)
    (hfY_meas : Measurable (fun y ↦ f_Y y z))
    (hYev_law : ∀ k, μ.map (Y_ev k) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y z))
    (hfY_bnd : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ y ∈ Set.Icc lo_Y hi_Y,
      m₀_Y ≤ f_Y y w ∧ f_Y y w ≤ M₀_Y)
    (hfY_zero : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ y ∉ Set.Icc lo_Y hi_Y, f_Y y w = 0)
    (hfYZ_cont : ContinuousOn f_YZ (Set.Icc lo_Y hi_Y ×ˢ Set.Icc (z - r / 2) (z + r / 2)))
    (hfZ_meas : Measurable f_Z) (hfZ_nn : ∀ w, 0 ≤ f_Z w) (hfZ_le : ∀ w, f_Z w ≤ M_fZ)
    (hfZ_cont : ContinuousAt f_Z z) (hfZ_pos : 0 < f_Z z)
    {K W : ℝ → ℝ} (hK_meas : Measurable K) (hW_meas : Measurable W)
    (hK_kern : IsDensityKernel K) (hW_kern : IsDensityKernel W)
    (hK_sym : ∀ u, K (-u) = K u) (hW_sym : ∀ u, W (-u) = W u)
    (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, R < |u| → K u = 0) (hW_supp : ∀ u, R < |u| → W u = 0)
    {b h : ℕ → ℝ} (hbw : IsStronglyConsistentBandwidthPair b h) :
    let f_X₁ : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω x w ↦
      nwCondDensity K W (b m) (h m) (Finset.Ico 0 m) (fun k ↦ X_tr k ω) (fun k ↦ Z_tr k ω) x w
    let f_X₂ : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω x w ↦
      nwCondDensity K W (b m) (h m) (Finset.Ico m (m + m))
        (fun k ↦ X_tr k ω) (fun k ↦ Z_tr k ω) x w
    let f_Y₁ : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω y w ↦
      nwCondDensity K W (b m) (h m) (Finset.Ico 0 m) (fun k ↦ Y_tr k ω) (fun k ↦ Z_tr k ω) y w
    let f_Y₂ : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω y w ↦
      nwCondDensity K W (b m) (h m) (Finset.Ico m (m + m))
        (fun k ↦ Y_tr k ω) (fun k ↦ Z_tr k ω) y w
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondAsymmetry m (fun k ↦ X_ev k ω) (fun k ↦ Y_ev k ω)
        (f_X₁ m ω) (f_X₂ m ω) (f_Y₁ m ω) (f_Y₂ m ω) z) atTop
      (𝓝 (pointwiseCondAsymmetry f_X (fun _ ↦ Set.Icc lo_X hi_X)
        f_Y (fun _ ↦ Set.Icc lo_Y hi_Y) z)) := by
  intro f_X₁ f_X₂ f_Y₁ f_Y₂
  have hX := tendsto_crossFittedCondEntropy_nwCondDensity_ae hlo_X hr hR hm₀_X hM_K hM_W hL_K
    hXtr_meas hZtr_meas hXZ_indep hXev_meas hXev_indep hfXZ_meas hfXZ_nn hfXZ_int hfXZ_one
    hfXZ_factor hXZ_law hZ_law hf_X hfX_meas hXev_law hfX_bnd hfX_zero hfXZ_cont hfZ_meas
    hfZ_nn hfZ_le hfZ_cont hfZ_pos hK_meas hW_meas hK_kern hW_kern hK_sym hW_sym hK_le hW_le
    hK_lip hK_supp hW_supp hbw
  have hY := tendsto_crossFittedCondEntropy_nwCondDensity_ae hlo_Y hr hR hm₀_Y hM_K hM_W hL_K
    hYtr_meas hZtr_meas hYZ_indep hYev_meas hYev_indep hfYZ_meas hfYZ_nn hfYZ_int hfYZ_one
    hfYZ_factor hYZ_law hZ_law hf_Y hfY_meas hYev_law hfY_bnd hfY_zero hfYZ_cont hfZ_meas
    hfZ_nn hfZ_le hfZ_cont hfZ_pos hK_meas hW_meas hK_kern hW_kern hK_sym hW_sym hK_le hW_le
    hK_lip hK_supp hW_supp hbw
  filter_upwards [hX, hY] with ω hωX hωY
  rw [pointwiseCondAsymmetry_def]
  exact hωX.sub hωY

/-! ### End-to-End Concrete Equation (7) Marginal-Sample Disproof and Joint Witness -/

private lemma measurable_uniformCondDensity_zero_one :
    Measurable (uniformCondDensity 0 1) := by
  have heq : uniformCondDensity 0 1 = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [uniformCondDensity_of_mem zero_lt_one hx, sub_zero, inv_one, Set.indicator_of_mem hx]
    · rw [uniformCondDensity_of_notMem hx, Set.indicator_of_notMem hx]
  rw [heq]; exact measurable_const.indicator measurableSet_Icc

private lemma measurable_errataJointDensity_local : Measurable errataJointDensity := by
  have heq : errataJointDensity = (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (fun p : ℝ × ℝ ↦ 1 + (p.2 - 2⁻¹) * (p.1 - 2⁻¹)) := by
    ext ⟨x, w⟩; by_cases hw : w ∈ Set.Icc (0 : ℝ) 1
    · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [errataJointDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hw h),
          errataCondDensity_of_mem hx w, Set.indicator_of_mem (Set.mem_prod.mpr ⟨hx, hw⟩)]
      · rw [errataJointDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hw h),
          errataCondDensity_of_notMem hx w,
          Set.indicator_of_notMem (fun h ↦ hx (Set.mem_prod.mp h).1)]
    · rw [errataJointDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hw),
        Set.indicator_of_notMem (fun h ↦ hw (Set.mem_prod.mp h).2)]
  rw [heq]
  exact (continuous_const.add ((continuous_snd.sub continuous_const).mul
    (continuous_fst.sub continuous_const))).measurable.indicator
      (measurableSet_Icc.prod measurableSet_Icc)

private lemma continuousOn_errataJointDensity_strip {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    let r : ℝ := min z (1 - z)
    ContinuousOn errataJointDensity
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (z - r / 2) (z + r / 2)) := by
  intro r
  have hr : 0 < r := lt_min hz.1 (sub_pos.mpr hz.2)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ 1 + (p.2 - 2⁻¹) * (p.1 - 2⁻¹)) :=
    continuous_const.add ((continuous_snd.sub continuous_const).mul
      (continuous_fst.sub continuous_const))
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  have hp1 : p.1 ∈ Set.Icc (0 : ℝ) 1 := hp.1
  have hr1 : r ≤ z := min_le_left _ _
  have hr2 : r ≤ 1 - z := min_le_right _ _
  have hp2 : p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  rw [errataJointDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h),
    errataCondDensity_of_mem hp1 p.2]

private lemma iIndepFun_comp_measurePreserving {Ω₁ Ω₂ β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {g : Ω₁ → Ω₂} (hg : MeasurePreserving g μ₁ μ₂) {f : ℕ → Ω₂ → β}
    (hf_meas : ∀ k, Measurable (f k)) (hf_indep : iIndepFun f μ₂) :
    iIndepFun (fun k ω ↦ f k (g ω)) μ₁ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf_indep ⊢
  intro S sets hsets
  have hpre : ∀ k, (fun ω ↦ f k (g ω)) ⁻¹' sets k = g ⁻¹' (f k ⁻¹' sets k) := fun _ ↦ rfl
  have hmeas : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ (hf_meas i) (hsets i hi)
  simp_rw [hpre]
  rw [← Set.preimage_iInter₂, hg.measure_preimage hmeas.nullMeasurableSet, hf_indep S hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hg.measure_preimage ((hf_meas i) (hsets i hi)).nullMeasurableSet).symm

/-- **End-to-end concrete marginal-sample disproof of Equation (7) with Nadaraya–Watson KCDE**:
for every interior point `z ∈ Set.Ioo (0 : ℝ) 1` with `z ≠ 2⁻¹`, any i.i.d. joint training sample
`(X_tr, Z_tr)` drawn from `errataJointDensity`, any symmetric compactly supported Lipschitz density
kernels `K, W`, and any strongly consistent bandwidth pair `(b, h)`, the two-split Nadaraya–Watson
cross-fitted estimator evaluated unweighted on `X_tr` converges almost surely to
`-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z)` and almost surely fails to converge to
`condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) z`. -/
theorem errata_tendsto_crossFittedCondEntropy_nwCondDensity_marginal_ne {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {z R M_K M_W L_K : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hz_ne : z ≠ 2⁻¹)
    (hR : 0 < R) (hM_K : 0 < M_K) (hM_W : 0 < M_W) (hL_K : 0 < L_K)
    {X_tr Z_tr : ℕ → Ω → ℝ}
    (hXtr_meas : ∀ k, Measurable (X_tr k)) (hZtr_meas : ∀ k, Measurable (Z_tr k))
    (hXZ_indep : iIndepFun (fun k ω ↦ (X_tr k ω, Z_tr k ω)) μ)
    (hXZ_law : ∀ k, μ.map (fun ω ↦ (X_tr k ω, Z_tr k ω)) =
      (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (errataJointDensity p))
    {K W : ℝ → ℝ} (hK_meas : Measurable K) (hW_meas : Measurable W)
    (hK_kern : IsDensityKernel K) (hW_kern : IsDensityKernel W)
    (hK_sym : ∀ u, K (-u) = K u) (hW_sym : ∀ u, W (-u) = W u)
    (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, R < |u| → K u = 0) (hW_supp : ∀ u, R < |u| → W u = 0)
    {b h : ℕ → ℝ} (hbw : IsStronglyConsistentBandwidthPair b h) :
    let nw₁ : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω x w ↦
      nwCondDensity K W (b m) (h m) (Finset.Ico 0 m) (fun k ↦ X_tr k ω) (fun k ↦ Z_tr k ω) x w
    let nw₂ : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω x w ↦
      nwCondDensity K W (b m) (h m) (Finset.Ico m (m + m))
        (fun k ↦ X_tr k ω) (fun k ↦ Z_tr k ω) x w
    (∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X_tr k ω) (nw₁ m ω) (nw₂ m ω) z) atTop
      (𝓝 (-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z)))) ∧
    (∀ᵐ ω ∂μ, ¬ Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X_tr k ω) (nw₁ m ω) (nw₂ m ω) z) atTop
      (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) z))) := by
  intro nw₁ nw₂
  let r : ℝ := min z (1 - z)
  have hr : 0 < r := lt_min hz.1 (sub_pos.mpr hz.2)
  have hz_icc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have hr_sub : ∀ w ∈ Set.Ioo (z - r) (z + r), w ∈ Set.Icc (0 : ℝ) 1 := fun w hw ↦
    ⟨by linarith [hw.1, min_le_left z (1 - z)], by linarith [hw.2, min_le_right z (1 - z)]⟩
  have hX_indep : Pairwise fun i j ↦ IndepFun (X_tr i) (X_tr j) μ :=
    fun _ _ hij ↦ (hXZ_indep.indepFun hij).comp measurable_fst measurable_fst
  have hX_law : ∀ k, μ.map (X_tr k) =
      volume.withDensity fun x ↦ ENNReal.ofReal (uniformCondDensity 0 1 x) := fun k ↦ by
    change μ.map (Prod.fst ∘ fun ω ↦ (X_tr k ω, Z_tr k ω)) = _
    rw [← Measure.map_map measurable_fst ((hXtr_meas k).prodMk (hZtr_meas k)), hXZ_law k]
    exact map_fst_withDensity_errataJointDensity
  have hZ_law : ∀ k, μ.map (Z_tr k) =
      volume.withDensity fun w ↦ ENNReal.ofReal (uniformCondDensity 0 1 w) := fun k ↦ by
    change μ.map (Prod.snd ∘ fun ω ↦ (X_tr k ω, Z_tr k ω)) = _
    rw [← Measure.map_map measurable_snd ((hXtr_meas k).prodMk (hZtr_meas k)), hXZ_law k]
    exact map_snd_withDensity_errataJointDensity
  have hfZ_nn : ∀ w, 0 ≤ uniformCondDensity 0 1 w :=
    (isCondDensityOn_uniform_Icc_zero_one (0 : ℝ)).nonneg
  have hfZ_le : ∀ w, uniformCondDensity 0 1 w ≤ 1 := fun w ↦ by
    by_cases hw : w ∈ Set.Icc (0 : ℝ) 1
    · rw [uniformCondDensity_of_mem zero_lt_one hw, sub_zero, inv_one]
    · rw [uniformCondDensity_of_notMem hw]; exact zero_le_one
  have hfZ_cont : ContinuousAt (uniformCondDensity 0 1) z :=
    (contDiffAt_uniformCondDensity_of_mem_Ioo hz).continuousAt
  have hfZ_pos : 0 < uniformCondDensity 0 1 z := by
    rw [uniformCondDensity_of_mem zero_lt_one hz_icc, sub_zero, inv_one]; exact zero_lt_one
  have hfX_bnd : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (3 / 4 : ℝ) ≤ errataCondDensity x w ∧ errataCondDensity x w ≤ 5 / 4 :=
    fun w hw x hx ↦ errataCondDensity_bounds hx (hr_sub w hw)
  have hfX_zero : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∉ Set.Icc (0 : ℝ) 1,
      errataCondDensity x w = 0 := fun w _ x hx ↦ errataCondDensity_of_notMem hx w
  have hnw₁_int : ∀ δ > 0, δ ≤ 1 - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc δ (1 - δ), |nw₁ m ω x z - errataCondDensity x z| < ε := fun δ hδ _ ↦ by
    simpa only [nw₁, zero_add] using
      tendsto_nwCondDensity_interior_uniform_ae (fun _ ↦ 0) zero_lt_one hδ hr hR
        (by norm_num : (0 : ℝ) < 3 / 4) hM_K hM_W hL_K hXtr_meas hZtr_meas hXZ_indep
        measurable_errataJointDensity_local errataJointDensity_nonneg integrable_errataJointDensity
        integral_errataJointDensity_eq_one errataJointDensity_eq_mul_uniformCondDensity hXZ_law
        hZ_law hfX_bnd (continuousOn_errataJointDensity_strip hz)
        measurable_uniformCondDensity_zero_one hfZ_nn hfZ_le hfZ_cont hfZ_pos hK_meas hW_meas
        hK_kern hW_kern hW_sym hK_le hW_le hK_lip hK_supp hW_supp hbw
  have hnw₂_int : ∀ δ > 0, δ ≤ 1 - δ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc δ (1 - δ), |nw₂ m ω x z - errataCondDensity x z| < ε := fun δ hδ _ ↦ by
    simpa only [nw₂, zero_add] using
      tendsto_nwCondDensity_interior_uniform_ae (fun m ↦ m) zero_lt_one hδ hr hR
        (by norm_num : (0 : ℝ) < 3 / 4) hM_K hM_W hL_K hXtr_meas hZtr_meas hXZ_indep
        measurable_errataJointDensity_local errataJointDensity_nonneg integrable_errataJointDensity
        integral_errataJointDensity_eq_one errataJointDensity_eq_mul_uniformCondDensity hXZ_law
        hZ_law hfX_bnd (continuousOn_errataJointDensity_strip hz)
        measurable_uniformCondDensity_zero_one hfZ_nn hfZ_le hfZ_cont hfZ_pos hK_meas hW_meas
        hK_kern hW_kern hW_sym hK_le hW_le hK_lip hK_supp hW_supp hbw
  have hnw₁_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, (3 / 4 : ℝ) / 4 ≤ nw₁ m ω x z ∧ nw₁ m ω x z ≤ 2 * (5 / 4 : ℝ) := by
    simpa only [nw₁, zero_add] using
      eventually_nwCondDensity_bounds_ae (fun _ ↦ 0) zero_lt_one hr hR
        (by norm_num : (0 : ℝ) < 3 / 4) hM_K hM_W hL_K hXtr_meas hZtr_meas hXZ_indep
        measurable_errataJointDensity_local errataJointDensity_nonneg integrable_errataJointDensity
        integral_errataJointDensity_eq_one errataJointDensity_eq_mul_uniformCondDensity hXZ_law
        hZ_law hfX_bnd hfX_zero measurable_uniformCondDensity_zero_one hfZ_nn hfZ_le hfZ_cont
        hfZ_pos hK_meas hW_meas hK_kern hW_kern hK_sym hW_sym hK_le hW_le hK_lip hK_supp hW_supp hbw
  have hnw₂_bdd : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, (3 / 4 : ℝ) / 4 ≤ nw₂ m ω x z ∧ nw₂ m ω x z ≤ 2 * (5 / 4 : ℝ) :=
    eventually_nwCondDensity_bounds_ae (fun m ↦ m) zero_lt_one hr hR
      (by norm_num : (0 : ℝ) < 3 / 4) hM_K hM_W hL_K hXtr_meas hZtr_meas hXZ_indep
      measurable_errataJointDensity_local errataJointDensity_nonneg integrable_errataJointDensity
      integral_errataJointDensity_eq_one errataJointDensity_eq_mul_uniformCondDensity hXZ_law
      hZ_law hfX_bnd hfX_zero measurable_uniformCondDensity_zero_one hfZ_nn hfZ_le hfZ_cont
      hfZ_pos hK_meas hW_meas hK_kern hW_kern hK_sym hW_sym hK_le hW_le hK_lip hK_supp hW_supp hbw
  exact errata_tendsto_crossFittedCondEntropy_marginal_ne_of_interior_unif hz_icc hz_ne hXtr_meas
    hX_indep hX_law (by norm_num : (0 : ℝ) < (3 / 4 : ℝ) / 4) hnw₁_int hnw₂_int hnw₁_bdd hnw₂_bdd

/-- **Concrete end-to-end non-vacuity and disproof witness**: on the canonical product probability
space `Ω := (ℕ → ℝ × ℝ) × (ℕ → ℝ)` with `μ := (Measure.infinitePi (fun _ ↦ P_joint)).prod
(Measure.infinitePi (fun _ ↦ P_cond))`, kernels `K = W = tentKernel`, and MSE-optimal bandwidths
`b m = h m = (m + 1) ^ (-1 / 5)` at the interior point `z = 3 / 4`, all hypotheses of
`tendsto_crossFittedCondEntropy_nwCondDensity_ae` hold simultaneously, and for the exact two-split
Nadaraya–Watson estimators `(nw₁, nw₂)`:
(a) unweighted marginal evaluation on `X_tr` almost surely fails to converge to
`condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4)`, while
(b) conditional evaluation on `X_ev` almost surely converges to
`condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4)`. -/
theorem exists_end_to_end_nw_witness :
    let b : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ (-(1 / 5 : ℝ))
    ∃ (μ : Measure ((ℕ → ℝ × ℝ) × (ℕ → ℝ)))
      (X_tr Z_tr X_ev : ℕ → ((ℕ → ℝ × ℝ) × (ℕ → ℝ)) → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ k, Measurable (X_tr k)) ∧ (∀ k, Measurable (Z_tr k)) ∧ (∀ k, Measurable (X_ev k)) ∧
      iIndepFun (fun k ω ↦ (X_tr k ω, Z_tr k ω)) μ ∧
      (Pairwise fun i j ↦ IndepFun (X_ev i) (X_ev j) μ) ∧
      (∀ k, μ.map (fun ω ↦ (X_tr k ω, Z_tr k ω)) =
        (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (errataJointDensity p)) ∧
      (∀ k, μ.map (Z_tr k) =
        volume.withDensity fun w ↦ ENNReal.ofReal (uniformCondDensity 0 1 w)) ∧
      (∀ k, μ.map (X_ev k) =
        volume.withDensity fun x ↦ ENNReal.ofReal (errataCondDensity x (3 / 4))) ∧
      IsCondDensityOn errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4) ∧
      IsBoundedCondDensityOn errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4) (3 / 4) (5 / 4) ∧
      IsSymmetricLipKernelPair tentKernel tentKernel ∧
      IsStronglyConsistentBandwidthPair b b ∧
      (let nw₁ : ℕ → ((ℕ → ℝ × ℝ) × (ℕ → ℝ)) → ℝ → ℝ → ℝ := fun m ω x w ↦
        nwCondDensity tentKernel tentKernel (b m) (b m) (Finset.Ico 0 m)
          (fun k ↦ X_tr k ω) (fun k ↦ Z_tr k ω) x w
       let nw₂ : ℕ → ((ℕ → ℝ × ℝ) × (ℕ → ℝ)) → ℝ → ℝ → ℝ := fun m ω x w ↦
        nwCondDensity tentKernel tentKernel (b m) (b m) (Finset.Ico m (m + m))
          (fun k ↦ X_tr k ω) (fun k ↦ Z_tr k ω) x w
       (∀ᵐ ω ∂μ, ¬ Tendsto (fun m ↦
          crossFittedCondEntropy m (fun k ↦ X_tr k ω) (nw₁ m ω) (nw₂ m ω) (3 / 4)) atTop
          (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4)))) ∧
       (∀ᵐ ω ∂μ, Tendsto (fun m ↦
          crossFittedCondEntropy m (fun k ↦ X_ev k ω) (nw₁ m ω) (nw₂ m ω) (3 / 4)) atTop
          (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4))))) := by
  intro b
  have hz_ioo : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz_icc : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz_ne : (3 / 4 : ℝ) ≠ 2⁻¹ := by norm_num
  have hf_cond := isCondDensityOn_errataCondDensity hz_icc
  have hbdd_cond := isBoundedCondDensityOn_errataCondDensity hz_icc
  let P_joint : Measure (ℝ × ℝ) :=
    (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (errataJointDensity p)
  have : IsProbabilityMeasure P_joint := isProbabilityMeasure_withDensity_errataJointDensity
  let P_cond : Measure ℝ :=
    volume.withDensity fun x ↦ ENNReal.ofReal (errataCondDensity x (3 / 4))
  have : IsProbabilityMeasure P_cond := ⟨by
    have hint_one : ∫ x, errataCondDensity x (3 / 4) = 1 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hx ↦ hf_cond.eq_zero_of_notMem hx), hf_cond.setIntegral_eq_one]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_cond.integrable (ae_of_all _ hf_cond.nonneg),
      hint_one, ENNReal.ofReal_one]⟩
  let μ_tr : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ P_joint
  let μ_ev : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P_cond
  let μ : Measure ((ℕ → ℝ × ℝ) × (ℕ → ℝ)) := μ_tr.prod μ_ev
  let X_tr : ℕ → ((ℕ → ℝ × ℝ) × (ℕ → ℝ)) → ℝ := fun k ω ↦ (ω.1 k).1
  let Z_tr : ℕ → ((ℕ → ℝ × ℝ) × (ℕ → ℝ)) → ℝ := fun k ω ↦ (ω.1 k).2
  let X_ev : ℕ → ((ℕ → ℝ × ℝ) × (ℕ → ℝ)) → ℝ := fun k ω ↦ ω.2 k
  have hXtr_meas : ∀ k, Measurable (X_tr k) := fun k ↦
    measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst)
  have hZtr_meas : ∀ k, Measurable (Z_tr k) := fun k ↦
    measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst)
  have hXev_meas : ∀ k, Measurable (X_ev k) := fun k ↦
    (measurable_pi_apply k).comp measurable_snd
  have hmp_fst : MeasurePreserving Prod.fst μ μ_tr := MeasureTheory.measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd μ μ_ev := MeasureTheory.measurePreserving_snd
  have hXZ_indep_tr : iIndepFun (fun k (ω : ℕ → ℝ × ℝ) ↦ ω k) μ_tr :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_joint)
      (X := fun _ (p : ℝ × ℝ) ↦ p) (fun _ ↦ measurable_id)
  have hXZ_indep : iIndepFun (fun k ω ↦ (X_tr k ω, Z_tr k ω)) μ :=
    iIndepFun_comp_measurePreserving hmp_fst (fun k ↦ measurable_pi_apply k) hXZ_indep_tr
  have hXev_indep_ev : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) μ_ev :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_cond)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hXev_indep : Pairwise fun i j ↦ IndepFun (X_ev i) (X_ev j) μ :=
    fun _ _ hij ↦ (iIndepFun_comp_measurePreserving hmp_snd
      (fun k ↦ measurable_pi_apply k) hXev_indep_ev).indepFun hij
  have hXZ_law : ∀ k, μ.map (fun ω ↦ (X_tr k ω, Z_tr k ω)) = P_joint := fun k ↦ by
    change μ.map (Function.eval k ∘ Prod.fst) = P_joint
    rw [← Measure.map_map (measurable_pi_apply k) measurable_fst, hmp_fst.map_eq]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P_joint) k).map_eq
  have hZ_law : ∀ k, μ.map (Z_tr k) =
      volume.withDensity fun w ↦ ENNReal.ofReal (uniformCondDensity 0 1 w) := fun k ↦ by
    change μ.map (Prod.snd ∘ fun ω ↦ (X_tr k ω, Z_tr k ω)) = _
    rw [← Measure.map_map measurable_snd ((hXtr_meas k).prodMk (hZtr_meas k)), hXZ_law k]
    exact map_snd_withDensity_errataJointDensity
  have hXev_law : ∀ k, μ.map (X_ev k) = P_cond := fun k ↦ by
    change μ.map (Function.eval k ∘ Prod.snd) = P_cond
    rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, hmp_snd.map_eq]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P_cond) k).map_eq
  have hK_meas : Measurable tentKernel :=
    (continuous_const.sup (continuous_const.sub continuous_abs)).measurable
  have hK_le : ∀ u, tentKernel u ≤ 1 := fun u ↦ by
    rw [tentKernel_def]; exact max_le zero_le_one (by linarith [abs_nonneg u])
  have hK_lip : ∀ u v, |tentKernel u - tentKernel v| ≤ 1 * |u - v| := fun u v ↦ by
    simpa only [Real.norm_eq_abs] using abs_tentKernel_sub_le u v
  have hK_supp : ∀ u, (1 : ℝ) < |u| → tentKernel u = 0 := fun u hu ↦
    tentKernel_eq_zero_of_notMem fun h ↦ not_le_of_gt hu (abs_le.mpr h)
  have hbw : IsStronglyConsistentBandwidthPair b b :=
    isStronglyConsistentBandwidthPair_inv_rpow_five
  have hfail := (errata_tendsto_crossFittedCondEntropy_nwCondDensity_marginal_ne hz_ioo hz_ne
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one hXtr_meas hZtr_meas hXZ_indep hXZ_law hK_meas
    hK_meas isDensityKernel_tentKernel isDensityKernel_tentKernel tentKernel_neg tentKernel_neg
    hK_le hK_le hK_lip hK_supp hK_supp hbw).2
  have hfX_meas : Measurable (fun x ↦ errataCondDensity x (3 / 4)) :=
    (measurable_const.add (measurable_const.mul
      (measurable_id.sub measurable_const))).ite measurableSet_Icc measurable_const
  let r : ℝ := min (3 / 4 : ℝ) (1 - (3 / 4 : ℝ))
  have hr : 0 < r := lt_min hz_ioo.1 (sub_pos.mpr hz_ioo.2)
  have hr1 : r ≤ 3 / 4 := min_le_left _ _
  have hr2 : r ≤ 1 - 3 / 4 := min_le_right _ _
  have hfX_bnd : ∀ w ∈ Set.Ioo ((3 / 4 : ℝ) - r) ((3 / 4 : ℝ) + r), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (3 / 4 : ℝ) ≤ errataCondDensity x w ∧ errataCondDensity x w ≤ 5 / 4 := fun w hw x hx ↦
    errataCondDensity_bounds hx ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hfX_zero : ∀ w ∈ Set.Ioo ((3 / 4 : ℝ) - r) ((3 / 4 : ℝ) + r), ∀ x ∉ Set.Icc (0 : ℝ) 1,
      errataCondDensity x w = 0 := fun w _ x hx ↦ errataCondDensity_of_notMem hx w
  have hfZ_nn : ∀ w, 0 ≤ uniformCondDensity 0 1 w :=
    (isCondDensityOn_uniform_Icc_zero_one (0 : ℝ)).nonneg
  have hfZ_le : ∀ w, uniformCondDensity 0 1 w ≤ 1 := fun w ↦ by
    by_cases hw : w ∈ Set.Icc (0 : ℝ) 1
    · rw [uniformCondDensity_of_mem zero_lt_one hw, sub_zero, inv_one]
    · rw [uniformCondDensity_of_notMem hw]; exact zero_le_one
  have hfZ_pos : 0 < uniformCondDensity 0 1 (3 / 4) := by
    rw [uniformCondDensity_of_mem zero_lt_one hz_icc, sub_zero, inv_one]; exact zero_lt_one
  have hconv := tendsto_crossFittedCondEntropy_nwCondDensity_ae zero_lt_one hr zero_lt_one
    (by norm_num : (0 : ℝ) < 3 / 4) zero_lt_one zero_lt_one zero_lt_one hXtr_meas hZtr_meas
    hXZ_indep hXev_meas hXev_indep measurable_errataJointDensity_local errataJointDensity_nonneg
    integrable_errataJointDensity integral_errataJointDensity_eq_one
    errataJointDensity_eq_mul_uniformCondDensity hXZ_law hZ_law hf_cond hfX_meas hXev_law
    hfX_bnd hfX_zero (continuousOn_errataJointDensity_strip hz_ioo)
    measurable_uniformCondDensity_zero_one hfZ_nn hfZ_le
    (contDiffAt_uniformCondDensity_of_mem_Ioo hz_ioo).continuousAt hfZ_pos hK_meas hK_meas
    isDensityKernel_tentKernel isDensityKernel_tentKernel tentKernel_neg tentKernel_neg hK_le
    hK_le hK_lip hK_supp hK_supp hbw
  exact ⟨μ, X_tr, Z_tr, X_ev, inferInstance, hXtr_meas, hZtr_meas, hXev_meas, hXZ_indep,
    hXev_indep, hXZ_law, hZ_law, hXev_law, hf_cond, hbdd_cond, isSymmetricLipKernelPair_tentKernel,
    hbw, hfail, hconv⟩

end Papers.arxiv_2502_10317
end
