module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.SingleBandwidthSpecializations
public import Papers.arxiv_2511_16389.UniformConcentration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniform Almost Complete Convergence Rates for Bias-Reduced Functional Estimators

This module proves the uniform almost complete convergence rates over functional subsets
$S_{\mathcal{E}} \subset \mathcal{E}$ for bias-reduced functional Nadaraya--Watson estimators in
Melanie Birke and Tim Greger, *Bias Reduction for nonparametric Estimators applied to functional
Data Analysis* (`arXiv:2511.16389v1`), building on `Papers.«arxiv-2511.16389».UniformConcentration`
in Lean with standard axioms:

1. **General uniform functional convergence (compiled Theorem 3.10 / Appendix 3.9, `\label{GKT}`)**:
   `uniformRate_biasReducedFunctionalEst`, establishing
   $$\sup_{\chi \in S_{\mathcal{E}}} |\widehat{m}_{\Phi_n, B}(\chi) - m_\Phi(\chi)| =
     O(h_0(n)^2) + \sup_{\chi \in S_{\mathcal{E}}} |R_n(\chi)| +
     O_{\mathrm{a.co.}}\!\left(\sqrt{\frac{\Psi_{S_{\mathcal{E}}}(\log n / n)}{
       n d_{\Phi,n} \ell(h_0(n))}}\right)$$
   via the $T_1 + T_2 + T_3$ decomposition (`\label{ProofGKR}`) and the uniform empirical
   concentration bounds in `UniformConcentration`.
2. **Pointwise-$y$ specializations**: `uniformRate_biasReducedRegEst` (functional regression
   $\widehat{r}_B$), `uniformRate_biasReducedCdfEst_pointwiseY` (conditional CDF
   $\widehat{F}_{Y,B}^{\mathcal{X}}(\cdot, y)$), and
   `uniformRate_biasReducedDensEst_pointwiseY` (conditional density
   $\widehat{f}_{Y,B}^{\mathcal{X}}(\cdot, y)$), together with the shared Parzen--Rosenblatt
   second-order Taylor and conditional moment helpers consumed by `UniformJointRates`.

## Main declarations

* `Papers.«arxiv-2511.16389».condDensity_secondOrder_taylor_bound`,
  `Papers.«arxiv-2511.16389».condDensity_kernel_condExp_bounds`: Parzen--Rosenblatt second-order
  smoothing bias and conditional $m$-th moment bounds.
* `Papers.«arxiv-2511.16389».uniformRate_biasReducedFunctionalEst`: general uniform rate
  (compiled Theorem 3.10 / Appendix 3.9, `\label{GKT}`).
* `Papers.«arxiv-2511.16389».uniformRate_biasReducedRegEst`,
  `Papers.«arxiv-2511.16389».uniformRate_biasReducedCdfEst_pointwiseY`,
  `Papers.«arxiv-2511.16389».uniformRate_biasReducedDensEst_pointwiseY`: specializations at
  fixed $y$ (lines 523--531).

## Source correspondence

* `biasreduct_check.2_eingereicht.tex`, Section 3.4 (lines 488--572)
  and Appendix A.4 (`\label{ProofGKR}`, lines 872--900): conditions $B_0$--$B_3$,
  Theorem `\label{GKT}`, and specializations (lines 523--531).

## Formalization notes

* In `arXiv:2511.16389v1` (line 515), $d_{\Phi,n} = 1/b$ is written in prose before substituting
  into $1 / (n d_{\Phi,n} \ell(h_0))$ (line 520) to yield $1 / (n b \ell(h_0))$ (line 530); the
  scale parameter `d_Φ n` in `uniformRate_biasReducedFunctionalEst` represents the inverse
  variance scale ($1$ for regression/CDF and $b_n$ for conditional density).
* In Condition $B_1$ (lines 493--497), small-ball annulus Lipschitz control
  $L_\chi(h + \delta) - L_\chi(h - \delta) \le C_{\mathrm{ann}} (\delta / h) \ell(h)$ and uniform
  first-order small-ball ratio rate are used implicitly in `\label{ProofGKR}` when $K(1) > 0$
  and are stated explicitly in `UniformSmallBallRegularity` and `UniformFunctionalBiasExpansion`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_16389

/-! ### 1. Private Bias and Taylor Expansion Helpers -/

section Helpers

private lemma summable_of_nonneg_of_eventually_le' {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) (hg : Summable g) : Summable f := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hle
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun k ↦ hf (k + N))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hg))

private lemma le_fold_max_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ι} (hr : r ∈ s) :
    f r ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hr
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hr with rfl | hrs
    · exact le_max_left _ _
    · exact (ih hrs).trans (le_max_right _ _)


/-- Uniform bias-reduction cancellation bound (`T_2(χ) = O(h_0(n)^2)`) under
`UniformFunctionalBiasExpansion` and OLS intercept/orthogonality constraints
`∑ i, g i = 1`, `∑ i, g i * C i = 0`. -/
theorem uniform_bias_bound_T2 {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {S_E : Set E} (hSE_ne : S_E.Nonempty)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallControl P X₀ S_E ℓ ν₀ κ₁ κ₂)
    {mΦ : E → ℝ} (hB0 : UniformFunctionalBiasExpansion P X₀ K S_E mΦ)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0)) :
    ∃ C_T2 ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ χ ∈ S_E,
      (∀ i : Fin B, 0 < ∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) ∧
      |∑ i : Fin B, g i *
        ((∫ ω, mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P)) - mΦ χ| ≤ C_T2 * h₀ n ^ 2 := by
  obtain ⟨_, phi, phi'₀, τ₀, δ₀, M_φ1, M_φ2, C_τ, η_τ,
    hδ₀, hM1, hM2, hCτ, hητ, hB0_pt⟩ := uniformFunctionalBiasExpansion_iff.mp hB0
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1).1
  let C_max : ℝ := Finset.univ.fold max 1 C
  have hC_max_pos : 0 < C_max := zero_lt_one.trans_le (by
    dsimp [C_max]
    induction (Finset.univ : Finset (Fin B)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih)
  have hC_le_max : ∀ i : Fin B, C i ≤ C_max := fun i ↦ by
    have h1 : C i ≤ Finset.univ.fold max 0 C := le_fold_max_zero Finset.univ C (Finset.mem_univ i)
    have h2 : Finset.univ.fold max 0 C ≤ C_max := by
      dsimp [C_max]
      induction (Finset.univ : Finset (Fin B)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha, Finset.fold_insert ha]
        exact max_le_max le_rfl ih
    exact h1.trans h2
  let η : ℝ := min δ₀ η_τ / C_max
  have hη : 0 < η := div_pos (lt_min hδ₀ hητ) hC_max_pos
  let C_T2 : ℝ := ∑ i : Fin B, |g i| * (M_φ1 * C i ^ 2 * C_τ + M_φ2 * C i ^ 2)
  refine ⟨C_T2, Finset.sum_nonneg fun i _ ↦ by positivity [hC_pos i], ?_⟩
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hh₀_tendsto η hη)] with n hn χ hχ
  have hh₀_lt : h₀ n < η := by
    simpa [Real.dist_eq, abs_of_pos (hh₀_pos n)] using hn
  obtain ⟨hrad, hφ1, hφ2, hτ⟩ := hB0_pt χ hχ
  have hμK_pos : ∀ i : Fin B, 0 < ∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P := fun i ↦ by
    obtain ⟨_, hlo, _⟩ := hB1.integral_kernel_sandwich (c_lo := K 1) (c_hi := K 0)
      hK.2.2.1 (fun t ht ↦ hK.bounds_on_Icc ht) (fun t ht ↦ hK.1 t ht) hK.measurable
      hX₀.aemeasurable hχ (mul_pos (hC_pos i) (hh₀_pos n))
    exact (mul_pos (mul_pos hκ₁ hK.2.2.1)
      (hB1.ell_pos hSE_ne (mul_pos (hC_pos i) (hh₀_pos n)))).trans hlo
  refine ⟨hμK_pos, ?_⟩
  have hi_decomp : ∀ i : Fin B,
      (∫ ω, mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) - mΦ χ =
      phi'₀ χ * C i * h₀ n * (kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)) +
      (phi'₀ χ * (C i * h₀ n) *
        ((∫ ω, (‖X₀ ω - χ‖ / (C i * h₀ n)) * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) -
          kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)) +
      (∫ ω, (phi χ ‖X₀ ω - χ‖ - phi'₀ χ * ‖X₀ ω - χ‖) *
        K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P)) := fun i ↦ by
    set hi : ℝ := C i * h₀ n
    have hhi_pos : 0 < hi := mul_pos (hC_pos i) (hh₀_pos n)
    have hhi_lt : hi < min δ₀ η_τ := by
      calc hi ≤ C_max * h₀ n := mul_le_mul_of_nonneg_right (hC_le_max i) (hh₀_pos n).le
        _ < C_max * η := mul_lt_mul_of_pos_left hh₀_lt hC_max_pos
        _ = min δ₀ η_τ := by dsimp [η]; field_simp [hC_max_pos.ne']
    have hN_meas : Measurable (fun ω ↦ ‖X₀ ω - χ‖) :=
      (continuous_sub_right χ).norm.measurable.comp hX₀
    have hK_int : Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / hi)) P :=
      Integrable.of_bound (hK.measurable.comp (hN_meas.div_const hi)).aestronglyMeasurable
        (K 0) (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    have hrad_i := (isCondRadialDiff_iff.mp hrad).2.2 K hK.measurable
      ⟨K 0, fun t ↦ by rw [abs_of_nonneg (hK.nonneg t)]; exact hK.le_zero t⟩
      (fun t ht ↦ hK.1 t (fun hm ↦ ht.not_ge hm.2)) hi hhi_pos
    have h1 : ∫ ω, mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / hi) ∂P =
        mΦ χ * ∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P +
          ∫ ω, phi χ ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / hi) ∂P := by
      have heq : (fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / hi)) =
          (fun ω ↦ mΦ χ * K (‖X₀ ω - χ‖ / hi) +
            (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / hi)) := by ext ω; ring
      rw [heq, integral_add (hK_int.const_mul _) hrad_i.1, integral_const_mul, hrad_i.2]
    have hphi_split : ∫ ω, phi χ ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / hi) ∂P =
        (phi'₀ χ * hi) * ∫ ω, (‖X₀ ω - χ‖ / hi) * K (‖X₀ ω - χ‖ / hi) ∂P +
        ∫ ω, (phi χ ‖X₀ ω - χ‖ - phi'₀ χ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / hi) ∂P := by
      have hint1 : Integrable (fun ω ↦ (‖X₀ ω - χ‖ / hi) * K (‖X₀ ω - χ‖ / hi)) P :=
        hK_int.mono'
          ((hN_meas.div_const hi).mul
            (hK.measurable.comp (hN_meas.div_const hi))).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            by_cases hmem : ‖X₀ ω - χ‖ / hi ∈ Set.Icc (0 : ℝ) 1
            · rw [Real.norm_of_nonneg (mul_nonneg hmem.1 (hK.nonneg _))]
              exact mul_le_of_le_one_left (hK.nonneg _) hmem.2
            · simp [hK.1 _ hmem])
      have hint2 : Integrable (fun ω ↦ (phi χ ‖X₀ ω - χ‖ - phi'₀ χ * ‖X₀ ω - χ‖) *
          K (‖X₀ ω - χ‖ / hi)) P :=
        (hK_int.const_mul (M_φ2 * hi ^ 2)).mono'
          (((hrad.2.1.comp hN_meas).sub (measurable_const.mul hN_meas)).mul
            (hK.measurable.comp (hN_meas.div_const hi))).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
            by_cases hmem : ‖X₀ ω - χ‖ / hi ∈ Set.Icc (0 : ℝ) 1
            · have hdist_le : ‖X₀ ω - χ‖ ≤ hi := (div_le_one hhi_pos).mp hmem.2
              have hs_mem : ‖X₀ ω - χ‖ ∈ Set.Icc (0 : ℝ) δ₀ :=
                ⟨norm_nonneg _, hdist_le.trans (hhi_lt.trans_le (min_le_left _ _)).le⟩
              refine mul_le_mul_of_nonneg_right ((hφ2 _ hs_mem).trans ?_) (hK.nonneg _)
              exact mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [norm_nonneg (X₀ ω - χ)]) hdist_le) hM2
            · simp [hK.1 _ hmem])
      rw [← integral_const_mul, ← integral_add (hint1.const_mul _) hint2]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      field_simp [hhi_pos.ne']; ring
    rw [h1, hphi_split, add_div, add_div, mul_div_cancel_right₀ _ (hμK_pos i).ne', mul_div_assoc]
    dsimp only [hi]
    ring
  have hsum_eq : ∑ i : Fin B, g i *
      ((∫ ω, mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P)) - mΦ χ =
      ∑ i : Fin B, g i *
        (phi'₀ χ * (C i * h₀ n) *
          ((∫ ω, (‖X₀ ω - χ‖ / (C i * h₀ n)) * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
            (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) -
            kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)) +
        (∫ ω, (phi χ ‖X₀ ω - χ‖ - phi'₀ χ * ‖X₀ ω - χ‖) *
          K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P)) := by
    have h0 : mΦ χ = ∑ i : Fin B, g i * mΦ χ := by rw [← Finset.sum_mul, hg_one, one_mul]
    rw [h0, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hi_decomp, mul_add]
    rw [Finset.sum_add_distrib]
    have hcancel : ∑ i : Fin B, g i *
        (phi'₀ χ * C i * h₀ n * (kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ))) = 0 := by
      have heq : ∀ i : Fin B, g i *
          (phi'₀ χ * C i * h₀ n * (kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ))) =
          (g i * C i) * (phi'₀ χ * h₀ n *
            (kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ))) := fun _ ↦ by ring
      simp_rw [heq, ← Finset.sum_mul, hg_orth, zero_mul]
    rw [hcancel, zero_add]
  rw [hsum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set hi : ℝ := C i * h₀ n
  have hhi_pos : 0 < hi := mul_pos (hC_pos i) (hh₀_pos n)
  have hhi_lt : hi < min δ₀ η_τ := by
    calc hi ≤ C_max * h₀ n := mul_le_mul_of_nonneg_right (hC_le_max i) (hh₀_pos n).le
      _ < C_max * η := mul_lt_mul_of_pos_left hh₀_lt hC_max_pos
      _ = min δ₀ η_τ := by dsimp [η]; field_simp [hC_max_pos.ne']
  have hterm1 : |phi'₀ χ * hi *
      ((∫ ω, (‖X₀ ω - χ‖ / hi) * K (‖X₀ ω - χ‖ / hi) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P) -
        kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ))| ≤
      M_φ1 * C i ^ 2 * C_τ * h₀ n ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hhi_pos]
    calc |phi'₀ χ| * hi *
          |(∫ ω, (‖X₀ ω - χ‖ / hi) * K (‖X₀ ω - χ‖ / hi) ∂P) /
            (∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P) -
            kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)|
        ≤ M_φ1 * hi * (C_τ * hi) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hφ1 hhi_pos.le)
            (hτ hi ⟨hhi_pos, hhi_lt.trans_le (min_le_right _ _)⟩) (abs_nonneg _) (by positivity)
      _ = M_φ1 * C i ^ 2 * C_τ * h₀ n ^ 2 := by dsimp [hi]; ring
  have hterm2 : |(∫ ω, (phi χ ‖X₀ ω - χ‖ - phi'₀ χ * ‖X₀ ω - χ‖) *
        K (‖X₀ ω - χ‖ / hi) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P)| ≤ M_φ2 * C i ^ 2 * h₀ n ^ 2 := by
    rw [abs_div, abs_of_pos (hμK_pos i), div_le_iff₀ (hμK_pos i)]
    have hK_int : Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / hi)) P :=
      Integrable.of_bound
        (hK.measurable.comp
          (((continuous_sub_right χ).norm.measurable.comp hX₀).div_const hi)).aestronglyMeasurable
        (K 0) (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    rw [← Real.norm_eq_abs]
    calc ‖∫ ω, (phi χ ‖X₀ ω - χ‖ - phi'₀ χ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / hi) ∂P‖
        ≤ ∫ ω, ‖(phi χ ‖X₀ ω - χ‖ - phi'₀ χ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / hi)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (M_φ2 * hi ^ 2) * K (‖X₀ ω - χ‖ / hi) ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hK_int.const_mul _) (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
          by_cases hmem : ‖X₀ ω - χ‖ / hi ∈ Set.Icc (0 : ℝ) 1
          · have hdist_le : ‖X₀ ω - χ‖ ≤ hi := (div_le_one hhi_pos).mp hmem.2
            have hs_mem : ‖X₀ ω - χ‖ ∈ Set.Icc (0 : ℝ) δ₀ :=
              ⟨norm_nonneg _, hdist_le.trans (hhi_lt.trans_le (min_le_left _ _)).le⟩
            refine mul_le_mul_of_nonneg_right ((hφ2 _ hs_mem).trans ?_) (hK.nonneg _)
            exact mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith [norm_nonneg (X₀ ω - χ)]) hdist_le) hM2
          · simp [hK.1 _ hmem]
      _ = (M_φ2 * C i ^ 2 * h₀ n ^ 2) * ∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P := by
          rw [integral_const_mul]; dsimp [hi]; ring
  rw [abs_mul]
  calc |g i| * |phi'₀ χ * hi *
        ((∫ ω, (‖X₀ ω - χ‖ / hi) * K (‖X₀ ω - χ‖ / hi) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P) -
          kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)) +
      (∫ ω, (phi χ ‖X₀ ω - χ‖ - phi'₀ χ * ‖X₀ ω - χ‖) *
        K (‖X₀ ω - χ‖ / hi) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P)|
      ≤ |g i| * (M_φ1 * C i ^ 2 * C_τ * h₀ n ^ 2 + M_φ2 * C i ^ 2 * h₀ n ^ 2) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)) (abs_nonneg _)
    _ = |g i| * (M_φ1 * C i ^ 2 * C_τ + M_φ2 * C i ^ 2) * h₀ n ^ 2 := by ring

/-- Second-order Taylor smoothing bias bound for a symmetric second-order kernel $K_0$ convolved
with a twice-differentiable density $f(\chi, \cdot)$ having uniformly bounded second derivative
$|\partial_y^2 f(\chi, u)| \le M_{f,2}$. -/
theorem condDensity_secondOrder_taylor_bound {E : Type*}
    {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀)
    {f f' f'' : E → ℝ → ℝ} {M_f2 : ℝ} (_hM_f2 : 0 ≤ M_f2)
    (hf1 : ∀ x u, HasDerivAt (f x) (f' x u) u)
    (hf2 : ∀ x u, HasDerivAt (f' x) (f'' x u) u)
    (hf2_bdd : ∀ x u, |f'' x u| ≤ M_f2)
    {b : ℝ} (hb : 0 < b) (x : E) (y : ℝ) :
    |(∫ u, (b⁻¹ * K₀ ((y - u) / b)) * f x u) - f x y| ≤
      (M_f2 / 2 * ∫ t, t ^ 2 * K₀ t) * b ^ 2 := by
  have hcov : ∫ u, (b⁻¹ * K₀ ((y - u) / b)) * f x u = ∫ t, K₀ t * f x (y - b * t) :=
    (integral_kernel_mul_density_eq K₀ (f x) (y := y) hb).trans
      (integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [mul_comm t b]))
  have htaylor_pt : ∀ t : ℝ,
      |f x (y - b * t) - f x y + (b * t) * f' x y| ≤ (M_f2 / 2) * b ^ 2 * t ^ 2 := fun t ↦ by
    set δ : ℝ := b * t
    have hbound_dir : ∀ (g g' g'' : ℝ → ℝ),
        (∀ u, HasDerivAt g (g' u) u) → (∀ u, HasDerivAt g' (g'' u) u) →
        (∀ u, |g'' u| ≤ M_f2) →
        g (y - δ) - g y + δ * g' y ≤ (M_f2 / 2) * δ ^ 2 := fun g g' g'' hg1 hg2 hg2b ↦ by
      let r : ℝ → ℝ := fun s ↦ g (y - s * δ) - g y + s * δ * g' y - (s ^ 2 / 2) * (M_f2 * δ ^ 2)
      have hr_deriv : ∀ s : ℝ, HasDerivAt r
          (-δ * (g' (y - s * δ) - g' y) - s * (M_f2 * δ ^ 2)) s := fun s ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ y - u * δ) (-δ) s :=
          ((hasDerivAt_const s y).sub ((hasDerivAt_id s).mul_const δ)).congr_deriv (by ring)
        have h1 : HasDerivAt (fun u : ℝ ↦ g (y - u * δ)) (g' (y - s * δ) * (-δ)) s :=
          HasDerivAt.comp s (hg1 (y - s * δ)) hlin
        have h2 : HasDerivAt (fun u : ℝ ↦ u * δ * g' y) (1 * δ * g' y) s :=
          ((hasDerivAt_id s).mul_const δ).mul_const (g' y)
        have h3 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) * (M_f2 * δ ^ 2))
            ((2 * s ^ 1 * 1 / 2) * (M_f2 * δ ^ 2)) s :=
          (((hasDerivAt_id s).pow 2).div_const 2).mul_const _
        exact ((h1.sub_const (g y)).add h2).sub h3 |>.congr_deriv (by ring)
      have hr_anti : AntitoneOn r (Set.Icc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          (fun s _ ↦ (hr_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hr_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
        rw [(hr_deriv s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g')
          (f' := g'') (s := Set.univ) (x := y) (y := y - s * δ)
          (fun u _ ↦ (hg2 u).hasDerivWithinAt) (fun u _ ↦ by simpa [Real.norm_eq_abs] using hg2b u)
          convex_univ trivial trivial
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg,
          abs_mul, abs_of_nonneg hs0] at hmvt
        have hprod : |-δ * (g' (y - s * δ) - g' y)| ≤ s * (M_f2 * δ ^ 2) := by
          rw [abs_mul, abs_neg]
          calc |δ| * |g' (y - s * δ) - g' y| ≤ |δ| * (M_f2 * (s * |δ|)) :=
                mul_le_mul_of_nonneg_left hmvt (abs_nonneg δ)
            _ = s * (M_f2 * (|δ| * |δ|)) := by ring
            _ = s * (M_f2 * δ ^ 2) := by rw [← sq, sq_abs]
        linarith [(abs_le.mp hprod).2]
      have h10 := hr_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      dsimp [r] at h10
      norm_num at h10
      linarith
    have hpos := hbound_dir (f x) (f' x) (f'' x) (hf1 x) (hf2 x) (hf2_bdd x)
    have hneg := hbound_dir (fun u ↦ -f x u) (fun u ↦ -f' x u) (fun u ↦ -f'' x u)
      (fun u ↦ (hf1 x u).neg) (fun u ↦ (hf2 x u).neg) (fun u ↦ by simpa using hf2_bdd x u)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · dsimp [δ] at hneg ⊢
      linarith [show (M_f2 / 2) * (b * t) ^ 2 = (M_f2 / 2) * b ^ 2 * t ^ 2 by ring]
    · dsimp [δ] at hpos ⊢
      linarith [show (M_f2 / 2) * (b * t) ^ 2 = (M_f2 / 2) * b ^ 2 * t ^ 2 by ring]
  have hf_cont : Continuous (f x) := continuous_iff_continuousAt.mpr fun u ↦ (hf1 x u).continuousAt
  have hint_t2 : Integrable (fun t ↦ K₀ t * ((M_f2 / 2) * b ^ 2 * t ^ 2)) volume :=
    ((hK₀.integrable_pow_mul 2).const_mul ((M_f2 / 2) * b ^ 2)).congr
      (.of_forall fun _ ↦ by ring)
  have hint_rem : Integrable (fun t ↦ K₀ t * (f x (y - b * t) - f x y + (b * t) * f' x y)) volume :=
    hint_t2.mono'
      (hK₀.measurable.aestronglyMeasurable.mul
        ((((hf_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))).sub
          continuous_const).add
          ((continuous_const.mul continuous_id).mul continuous_const)).aestronglyMeasurable))
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK₀.2.1 t)]
        exact mul_le_mul_of_nonneg_left (htaylor_pt t) (hK₀.2.1 t))
  have h1 : ∫ t, K₀ t * f x y = f x y := by
    rw [integral_mul_const, hK₀.integral_eq_one, one_mul]
  have h2 : ∫ t, K₀ t * ((b * t) * f' x y) = 0 := by
    have heq : (fun t ↦ K₀ t * ((b * t) * f' x y)) = fun t ↦ (b * f' x y) * (t * K₀ t) := by
      ext t; ring
    have hodd : ∫ t, t * K₀ t = 0 := by
      have hneg : ∫ t, -t * K₀ (-t) = ∫ t, t * K₀ t :=
        integral_neg_eq_self (fun t ↦ t * K₀ t) volume
      have hsym : (fun t ↦ -t * K₀ (-t)) = fun t ↦ -(t * K₀ t) := by
        ext t; rw [hK₀.2.2.1 t]; ring
      rw [hsym, integral_neg] at hneg
      linarith
    rw [heq, integral_const_mul, hodd, mul_zero]
  have hint_lin : Integrable (fun t ↦ K₀ t * ((b * t) * f' x y)) volume :=
    ((hK₀.integrable_pow_mul 1).const_mul (b * f' x y)).congr (.of_forall fun _ ↦ by ring)
  have hdecomp : (∫ t, K₀ t * f x (y - b * t)) - f x y =
      ∫ t, K₀ t * (f x (y - b * t) - f x y + (b * t) * f' x y) := by
    have hint_const : Integrable (fun t ↦ K₀ t * f x y) volume := hK₀.integrable.mul_const (f x y)
    have hint_main : Integrable (fun t ↦ K₀ t * f x (y - b * t)) volume :=
      ((hint_rem.add hint_const).sub hint_lin).congr
        (.of_forall fun t ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hrem_eq : ∫ t, K₀ t * (f x (y - b * t) - f x y + (b * t) * f' x y) =
        ((∫ t, K₀ t * f x (y - b * t)) - ∫ t, K₀ t * f x y) +
          ∫ t, K₀ t * ((b * t) * f' x y) := by
      have heq : (fun t ↦ K₀ t * (f x (y - b * t) - f x y + (b * t) * f' x y)) =
          fun t ↦ (K₀ t * f x (y - b * t) - K₀ t * f x y) + K₀ t * ((b * t) * f' x y) := by
        ext t; ring
      rw [heq, integral_add (f := fun t ↦ K₀ t * f x (y - b * t) - K₀ t * f x y)
        (g := fun t ↦ K₀ t * ((b * t) * f' x y)) (hint_main.sub hint_const) hint_lin,
        integral_sub hint_main hint_const]
    rw [hrem_eq, h1, h2, add_zero]
  rw [hcov, hdecomp, ← Real.norm_eq_abs]
  calc ‖∫ t, K₀ t * (f x (y - b * t) - f x y + (b * t) * f' x y)‖
      ≤ ∫ t, ‖K₀ t * (f x (y - b * t) - f x y + (b * t) * f' x y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, K₀ t * ((M_f2 / 2) * b ^ 2 * t ^ 2) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_t2 (.of_forall fun t ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK₀.2.1 t)]
          exact mul_le_mul_of_nonneg_left (htaylor_pt t) (hK₀.2.1 t))
    _ = (M_f2 / 2 * ∫ t, t ^ 2 * K₀ t) * b ^ 2 := by
        have heq : (fun t ↦ K₀ t * ((M_f2 / 2) * b ^ 2 * t ^ 2)) =
            fun t ↦ ((M_f2 / 2) * b ^ 2) * (t ^ 2 * K₀ t) := by ext t; ring
        rw [heq, integral_const_mul]; ring

end Helpers

/-! ### 2. Uniform Almost Complete Convergence Rates (Theorem 3.9 and Pointwise-`y` Cases) -/

section UniformFunctionalRates

/-- Under $B_1$ and $B_3$, the entropy-to-sample-size ratio
$\Psi_{S_{\mathcal{E}}}(\log n / n) / (n d_n \ell(h_0(n)))$ converges to $0$. -/
theorem tendsto_entropy_div_atTop {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E}
    {S_E : Set E} (hSE_ne : S_E.Nonempty)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P X₀ S_E ℓ ν₀ κ₁ κ₂)
    {h₀ d_n : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n)
    (hd_bds : ∀ᶠ n : ℕ in atTop, 0 < d_n n ∧ d_n n ≤ 1)
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * d_n n * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n) :
    Tendsto (fun n : ℕ ↦ kolmogorovEntropy S_E (Real.log n / n) /
      ((n : ℝ) * d_n n * ℓ (h₀ n))) atTop (𝓝 0) := by
  have hB1_ctrl := (uniformSmallBallRegularity_iff.mp hB1).1
  have hℓ₀_pos : ∀ n, 0 < ℓ (h₀ n) := fun n ↦ hB1_ctrl.ell_pos hSE_ne (hh₀_pos n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) ?_ ?_
  · filter_upwards [hd_bds, eventually_ge_atTop (1 : ℕ)] with n ⟨hd_pos, _⟩ hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact div_nonneg (kolmogorovEntropy_nonneg S_E _) (by positivity [hℓ₀_pos n])
  · filter_upwards [hB3_bounds, hd_bds, eventually_ge_atTop (3 : ℕ)] with
      n ⟨_, hup⟩ ⟨hd_pos, _⟩ hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hden_pos : 0 < (n : ℝ) * d_n n * ℓ (h₀ n) := by positivity [hℓ₀_pos n]
    rw [div_le_iff₀ hden_pos]
    calc kolmogorovEntropy S_E (Real.log n / n)
        ≤ (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n := hup.le
      _ = (Real.log n)⁻¹ * ((n : ℝ) * d_n n * ℓ (h₀ n)) := by ring

/-- Conditional moment bounds ($B_2$) for the conditional CDF indicator
$\Phi_y(u) = \mathbf{1}_{(-\infty, y]}(u)$ with $C_{\Phi,1} = 1$, $M_\Phi = 1$, $v_\Phi = 2$,
and $d_n = 1$. -/
theorem condExp_abs_indicator_Iic_bounds {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀) (y : ℝ) :
    Measurable ((Set.Iic y).indicator (1 : ℝ → ℝ)) ∧
      (P[fun ω ↦ |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| |
        MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P] fun _ ↦ (1 : ℝ)) ∧
      (∀ m : ℕ, 2 ≤ m →
        Integrable (fun ω ↦ |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| ^ m) P ∧
        P[fun ω ↦ |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| ^ m |
          MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P]
            fun _ ↦ (m ! : ℝ) / 2 * (1 / 1) ^ (m - 2) * (2 / 1)) := by
  have hm : MeasurableSpace.comap X₀ inferInstance ≤ mΩ := hX₀.comap_le
  have hΦ_meas : Measurable ((Set.Iic y).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have hpw1 : ∀ ω, |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| ≤ 1 := fun ω ↦ by
    by_cases hy : Y₀ ω ∈ Set.Iic y <;> simp [hy]
  have hint1 : Integrable (fun ω ↦ |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)|) P :=
    Integrable.of_bound
      (continuous_abs.measurable.comp (hΦ_meas.comp hY₀)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpw1 ω)
  have hce1 : P[fun ω ↦ |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| |
      MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
    have hconst : P[fun _ : Ω ↦ (1 : ℝ) | MeasurableSpace.comap X₀ inferInstance] = fun _ ↦ 1 :=
      condExp_const hm 1
    filter_upwards [condExp_mono hint1 (integrable_const 1) (.of_forall hpw1)] with ω hω
    rwa [hconst] at hω
  refine ⟨hΦ_meas, hce1, fun m hm2 ↦ ?_⟩
  have hpwm : ∀ ω, |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| ^ m ≤ 1 := fun ω ↦
    pow_le_one₀ (abs_nonneg _) (hpw1 ω)
  have hintm : Integrable (fun ω ↦ |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| ^ m) P :=
    Integrable.of_bound
      ((continuous_abs.measurable.comp (hΦ_meas.comp hY₀)).pow_const m).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]; exact hpwm ω)
  have hfac : (1 : ℝ) ≤ (m ! : ℝ) / 2 * (1 / 1) ^ (m - 2) * (2 / 1) := by
    have h2 : (2 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le hm2
    simp only [div_one, one_pow, mul_one]
    linarith
  have hcem : P[fun ω ↦ |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| ^ m |
      MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P]
        fun _ ↦ (m ! : ℝ) / 2 * (1 / 1) ^ (m - 2) * (2 / 1) := by
    have hconst : P[fun _ : Ω ↦ (1 : ℝ) | MeasurableSpace.comap X₀ inferInstance] = fun _ ↦ 1 :=
      condExp_const hm 1
    filter_upwards [condExp_mono hintm (integrable_const 1) (.of_forall hpwm)] with ω hω
    rw [hconst] at hω
    exact hω.trans hfac
  exact ⟨hintm, hcem⟩

/-- Conditional moment bounds ($B_2$) for the Parzen--Rosenblatt density kernel transform
$\Phi_{b,y}(u) = b^{-1} K_0((y - u) / b)$ under a uniformly bounded conditional density
$|f(x, u)| \le M_f$, with $C_{\Phi,1} = M_f$, $M_\Phi = M_{K_0}$,
$v_\Phi = 2 M_{K_0} M_f + 1$, and $d_n = b$. -/
theorem condDensity_kernel_condExp_bounds {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (_hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u))
    {M_f M_K0 : ℝ} (hM_f : 0 ≤ M_f) (hf_bdd : ∀ x u, |f x u| ≤ M_f)
    (hM_K0 : 0 ≤ M_K0) (hK₀_bdd : ∀ t, K₀ t ≤ M_K0)
    (y : ℝ) {b : ℝ} (hb : 0 < b) :
    Measurable (fun u ↦ b⁻¹ * K₀ ((y - u) / b)) ∧
      (P[fun ω ↦ |b⁻¹ * K₀ ((y - Y₀ ω) / b)| |
        MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P] fun _ ↦ M_f) ∧
      (∀ m : ℕ, 2 ≤ m →
        Integrable (fun ω ↦ |b⁻¹ * K₀ ((y - Y₀ ω) / b)| ^ m) P ∧
        P[fun ω ↦ |b⁻¹ * K₀ ((y - Y₀ ω) / b)| ^ m |
          MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P]
            fun _ ↦ (m ! : ℝ) / 2 * (M_K0 / b) ^ (m - 2) * ((2 * M_K0 * M_f + 1) / b)) := by
  let Φb : ℝ → ℝ := fun u ↦ b⁻¹ * K₀ ((y - u) / b)
  have hΦ_meas : Measurable Φb :=
    measurable_const.mul (hK₀.measurable.comp ((measurable_const.sub measurable_id).div_const b))
  have hΦ_nn : ∀ u, 0 ≤ Φb u := fun u ↦ mul_nonneg (inv_nonneg.mpr hb.le) (hK₀.2.1 _)
  have hΦ_le : ∀ u, Φb u ≤ M_K0 / b := fun u ↦ by
    dsimp only [Φb]; rw [show M_K0 / b = b⁻¹ * M_K0 by ring]
    exact mul_le_mul_of_nonneg_left (hK₀_bdd _) (inv_nonneg.mpr hb.le)
  have hΦ_int_vol : Integrable Φb volume := by
    have hcov : Integrable (fun t ↦ K₀ t) volume := hK₀.integrable
    have hsc : Integrable (fun z ↦ b⁻¹ * K₀ (z / b)) volume :=
      (MeasureTheory.integrable_comp_mul_left_iff
        (g := fun z ↦ b⁻¹ * K₀ (z / b)) hb.ne').mp
        ((hcov.const_mul b⁻¹).congr (.of_forall fun t ↦ by
          dsimp only; rw [mul_div_cancel_left₀ t hb.ne']))
    simpa [Φb] using hsc.comp_sub_left y
  have hΦ_integral_one : ∫ u, Φb u = 1 := by
    have h1 := integral_kernel_mul_density_eq K₀ (fun _ ↦ (1 : ℝ)) (y := y) hb
    simp only [mul_one] at h1
    exact h1.trans hK₀.integral_eq_one
  have hΦ_abs_int : Integrable (fun ω ↦ |Φb (Y₀ ω)|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp (hΦ_meas.comp hY₀)).aestronglyMeasurable
      (M_K0 / b) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (hΦ_nn _)]; exact hΦ_le _)
  have hcm1 := isCondMeanVersion_of_isCondDensity (P := P) (X₀ := X₀) (Y₀ := Y₀)
    (Φ := fun u ↦ |Φb u|) hf_meas (continuous_abs.measurable.comp hΦ_meas) hΦ_abs_int hcd
  have hce1 :
      P[fun ω ↦ |Φb (Y₀ ω)| | MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P] fun _ ↦ M_f := by
    filter_upwards [hcm1.2.2] with ω hω
    change P[(fun u ↦ |Φb u|) ∘ Y₀ | MeasurableSpace.comap X₀ inferInstance] ω ≤ M_f
    rw [hω]
    dsimp only [Function.comp_apply]
    have hni1 : ‖∫ u, |Φb u| * f (X₀ ω) u‖ ≤ ∫ u, ‖|Φb u| * f (X₀ ω) u‖ :=
      norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hni1
    calc ∫ u, |Φb u| * f (X₀ ω) u
        ≤ ∫ u, ‖|Φb u| * f (X₀ ω) u‖ := (le_abs_self _).trans hni1
      _ ≤ ∫ u, M_f * Φb u := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hΦ_int_vol.const_mul M_f) (.of_forall fun u ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hΦ_nn u), mul_comm]
          exact mul_le_mul_of_nonneg_right (hf_bdd (X₀ ω) u) (hΦ_nn u)
      _ = M_f * ∫ u, Φb u := integral_const_mul _ _
      _ = M_f := by rw [hΦ_integral_one, mul_one]
  refine ⟨hΦ_meas, hce1, fun m hm2 ↦ ?_⟩
  have hintm : Integrable (fun ω ↦ |Φb (Y₀ ω)| ^ m) P :=
    Integrable.of_bound
      ((continuous_abs.measurable.comp (hΦ_meas.comp hY₀)).pow_const m).aestronglyMeasurable
      ((M_K0 / b) ^ m) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m), abs_of_nonneg (hΦ_nn _)]
        exact pow_le_pow_left₀ (hΦ_nn _) (hΦ_le _) m)
  have hcmm := isCondMeanVersion_of_isCondDensity (P := P) (X₀ := X₀) (Y₀ := Y₀)
    (Φ := fun u ↦ |Φb u| ^ m) hf_meas ((continuous_abs.measurable.comp hΦ_meas).pow_const m)
    hintm hcd
  have hcem : P[fun ω ↦ |Φb (Y₀ ω)| ^ m | MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P]
      fun _ ↦ (m ! : ℝ) / 2 * (M_K0 / b) ^ (m - 2) * ((2 * M_K0 * M_f + 1) / b) := by
    filter_upwards [hcmm.2.2] with ω hω
    change P[(fun u ↦ |Φb u| ^ m) ∘ Y₀ | MeasurableSpace.comap X₀ inferInstance] ω ≤ _
    rw [hω]
    dsimp only [Function.comp_apply]
    have hpow_split : (M_K0 / b) ^ (m - 1) * M_f ≤
        (m ! : ℝ) / 2 * (M_K0 / b) ^ (m - 2) * ((2 * M_K0 * M_f + 1) / b) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      have hfac : (1 : ℝ) ≤ (m ! : ℝ) / 2 := by
        have h2 : (2 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le hm2
        linarith
      rw [hm1, pow_succ]
      calc (M_K0 / b) ^ (m - 2) * (M_K0 / b) * M_f
          = 1 * (M_K0 / b) ^ (m - 2) * ((M_K0 * M_f) / b) := by ring
        _ ≤ ((m ! : ℝ) / 2) * (M_K0 / b) ^ (m - 2) * ((2 * M_K0 * M_f + 1) / b) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity))
              (div_le_div_of_nonneg_right (by nlinarith) hb.le) (by positivity) (by positivity)
    have hnim : ‖∫ u, |Φb u| ^ m * f (X₀ ω) u‖ ≤ ∫ u, ‖|Φb u| ^ m * f (X₀ ω) u‖ :=
      norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hnim
    calc ∫ u, |Φb u| ^ m * f (X₀ ω) u
        ≤ ∫ u, ‖|Φb u| ^ m * f (X₀ ω) u‖ := (le_abs_self _).trans hnim
      _ ≤ ∫ u, ((M_K0 / b) ^ (m - 1) * M_f) * Φb u := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hΦ_int_vol.const_mul _) (.of_forall fun u ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_of_nonneg (hΦ_nn u)]
          have hm1 : m = (m - 1) + 1 := by omega
          calc Φb u ^ m * |f (X₀ ω) u|
              = (Φb u ^ (m - 1) * Φb u) * |f (X₀ ω) u| := by
                conv_lhs => rw [hm1, pow_succ]
            _ ≤ ((M_K0 / b) ^ (m - 1) * Φb u) * M_f :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (hΦ_nn u) (hΦ_le u) (m - 1)) (hΦ_nn u))
                  (hf_bdd (X₀ ω) u) (abs_nonneg _)
                  (mul_nonneg (pow_nonneg (div_nonneg hM_K0 hb.le) _) (hΦ_nn u))
            _ = ((M_K0 / b) ^ (m - 1) * M_f) * Φb u := by ring
      _ = ((M_K0 / b) ^ (m - 1) * M_f) * ∫ u, Φb u := integral_const_mul _ _
      _ = (M_K0 / b) ^ (m - 1) * M_f := by rw [hΦ_integral_one, mul_one]
      _ ≤ (m ! : ℝ) / 2 * (M_K0 / b) ^ (m - 2) * ((2 * M_K0 * M_f + 1) / b) := hpow_split
  exact ⟨hintm, hcem⟩

/-- Core $T_1 + T_2 + T_3$ uniform almost complete convergence rate for `biasReducedFunctionalEst`
with a uniform conditional bias remainder envelope `|R n x| ≤ C_R * ρ n` near `S_E`. -/
private theorem uniformRate_biasReducedFunctionalEst_of_bound {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0))
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    {mΦ : E → ℝ} {R : ℕ → E → ℝ} {ρ : ℕ → ℝ} (hρ_nn : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hcm : ∀ n, IsCondMeanVersion P (X 0) (fun ω ↦ Φ n (Y 0 ω)) (fun x ↦ mΦ x + R n x))
    (hB0 : UniformFunctionalBiasExpansion P (X 0) K S_E mΦ)
    (hR_dom : ∃ δ_E > 0, ∃ C_R ≥ 0, ∀ᶠ n in atTop,
      ∀ χ ∈ S_E, ∀ x, ‖x - χ‖ ≤ δ_E → |R n x| ≤ C_R * ρ n)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {d_n : ℕ → ℝ} (hd_bds : ∀ᶠ n in atTop, 0 < d_n n ∧ d_n n ≤ 1)
    {C_Φ1 M_Φ v_Φ : ℝ} (hC_Φ1 : 0 ≤ C_Φ1) (hM_Φ : 0 ≤ M_Φ) (hv_Φ : 0 < v_Φ)
    (hB2_first : ∀ᶠ n in atTop,
      P[fun ω ↦ |Φ n (Y 0 ω)| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ C_Φ1)
    (hB2_mom : ∀ᶠ n in atTop, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |Φ n (Y 0 ω)| ^ m) P ∧
      P[fun ω ↦ |Φ n (Y 0 ω)| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ (m ! : ℝ) / 2 * (M_Φ / d_n n) ^ (m - 2) * (v_Φ / d_n n))
    {β : ℝ} (hβ : 1 < β)
    (hB3_sum : Summable (fun n : ℕ ↦ Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * d_n n * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun χ ↦
        |biasReducedFunctionalEst K C g (h₀ n) (Φ n) n X Y χ ω - mΦ χ|) '' S_E))
      (fun n ↦ h₀ n ^ 2 + ρ n +
        Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) /
          ((n : ℝ) * d_n n * ℓ (h₀ n)))) := by
  classical
  obtain ⟨hB1_ctrl, _, hB1_scale⟩ := uniformSmallBallRegularity_iff.mp hB1
  obtain ⟨C_T2, hC_T2, hT2_ev⟩ := uniform_bias_bound_T2 (hX_meas 0) hK hSE_ne
    hB1_ctrl hB0 hC_pos hg_one hg_orth hh₀_pos hh₀_tendsto
  obtain ⟨δ_E, hδ_E, C_R, hC_R, hR_ev⟩ := hR_dom
  let Ψ : ℕ → ℝ := fun n ↦ kolmogorovEntropy S_E (Real.log n / n)
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (Ψ n / ((n : ℝ) * d_n n * ℓ (h₀ n)))
  let w : ℕ → ℝ := fun n ↦ h₀ n ^ 2 + ρ n + u n
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ Real.sqrt_nonneg _
  have h_ratio := tendsto_entropy_div_atTop hSE_ne hB1 hh₀_pos hd_bds hB3_bounds
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp h_ratio
  have hℓ₀_pos : ∀ n, 0 < ℓ (h₀ n) := fun n ↦ hB1_ctrl.ell_pos hSE_ne (hh₀_pos n)
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hK1_pos : 0 < K 1 := hK.2.2.1
  let h_i : Fin B → ℕ → ℝ := fun i n ↦ C i * h₀ n
  have hh_i_pos : ∀ i n, 0 < h_i i n := fun i n ↦ mul_pos (hC_pos i) (hh₀_pos n)
  have hh_i_tendsto : ∀ i, Tendsto (h_i i) atTop (𝓝 0) := fun i ↦ by
    simpa [h_i, mul_zero] using hh₀_tendsto.const_mul (C i)
  have h_ell_i : ∀ i : Fin B, ∃ c_lo > 0, ∃ c_hi > 0,
      ∀ᶠ n in atTop, c_lo * ℓ (h₀ n) ≤ ℓ (h_i i n) ∧ ℓ (h_i i n) ≤ c_hi * ℓ (h₀ n) := fun i ↦ by
    obtain ⟨c_lo, hc_lo, c_hi, hc_hi, η_c, hη_c, hsc⟩ := hB1_scale (C i) (hC_pos i)
    refine ⟨c_lo, hc_lo, c_hi, hc_hi, ?_⟩
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hh₀_tendsto η_c hη_c)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh₀_pos n)] at hn
    exact hsc (h₀ n) ⟨hh₀_pos n, hn⟩
  let μK : Fin B → ℕ → E → ℝ := fun i n χ ↦ ∫ ω', K (‖X 0 ω' - χ‖ / h_i i n) ∂P
  let f_hat : Fin B → ℕ → E → Ω → ℝ := fun i n χ ω ↦
    ((n : ℝ) * μK i n χ)⁻¹ * ∑ k ∈ Finset.range n, K (‖X k ω - χ‖ / h_i i n)
  let e_hat : Fin B → ℕ → E → Ω → ℝ := fun i n χ ω ↦
    ((n : ℝ) * μK i n χ)⁻¹ * ∑ k ∈ Finset.range n, Φ n (Y k ω) * K (‖X k ω - χ‖ / h_i i n)
  let μe : Fin B → ℕ → E → ℝ := fun i n χ ↦
    (∫ ω', Φ n (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ
  have hμK_pos : ∀ i n, ∀ χ ∈ S_E, 0 < μK i n χ := fun i n χ hχ ↦ by
    obtain ⟨_, hlo, _⟩ := hB1_ctrl.integral_kernel_sandwich (c_lo := K 1) (c_hi := K 0)
      hK1_pos (fun t ht ↦ hK.bounds_on_Icc ht) (fun t ht ↦ hK.1 t ht) hK.measurable
      (hX_meas 0).aemeasurable hχ (hh_i_pos i n)
    exact (mul_pos (mul_pos hκ₁ hK1_pos) (hB1_ctrl.ell_pos hSE_ne (hh_i_pos i n))).trans hlo
  let R_D : Fin B → ℕ → Ω → ℝ := fun i n ω ↦
    sSup ((fun χ ↦ |f_hat i n χ ω - 1|) '' S_E)
  let R_N : Fin B → ℕ → Ω → ℝ := fun i n ω ↦
    sSup ((fun χ ↦ |e_hat i n χ ω - μe i n χ|) '' S_E)
  have hRD_bigO : ∀ i : Fin B, IsBigOAlmostCompletely P (R_D i) u := fun i ↦ by
    obtain ⟨c_lo, hc_lo, _, _, hell⟩ := h_ell_i i
    have h1 := isBigOAlmostCompletely_sSup_empirical_sub hX_meas hY_meas h_indep h_id
      hSE_ne hSE_tb hK hB1 hh₀_pos (hh_i_pos i) (hh_i_tendsto i) hc_lo hell
      (d_n := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, le_rfl⟩)
      hβ hB3_sum
      (by
        filter_upwards [hB3_bounds, hd_bds, eventually_ge_atTop (3 : ℕ)] with
          n ⟨hlo, hup⟩ ⟨hd_pos, hd_le1⟩ hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hd_mul : (n : ℝ) * d_n n * ℓ (h₀ n) ≤ (n : ℝ) * 1 * ℓ (h₀ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le1 hn_pos.le) (hℓ₀_pos n).le
        refine ⟨(div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos (mul_pos hn_pos hd_pos) (hℓ₀_pos n)) hd_mul).trans_lt
          hlo, hup.trans_le (div_le_div_of_nonneg_right hd_mul hlog_pos.le)⟩)
      (Φ := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (C_Φ1 := 1) (M_Φ := 1) (v_Φ := 2)
      zero_le_one zero_le_one zero_lt_two
      (Eventually.of_forall fun _ ↦ by
        have h1 : (fun _ : Ω ↦ |(1 : ℝ)|) = fun _ ↦ 1 := by ext; simp
        rw [h1, condExp_const (hX_meas 0).comap_le])
      (Eventually.of_forall fun _ m hm2 ↦ by
        have h1 : (fun _ : Ω ↦ |(1 : ℝ)| ^ m) = fun _ ↦ 1 := by ext; simp
        have hfac : (1 : ℝ) ≤ (m ! : ℝ) / 2 * (1 / 1) ^ (m - 2) * (2 / 1) := by
          have h2 : (2 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le hm2
          simp only [div_one, one_pow, mul_one]; linarith
        refine ⟨by rw [h1]; exact integrable_const 1, ?_⟩
        rw [h1, condExp_const (hX_meas 0).comap_le]
        exact Eventually.of_forall fun _ ↦ hfac)
    have hcongr : ∀ n ω, R_D i n ω =
        sSup ((fun χ ↦ |((n : ℝ) * μK i n χ)⁻¹ *
            (∑ k ∈ Finset.range n, (1 : ℝ) * K (‖X k ω - χ‖ / h_i i n)) -
          (∫ ω', (1 : ℝ) * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ|) '' S_E) := fun n ω ↦ by
      dsimp only [R_D, f_hat]; congr 1; ext _
      simp only [Set.mem_image]
      refine exists_congr fun χ ↦ and_congr_right fun hχ ↦ ?_
      simp only [one_mul]
      rw [show (∫ ω', K (‖X 0 ω' - χ‖ / h_i i n) ∂P) = μK i n χ from rfl,
        div_self (hμK_pos i n χ hχ).ne']
    have hmono : ∀ᶠ n in atTop,
        Real.sqrt (Ψ n / ((n : ℝ) * 1 * ℓ (h₀ n))) ≤ 1 * u n := by
      filter_upwards [hd_bds, eventually_ge_atTop (1 : ℕ)] with n ⟨hd_pos, hd_le1⟩ hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [one_mul]
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (kolmogorovEntropy_nonneg S_E _)
        (by positivity [hℓ₀_pos n]) ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le1 hn_pos.le) (hℓ₀_pos n).le
    simpa only [funext₂ hcongr] using h1.mono_right zero_lt_one hmono
  have hRN_bigO : ∀ i : Fin B, IsBigOAlmostCompletely P (R_N i) u := fun i ↦ by
    obtain ⟨c_lo, hc_lo, _, _, hell⟩ := h_ell_i i
    exact isBigOAlmostCompletely_sSup_empirical_sub hX_meas hY_meas h_indep h_id
      hSE_ne hSE_tb hK hB1 hh₀_pos (hh_i_pos i) (hh_i_tendsto i) hc_lo hell
      hd_bds hβ hB3_sum hB3_bounds hΦ_meas hC_Φ1 hM_Φ hv_Φ hB2_first hB2_mom
  have hμe_le : ∀ᶠ n in atTop, ∀ i : Fin B, ∀ χ ∈ S_E, |μe i n χ| ≤ C_Φ1 := by
    filter_upwards [hB2_first, hB2_mom] with n hB2_1 hB2_m i χ hχ
    have hμp : 0 < μK i n χ := hμK_pos i n χ hχ
    dsimp [μe]
    rw [abs_div, abs_of_pos hμp, div_le_iff₀ hμp]
    have hΦ_abs_int : Integrable (fun ω' ↦ |Φ n (Y 0 ω')|) P :=
      ((integrable_const (1 : ℝ)).add (hB2_m 2 le_rfl).1).mono'
        (continuous_abs.measurable.comp ((hΦ_meas n).comp (hY_meas 0))).aestronglyMeasurable
        (.of_forall fun ω' ↦ by
          simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
          nlinarith [sq_nonneg (|Φ n (Y 0 ω')| - 1)])
    have hK_meas_x : Measurable (fun x : E ↦ K (‖x - χ‖ / h_i i n)) :=
      hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
    have hK_ω_int : Integrable (fun ω' ↦ K (‖X 0 ω' - χ‖ / h_i i n)) P :=
      Integrable.of_bound (hK_meas_x.comp (hX_meas 0)).aestronglyMeasurable (K 0)
        (.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    have hprod_int : Integrable (fun ω' ↦ |Φ n (Y 0 ω')| * K (‖X 0 ω' - χ‖ / h_i i n)) P :=
      (hΦ_abs_int.mul_const (K 0)).mono'
        ((continuous_abs.measurable.comp ((hΦ_meas n).comp (hY_meas 0))).mul
          (hK_meas_x.comp (hX_meas 0))).aestronglyMeasurable
        (.of_forall fun ω' ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hK.nonneg _))]
          exact mul_le_mul_of_nonneg_left (hK.le_zero _) (abs_nonneg _))
    have hK_sm : StronglyMeasurable[MeasurableSpace.comap (X 0) inferInstance]
        (fun ω' ↦ K (‖X 0 ω' - χ‖ / h_i i n)) :=
      hK_meas_x.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    rw [← Real.norm_eq_abs]
    calc ‖∫ ω', Φ n (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P‖
        ≤ ∫ ω', ‖Φ n (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ = ∫ ω', |Φ n (Y 0 ω')| * K (‖X 0 ω' - χ‖ / h_i i n) ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)])
      _ = ∫ ω', P[fun ω'' ↦ |Φ n (Y 0 ω'')| * K (‖X 0 ω'' - χ‖ / h_i i n) |
            MeasurableSpace.comap (X 0) inferInstance] ω' ∂P :=
          (integral_condExp (hX_meas 0).comap_le).symm
      _ ≤ ∫ ω', C_Φ1 * K (‖X 0 ω' - χ‖ / h_i i n) ∂P := by
          refine integral_mono_ae integrable_condExp (hK_ω_int.const_mul C_Φ1) ?_
          filter_upwards [condExp_mul_of_aestronglyMeasurable_right
            hK_sm.aestronglyMeasurable hprod_int hΦ_abs_int, hB2_1] with ω' h1 h2
          change P[((fun ω'' ↦ |Φ n (Y 0 ω'')|) * (fun ω'' ↦ K (‖X 0 ω'' - χ‖ / h_i i n))) |
            MeasurableSpace.comap (X 0) inferInstance] ω' ≤ C_Φ1 * K (‖X 0 ω' - χ‖ / h_i i n)
          rw [h1]; dsimp only [Pi.mul_apply]
          exact mul_le_mul_of_nonneg_right h2 (hK.nonneg _)
      _ = C_Φ1 * μK i n χ := integral_const_mul _ _
  have hμK_lb : ∀ i n, ∀ χ ∈ S_E, κ₁ * K 1 * ℓ (h_i i n) ≤ μK i n χ := fun i n χ hχ ↦ by
    obtain ⟨_, hlo, _⟩ := hB1_ctrl.integral_kernel_sandwich (c_lo := K 1) (c_hi := K 0)
      hK1_pos (fun t ht ↦ hK.bounds_on_Icc ht) (fun t ht ↦ hK.1 t ht) hK.measurable
      (hX_meas 0).aemeasurable hχ (hh_i_pos i n)
    linarith
  have hRD_bdd : ∀ i n ω, BddAbove ((fun χ ↦ |f_hat i n χ ω - 1|) '' S_E) := fun i n ω ↦ by
    let cK : ℝ := κ₁ * K 1 * ℓ (h_i i n)
    have hcK : 0 < cK := mul_pos (mul_pos hκ₁ hK1_pos) (hB1_ctrl.ell_pos hSE_ne (hh_i_pos i n))
    refine ⟨((n : ℝ) * cK)⁻¹ * ((n : ℝ) * K 0) + 1, ?_⟩
    rintro _ ⟨χ, hχ, rfl⟩
    have hf_nn : 0 ≤ f_hat i n χ ω :=
      mul_nonneg (inv_nonneg.mpr (by positivity [hμK_pos i n χ hχ]))
        (Finset.sum_nonneg fun k _ ↦ hK.nonneg _)
    have hsum_le : ∑ k ∈ Finset.range n, K (‖X k ω - χ‖ / h_i i n) ≤ (n : ℝ) * K 0 := by
      calc ∑ k ∈ Finset.range n, K (‖X k ω - χ‖ / h_i i n)
          ≤ ∑ _ ∈ Finset.range n, K 0 := Finset.sum_le_sum fun k _ ↦ hK.le_zero _
        _ = (n : ℝ) * K 0 := by simp
    have hf_le : f_hat i n χ ω ≤ ((n : ℝ) * cK)⁻¹ * ((n : ℝ) * K 0) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [f_hat]
      · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        dsimp [f_hat]
        exact mul_le_mul (inv_anti₀ (mul_pos hnp hcK)
          (mul_le_mul_of_nonneg_left (hμK_lb i n χ hχ) hnp.le)) hsum_le
          (Finset.sum_nonneg fun k _ ↦ hK.nonneg _) (inv_nonneg.mpr (mul_pos hnp hcK).le)
    calc |f_hat i n χ ω - 1| ≤ |f_hat i n χ ω| + 1 := by
          simpa using abs_sub (f_hat i n χ ω) 1
      _ = f_hat i n χ ω + 1 := by rw [abs_of_nonneg hf_nn]
      _ ≤ ((n : ℝ) * cK)⁻¹ * ((n : ℝ) * K 0) + 1 := by linarith [hf_le]
  have hRN_bdd : ∀ᶠ n in atTop, ∀ i ω,
      BddAbove ((fun χ ↦ |e_hat i n χ ω - μe i n χ|) '' S_E) := by
    filter_upwards [hμe_le] with n hμn i ω
    let cK : ℝ := κ₁ * K 1 * ℓ (h_i i n)
    have hcK : 0 < cK := mul_pos (mul_pos hκ₁ hK1_pos) (hB1_ctrl.ell_pos hSE_ne (hh_i_pos i n))
    refine ⟨((n : ℝ) * cK)⁻¹ * (∑ k ∈ Finset.range n, |Φ n (Y k ω)| * K 0) + C_Φ1, ?_⟩
    rintro _ ⟨χ, hχ, rfl⟩
    have he_le : |e_hat i n χ ω| ≤
        ((n : ℝ) * cK)⁻¹ * (∑ k ∈ Finset.range n, |Φ n (Y k ω)| * K 0) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [e_hat]
      · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        dsimp [e_hat]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_pos hnp (hμK_pos i n χ hχ)).le)]
        refine mul_le_mul (inv_anti₀ (mul_pos hnp hcK)
          (mul_le_mul_of_nonneg_left (hμK_lb i n χ hχ) hnp.le))
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
          (abs_nonneg _) (inv_nonneg.mpr (mul_pos hnp hcK).le)
        rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
        exact mul_le_mul_of_nonneg_left (hK.le_zero _) (abs_nonneg _)
    calc |e_hat i n χ ω - μe i n χ| ≤ |e_hat i n χ ω| + |μe i n χ| := abs_sub _ _
      _ ≤ ((n : ℝ) * cK)⁻¹ * (∑ k ∈ Finset.range n, |Φ n (Y k ω)| * K 0) + C_Φ1 :=
          add_le_add he_le (hμn i χ hχ)
  let T1 : Fin B → ℕ → Ω → ℝ := fun i n ω ↦
    sSup ((fun χ ↦
      |if f_hat i n χ ω = 0 then 0 else (e_hat i n χ ω - μe i n χ) / f_hat i n χ ω|) '' S_E)
  let T3 : Fin B → ℕ → Ω → ℝ := fun i n ω ↦
    sSup ((fun χ ↦
      |if f_hat i n χ ω = 0 then 0 else (μe i n χ * (1 - f_hat i n χ ω)) / f_hat i n χ ω|) '' S_E)
  have hT1_bigO : ∀ i : Fin B, IsBigOAlmostCompletely P (T1 i) u := fun i ↦
    IsBigOAlmostCompletely.sSup_abs_div_of_denom_sub hSE_ne zero_lt_one
      (Eventually.of_forall fun _ _ _ ↦ le_rfl)
      (Eventually.of_forall fun n ω χ hχ ↦ le_csSup (hRD_bdd i n ω) (Set.mem_image_of_mem _ hχ))
      (by
        filter_upwards [hRN_bdd] with n hRNb ω χ hχ
        exact le_csSup (hRNb i ω) (Set.mem_image_of_mem _ hχ))
      (hRD_bigO i) (hRN_bigO i) hu_tendsto (Eventually.of_forall hu_nn)
  have hT3_bigO : ∀ i : Fin B, IsBigOAlmostCompletely P (T3 i) u := fun i ↦
    IsBigOAlmostCompletely.sSup_abs_div_of_denom_sub hSE_ne zero_lt_one
      (Eventually.of_forall fun _ _ _ ↦ le_rfl)
      (Eventually.of_forall fun n ω χ hχ ↦ le_csSup (hRD_bdd i n ω) (Set.mem_image_of_mem _ hχ))
      (by
        filter_upwards [hμe_le] with n hμn ω χ hχ
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul (hμn i χ hχ) (le_csSup (hRD_bdd i n ω) (Set.mem_image_of_mem _ hχ))
          (abs_nonneg _) hC_Φ1)
      (hRD_bigO i) ((hRD_bigO i).const_mul (Eventually.of_forall hu_nn) C_Φ1)
      hu_tendsto (Eventually.of_forall hu_nn)
  have hT2_tot : ∃ C_bias ≥ 0, ∀ᶠ n in atTop, ∀ χ ∈ S_E,
      |∑ i : Fin B, g i * (μe i n χ - mΦ χ)| ≤ C_bias * (h₀ n ^ 2 + ρ n) := by
    obtain ⟨_, phi, phi'₀, τ₀, δ₀, M_φ1, M_φ2, C_τ, η_τ,
      _, _, _, _, _, hB0_pt⟩ := uniformFunctionalBiasExpansion_iff.mp hB0
    let C_bias : ℝ := max C_T2 (∑ i : Fin B, |g i| * C_R)
    refine ⟨C_bias, le_max_of_le_left hC_T2, ?_⟩
    have hh_small : ∀ᶠ n in atTop, ∀ i : Fin B, C i * h₀ n ≤ δ_E := by
      rw [Filter.eventually_all]
      intro i
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp (hh_i_tendsto i) δ_E hδ_E)]
        with n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh_i_pos i n)] at hn
      exact hn.le
    filter_upwards [hT2_ev, hR_ev, hh_small, hρ_nn] with n hT2n hRn hhn hρn χ hχ
    have hμe_split : ∀ i : Fin B, μe i n χ - mΦ χ =
        ((∫ ω', mΦ (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - mΦ χ) +
        (∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ := fun i ↦ by
      let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h_i i n)
      have hgX_meas : Measurable gX :=
        hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
      have hgX_bdd : ∃ M, ∀ x, |gX x| ≤ M := ⟨K 0, fun x ↦ by
        rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
      have hpull := (hcm n).integral_mul_comp (hX_meas 0) hgX_meas hgX_bdd
      have hK_int : Integrable (fun ω' ↦ gX (X 0 ω')) P :=
        Integrable.of_bound (hgX_meas.comp (hX_meas 0)).aestronglyMeasurable (K 0)
          (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
      have hrad := (hB0_pt χ hχ).1
      have hrad_int := (isCondRadialDiff_iff.mp hrad).2.2 K hK.measurable
        ⟨K 0, fun t ↦ by rw [abs_of_nonneg (hK.nonneg t)]; exact hK.le_zero t⟩
        (fun t ht ↦ hK.1 t (fun hm ↦ ht.not_ge hm.2)) (h_i i n) (hh_i_pos i n)
      have hm_int : Integrable (fun ω' ↦ mΦ (X 0 ω') * gX (X 0 ω')) P := by
        have hcongr : (fun ω' ↦ mΦ (X 0 ω') * gX (X 0 ω')) =
            fun ω' ↦ (mΦ (X 0 ω') - mΦ χ) * K (‖X 0 ω' - χ‖ / h_i i n) +
              mΦ χ * gX (X 0 ω') := by ext ω'; dsimp [gX]; ring
        rw [hcongr]; exact hrad_int.1.add (hK_int.const_mul (mΦ χ))
      have hR_int : Integrable (fun ω' ↦ R n (X 0 ω') * gX (X 0 ω')) P := by
        have htot := ((hcm n).integrable_mul_comp (hX_meas 0) hgX_meas hgX_bdd).2
        have hcongr : (fun ω' ↦ R n (X 0 ω') * gX (X 0 ω')) =
            fun ω' ↦ (mΦ (X 0 ω') + R n (X 0 ω')) * gX (X 0 ω') -
              mΦ (X 0 ω') * gX (X 0 ω') := by ext ω'; ring
        rw [hcongr]; exact htot.sub hm_int
      have hnum : ∫ ω', Φ n (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P =
          (∫ ω', mΦ (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) +
            ∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P := by
        have hcongr : (fun ω' ↦ (mΦ (X 0 ω') + R n (X 0 ω')) * gX (X 0 ω')) =
            fun ω' ↦ mΦ (X 0 ω') * gX (X 0 ω') + R n (X 0 ω') * gX (X 0 ω') := by ext ω'; ring
        change ∫ ω', Φ n (Y 0 ω') * gX (X 0 ω') ∂P = _
        rw [hpull, hcongr, integral_add hm_int hR_int]
      dsimp [μe]
      rw [hnum, add_div]
      ring
    have hR_term : ∀ i : Fin B,
        |(∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ| ≤ C_R * ρ n := fun i ↦ by
      have hμp : 0 < μK i n χ := hμK_pos i n χ hχ
      rw [abs_div, abs_of_pos hμp, div_le_iff₀ hμp]
      have hK_int : Integrable (fun ω' ↦ K (‖X 0 ω' - χ‖ / h_i i n)) P :=
        Integrable.of_bound
          (hK.measurable.comp (((continuous_sub_right χ).norm.measurable.comp
            (hX_meas 0)).div_const _)).aestronglyMeasurable
          (K 0) (.of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
      rw [← Real.norm_eq_abs]
      calc ‖∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P‖
          ≤ ∫ ω', ‖R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω', (C_R * ρ n) * K (‖X 0 ω' - χ‖ / h_i i n) ∂P := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (hK_int.const_mul _) (.of_forall fun ω' ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
            by_cases hmem : ‖X 0 ω' - χ‖ / h_i i n ∈ Set.Icc (0 : ℝ) 1
            · have hdist : ‖X 0 ω' - χ‖ ≤ δ_E :=
                ((div_le_one (hh_i_pos i n)).mp hmem.2).trans (hhn i)
              exact mul_le_mul_of_nonneg_right (hRn χ hχ (X 0 ω') hdist) (hK.nonneg _)
            · rw [hK.1 _ hmem]; simp
        _ = (C_R * ρ n) * μK i n χ := integral_const_mul _ _
    have hsplit_sum : ∑ i : Fin B, g i * (μe i n χ - mΦ χ) =
        (∑ i : Fin B, g i *
          ((∫ ω', mΦ (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - mΦ χ)) +
        ∑ i : Fin B, g i *
          ((∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ) := by
      simp_rw [hμe_split, mul_add, Finset.sum_add_distrib]
    rw [hsplit_sum]
    have hT2_pt : |∑ i : Fin B, g i *
        ((∫ ω', mΦ (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - mΦ χ)| ≤
        C_T2 * h₀ n ^ 2 := by
      have heq : ∑ i : Fin B, g i *
          ((∫ ω', mΦ (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - mΦ χ) =
          (∑ i : Fin B, g i *
            ((∫ ω', mΦ (X 0 ω') * K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P) /
              (∫ ω', K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P))) - mΦ χ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg_one, one_mul]; rfl
      rw [heq]
      exact (hT2n χ hχ).2
    have hR_sum : |∑ i : Fin B, g i *
        ((∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ)| ≤
        (∑ i : Fin B, |g i| * C_R) * ρ n := by
      calc |∑ i : Fin B, g i *
            ((∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ)|
          ≤ ∑ i : Fin B, |g i *
              ((∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin B, |g i| * (C_R * ρ n) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR_term i) (abs_nonneg _)
        _ = (∑ i : Fin B, |g i| * C_R) * ρ n := by
            simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
    calc |(∑ i : Fin B, g i *
            ((∫ ω', mΦ (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - mΦ χ)) +
          ∑ i : Fin B, g i *
            ((∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ)|
        ≤ |∑ i : Fin B, g i *
            ((∫ ω', mΦ (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - mΦ χ)| +
          |∑ i : Fin B, g i *
            ((∫ ω', R n (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ)| :=
          abs_add_le _ _
      _ ≤ C_T2 * h₀ n ^ 2 + (∑ i : Fin B, |g i| * C_R) * ρ n :=
          add_le_add hT2_pt hR_sum
      _ ≤ C_bias * h₀ n ^ 2 + C_bias * ρ n :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hρn)
      _ = C_bias * (h₀ n ^ 2 + ρ n) := by ring
  obtain ⟨C_bias, hC_bias, hT2_bound⟩ := hT2_tot
  let W_stoch : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : Fin B, |g i| * (T1 i n ω + T3 i n ω)
  have hW_stoch_u : IsBigOAlmostCompletely P W_stoch u :=
    IsBigOAlmostCompletely.finset_sum_mul Finset.univ (fun i ↦ |g i|)
      (Eventually.of_forall hu_nn) fun i _ ↦ (hT1_bigO i).add (hT3_bigO i)
  rw [isBigOAlmostCompletely_iff] at hW_stoch_u
  obtain ⟨C_st, hC_st, hsum_st⟩ := hW_stoch_u
  let C_Di : Fin B → ℝ := fun i ↦ (isBigOAlmostCompletely_iff.mp (hRD_bigO i)).choose
  have hC_Di : ∀ i, 0 < C_Di i :=
    fun i ↦ (isBigOAlmostCompletely_iff.mp (hRD_bigO i)).choose_spec.1
  have hsum_Di : ∀ i, Summable (fun n ↦ P.real {ω | C_Di i * u n < |R_D i n ω|}) :=
    fun i ↦ (isBigOAlmostCompletely_iff.mp (hRD_bigO i)).choose_spec.2
  have hBad_all : Summable (fun n ↦ P.real {ω | ∃ i : Fin B, C_Di i * u n < |R_D i n ω|}) := by
    have hsum_fin : Summable (fun n ↦ ∑ i : Fin B, P.real {ω | C_Di i * u n < |R_D i n ω|}) :=
      summable_sum fun i _ ↦ hsum_Di i
    refine summable_of_nonneg_of_eventually_le' (fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_) hsum_fin
    have heq : {ω | ∃ i : Fin B, C_Di i * u n < |R_D i n ω|} =
        ⋃ i ∈ (Finset.univ : Finset (Fin B)), {ω | C_Di i * u n < |R_D i n ω|} := by
      ext ω; simp
    rw [heq]
    exact measureReal_biUnion_finset_le Finset.univ _
  have hCD_small : ∀ᶠ n in atTop, ∀ i : Fin B, C_Di i * u n < 1 / 2 := by
    rw [Filter.eventually_all]
    intro i
    have ht : Tendsto (fun n ↦ C_Di i * u n) atTop (𝓝 0) := by
      simpa [mul_zero] using hu_tendsto.const_mul (C_Di i)
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let C_tot : ℝ := max (C_bias + 1) C_st
  have hC_tot : 0 < C_tot := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  rw [isBigOAlmostCompletely_iff]
  refine ⟨C_tot, hC_tot, summable_of_nonneg_of_eventually_le' (fun _ ↦ measureReal_nonneg) ?_
    (hsum_st.add hBad_all)⟩
  filter_upwards [hT2_bound, hρ_nn, hCD_small, hRN_bdd, hμe_le, eventually_ge_atTop (1 : ℕ)] with
    n hT2n hρn hCDn hRNb hμen hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw_nn : 0 ≤ w n := add_nonneg (add_nonneg (sq_nonneg _) hρn) (hu_nn n)
  refine (measureReal_mono (s₂ := {ω | C_st * u n < |W_stoch n ω|} ∪
    {ω | ∃ i : Fin B, C_Di i * u n < |R_D i n ω|}) fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra! hnot
  obtain ⟨hW_le, hRD_le⟩ := hnot
  have hW_nn : 0 ≤ W_stoch n ω := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) (add_nonneg
      (by
        by_cases hb : BddAbove ((fun χ ↦ |if f_hat i n χ ω = 0 then 0 else
            (e_hat i n χ ω - μe i n χ) / f_hat i n χ ω|) '' S_E)
        · obtain ⟨χ₀, hχ₀⟩ := hSE_ne
          exact (abs_nonneg _).trans (le_csSup hb (Set.mem_image_of_mem _ hχ₀))
        · exact (Real.sSup_of_not_bddAbove hb).ge)
      (by
        by_cases hb : BddAbove ((fun χ ↦ |if f_hat i n χ ω = 0 then 0 else
            (μe i n χ * (1 - f_hat i n χ ω)) / f_hat i n χ ω|) '' S_E)
        · obtain ⟨χ₀, hχ₀⟩ := hSE_ne
          exact (abs_nonneg _).trans (le_csSup hb (Set.mem_image_of_mem _ hχ₀))
        · exact (Real.sSup_of_not_bddAbove hb).ge))
  rw [abs_of_nonneg hW_nn] at hW_le
  have hf_half : ∀ i : Fin B, ∀ χ ∈ S_E, 1 / 2 ≤ f_hat i n χ ω := fun i χ hχ ↦ by
    have h1 : |f_hat i n χ ω - 1| ≤ R_D i n ω :=
      le_csSup (hRD_bdd i n ω) (Set.mem_image_of_mem _ hχ)
    have hRD_nn : 0 ≤ R_D i n ω := (abs_nonneg _).trans h1
    have h2 : R_D i n ω < 1 / 2 := by
      have h3 := hRD_le i
      rw [abs_of_nonneg hRD_nn] at h3
      exact h3.trans_lt (hCDn i)
    linarith [(abs_le.mp h1).1]
  have hpt_le : ∀ χ ∈ S_E,
      |biasReducedFunctionalEst K C g (h₀ n) (Φ n) n X Y χ ω - mΦ χ| ≤ C_tot * w n := fun χ hχ ↦ by
    have hsum_id : biasReducedFunctionalEst K C g (h₀ n) (Φ n) n X Y χ ω - mΦ χ =
        (∑ i : Fin B, g i * (functionalKernelEst K (h_i i n) (Φ n) n X Y χ ω - μe i n χ)) +
        ∑ i : Fin B, g i * (μe i n χ - mΦ χ) := by
      have hm0 : mΦ χ = ∑ i : Fin B, g i * mΦ χ := by rw [← Finset.sum_mul, hg_one, one_mul]
      conv_lhs => rw [biasReducedFunctionalEst_apply, hm0]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [h_i]; ring
    have hstoch_pt : ∀ i : Fin B,
        |functionalKernelEst K (h_i i n) (Φ n) n X Y χ ω - μe i n χ| ≤ T1 i n ω + T3 i n ω :=
      fun i ↦ by
        have hfi_pos : 0 < f_hat i n χ ω :=
          (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hf_half i χ hχ)
        have hfi_ne : f_hat i n χ ω ≠ 0 := hfi_pos.ne'
        have hμp : 0 < μK i n χ := hμK_pos i n χ hχ
        have hden_ne : ∑ k : Fin n, K (‖X k ω - χ‖ / h_i i n) ≠ 0 := by
          intro h0
          apply hfi_ne
          dsimp [f_hat]
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ K (‖X k ω - χ‖ / h_i i n)) n] at h0
          rw [h0, mul_zero]
        have hnw : functionalKernelEst K (h_i i n) (Φ n) n X Y χ ω =
            e_hat i n χ ω / f_hat i n χ ω := by
          rw [functionalKernelEst_eq_div_of_ne_zero (Φ n) Y hden_ne]
          dsimp [e_hat, f_hat]
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ Φ n (Y k ω) * K (‖X k ω - χ‖ / h_i i n)) n,
            Fin.sum_univ_eq_sum_range (fun k ↦ K (‖X k ω - χ‖ / h_i i n)) n]
          have hscale_ne : ((n : ℝ) * μK i n χ)⁻¹ ≠ 0 :=
            inv_ne_zero (mul_pos hn_pos hμp).ne'
          field_simp [hscale_ne, hden_ne]
        have hfrac : e_hat i n χ ω / f_hat i n χ ω - μe i n χ =
            (e_hat i n χ ω - μe i n χ) / f_hat i n χ ω +
            (μe i n χ * (1 - f_hat i n χ ω)) / f_hat i n χ ω := by
          field_simp [hfi_ne]; ring
        obtain ⟨M_N, hMN⟩ := hRNb i ω
        obtain ⟨M_D, hMD⟩ := hRD_bdd i n ω
        have h1_bdd : BddAbove ((fun χ' ↦ |if f_hat i n χ' ω = 0 then 0 else
            (e_hat i n χ' ω - μe i n χ') / f_hat i n χ' ω|) '' S_E) := by
          refine ⟨2 * max M_N 0, ?_⟩
          rintro _ ⟨χ', hχ', rfl⟩
          have hf' : 0 < f_hat i n χ' ω :=
            (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hf_half i χ' hχ')
          dsimp only
          simp only [hf'.ne', ↓reduceIte, abs_div, abs_of_pos hf']
          exact (div_le_div₀ (le_max_right M_N 0) ((hMN (Set.mem_image_of_mem _ hχ')).trans
            (le_max_left M_N 0)) (by norm_num) (hf_half i χ' hχ')).trans_eq (by ring)
        have h3_bdd : BddAbove ((fun χ' ↦ |if f_hat i n χ' ω = 0 then 0 else
            (μe i n χ' * (1 - f_hat i n χ' ω)) / f_hat i n χ' ω|) '' S_E) := by
          refine ⟨2 * (C_Φ1 * max M_D 0), ?_⟩
          rintro _ ⟨χ', hχ', rfl⟩
          have hf' : 0 < f_hat i n χ' ω :=
            (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hf_half i χ' hχ')
          dsimp only
          simp only [hf'.ne', ↓reduceIte, abs_div, abs_of_pos hf', abs_mul]
          rw [abs_sub_comm]
          have hnum : |μe i n χ'| * |f_hat i n χ' ω - 1| ≤ C_Φ1 * max M_D 0 :=
            mul_le_mul (hμen i χ' hχ') ((hMD (Set.mem_image_of_mem _ hχ')).trans (le_max_left _ _))
              (abs_nonneg _) hC_Φ1
          exact (div_le_div₀ (by positivity) hnum (by norm_num)
            (hf_half i χ' hχ')).trans_eq (by ring)
        have h1_le : |(e_hat i n χ ω - μe i n χ) / f_hat i n χ ω| ≤ T1 i n ω := by
          have h := le_csSup h1_bdd (Set.mem_image_of_mem _ hχ)
          simp only [hfi_ne, ↓reduceIte] at h
          exact h
        have h3_le : |(μe i n χ * (1 - f_hat i n χ ω)) / f_hat i n χ ω| ≤ T3 i n ω := by
          have h := le_csSup h3_bdd (Set.mem_image_of_mem _ hχ)
          simp only [hfi_ne, ↓reduceIte] at h
          exact h
        rw [hnw, hfrac]
        exact (abs_add_le _ _).trans (add_le_add h1_le h3_le)
    have hstoch_sum : |∑ i : Fin B,
        g i * (functionalKernelEst K (h_i i n) (Φ n) n X Y χ ω - μe i n χ)| ≤ W_stoch n ω := by
      calc |∑ i : Fin B, g i * (functionalKernelEst K (h_i i n) (Φ n) n X Y χ ω - μe i n χ)|
          ≤ ∑ i : Fin B, |g i * (functionalKernelEst K (h_i i n) (Φ n) n X Y χ ω - μe i n χ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin B, |g i| * (T1 i n ω + T3 i n ω) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hstoch_pt i) (abs_nonneg _)
        _ = W_stoch n ω := rfl
    rw [hsum_id]
    calc |(∑ i : Fin B, g i * (functionalKernelEst K (h_i i n) (Φ n) n X Y χ ω - μe i n χ)) +
          ∑ i : Fin B, g i * (μe i n χ - mΦ χ)|
        ≤ |∑ i : Fin B, g i * (functionalKernelEst K (h_i i n) (Φ n) n X Y χ ω - μe i n χ)| +
          |∑ i : Fin B, g i * (μe i n χ - mΦ χ)| := abs_add_le _ _
      _ ≤ W_stoch n ω + C_bias * (h₀ n ^ 2 + ρ n) := add_le_add hstoch_sum (hT2n χ hχ)
      _ ≤ C_st * u n + C_bias * (h₀ n ^ 2 + ρ n) := add_le_add hW_le le_rfl
      _ ≤ C_tot * u n + C_tot * (h₀ n ^ 2 + ρ n) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (hu_nn n))
            (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
              (le_max_left _ _)) (add_nonneg (sq_nonneg _) hρn))
      _ = C_tot * w n := by dsimp [w]; ring
  obtain ⟨χ₀, hχ₀⟩ := hSE_ne
  have hbdd_sup : BddAbove ((fun χ ↦
      |biasReducedFunctionalEst K C g (h₀ n) (Φ n) n X Y χ ω - mΦ χ|) '' S_E) :=
    ⟨C_tot * w n, by rintro _ ⟨χ, hχ, rfl⟩; exact hpt_le χ hχ⟩
  have hsup_nn : 0 ≤ sSup ((fun χ ↦
      |biasReducedFunctionalEst K C g (h₀ n) (Φ n) n X Y χ ω - mΦ χ|) '' S_E) :=
    (abs_nonneg _).trans (le_csSup hbdd_sup (Set.mem_image_of_mem _ hχ₀))
  rw [abs_of_nonneg hsup_nn] at hω
  exact hω.not_ge (csSup_le ⟨_, Set.mem_image_of_mem _ hχ₀⟩
    (by rintro _ ⟨χ, hχ, rfl⟩; exact hpt_le χ hχ))

/-- **Theorem 3.10 / Appendix 3.9 (`\label{GKT}`)**: General uniform almost complete convergence
rate over $S_{\mathcal{E}}$ for the bias-reduced functional Nadaraya--Watson estimator
$\widehat{m}_{\Phi_n, B}$:
$$\sup_{\chi \in S_{\mathcal{E}}} |\widehat{m}_{\Phi_n, B}(\chi) - m_\Phi(\chi)| =
  O(h_0(n)^2) + \sup_{\chi \in S_{\mathcal{E}}} |R_n(\chi, \Phi_n)| +
  O_{\mathrm{a.co.}}\!\left(\sqrt{\frac{\Psi_{S_{\mathcal{E}}}(\log n / n)}{
    n d_{\Phi,n} \ell(h_0(n))}}\right).$$ -/
theorem uniformRate_biasReducedFunctionalEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0))
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    {mΦ : E → ℝ} {R : ℕ → E → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P (X 0) (fun ω ↦ Φ n (Y 0 ω)) (fun x ↦ mΦ x + R n x))
    (hB0 : UniformFunctionalBiasExpansion P (X 0) K S_E mΦ)
    (hR_bdd : ∀ᶠ n in atTop, BddAbove ((fun χ ↦ |R n χ|) '' S_E))
    (hR_dom : ∃ δ_E > 0, ∃ C_R ≥ 0, ∀ᶠ n in atTop,
      ∀ χ ∈ S_E, ∀ x, ‖x - χ‖ ≤ δ_E → |R n x| ≤ C_R * sSup ((fun χ' ↦ |R n χ'|) '' S_E))
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {d_n : ℕ → ℝ} (hd_bds : ∀ᶠ n in atTop, 0 < d_n n ∧ d_n n ≤ 1)
    {C_Φ1 M_Φ v_Φ : ℝ} (hC_Φ1 : 0 ≤ C_Φ1) (hM_Φ : 0 ≤ M_Φ) (hv_Φ : 0 < v_Φ)
    (hB2_first : ∀ᶠ n in atTop,
      P[fun ω ↦ |Φ n (Y 0 ω)| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ C_Φ1)
    (hB2_mom : ∀ᶠ n in atTop, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |Φ n (Y 0 ω)| ^ m) P ∧
      P[fun ω ↦ |Φ n (Y 0 ω)| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ (m ! : ℝ) / 2 * (M_Φ / d_n n) ^ (m - 2) * (v_Φ / d_n n))
    {β : ℝ} (hβ : 1 < β)
    (hB3_sum : Summable (fun n : ℕ ↦ Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * d_n n * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun χ ↦
        |biasReducedFunctionalEst K C g (h₀ n) (Φ n) n X Y χ ω - mΦ χ|) '' S_E))
      (fun n ↦ h₀ n ^ 2 + sSup ((fun χ ↦ |R n χ|) '' S_E) +
        Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) /
          ((n : ℝ) * d_n n * ℓ (h₀ n)))) := by
  have ⟨χ₀, hχ₀⟩ := hSE_ne
  refine uniformRate_biasReducedFunctionalEst_of_bound hX_meas hY_meas h_indep h_id
    hSE_ne hSE_tb hK hC_pos hg_one hg_orth hh₀_pos hh₀_tendsto hΦ_meas
    (ρ := fun n ↦ sSup ((fun χ ↦ |R n χ|) '' S_E)) ?_ hcm hB0 hR_dom hB1 hd_bds
    hC_Φ1 hM_Φ hv_Φ hB2_first hB2_mom hβ hB3_sum hB3_bounds
  filter_upwards [hR_bdd] with n hbdd
  exact (abs_nonneg _).trans (le_csSup hbdd (Set.mem_image_of_mem _ hχ₀))

/-- Uniform almost complete convergence rate over $S_{\mathcal{E}}$ for the bias-reduced
functional regression estimator $\widehat{r}_B$ (Section 3.4, line 525):
$$\sup_{\chi \in S_{\mathcal{E}}} |\widehat{r}_B(\chi) - r(\chi)| =
  O(h_0(n)^2) + O_{\mathrm{a.co.}}\!\left(\sqrt{\frac{\Psi_{S_{\mathcal{E}}}(\log n / n)}{
    n \ell(h_0(n))}}\right).$$ -/
theorem uniformRate_biasReducedRegEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0))
    {r : E → ℝ} (hcm : IsCondMeanVersion P (X 0) (Y 0) r)
    (hB0 : UniformFunctionalBiasExpansion P (X 0) K S_E r)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {C_Y1 M_Y v_Y : ℝ} (hC_Y1 : 0 ≤ C_Y1) (hM_Y : 0 ≤ M_Y) (hv_Y : 0 < v_Y)
    (hB2_first : P[fun ω ↦ |Y 0 ω| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
      fun _ ↦ C_Y1)
    (hB2_mom : ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |Y 0 ω| ^ m) P ∧
      P[fun ω ↦ |Y 0 ω| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ (m ! : ℝ) / 2 * (M_Y / 1) ^ (m - 2) * (v_Y / 1))
    {β : ℝ} (hβ : 1 < β)
    (hB3_sum : Summable (fun n : ℕ ↦ Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * ℓ (h₀ n) / Real.log n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun χ ↦
        |biasReducedRegEst K C g (h₀ n) n X Y χ ω - r χ|) '' S_E))
      (fun n ↦ h₀ n ^ 2 +
        Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) / ((n : ℝ) * ℓ (h₀ n)))) := by
  have h1 := uniformRate_biasReducedFunctionalEst_of_bound hX_meas hY_meas h_indep h_id
    hSE_ne hSE_tb hK hC_pos hg_one hg_orth hh₀_pos hh₀_tendsto
    (Φ := fun _ ↦ id) (fun _ ↦ measurable_id) (mΦ := r) (R := fun _ _ ↦ 0) (ρ := fun _ ↦ 0)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ by simpa [Function.comp_def] using hcm)
    hB0 ⟨1, zero_lt_one, 0, le_rfl, Eventually.of_forall fun _ _ _ _ _ ↦ by simp⟩
    hB1 (d_n := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, le_rfl⟩)
    hC_Y1 hM_Y hv_Y (Eventually.of_forall fun _ ↦ hB2_first) (Eventually.of_forall fun _ ↦ hB2_mom)
    hβ hB3_sum (by simpa only [mul_one] using hB3_bounds)
  simpa only [biasReducedRegEst_apply, add_zero, mul_one] using h1

/-- Uniform almost complete convergence rate over $S_{\mathcal{E}}$ at fixed $y \in \mathbb{R}$ for
the bias-reduced conditional distribution function estimator
$\widehat{F}_{Y, B}^{\mathcal{X}}(\cdot, y)$ (Section 3.4, line 525):
$$\sup_{\chi \in S_{\mathcal{E}}} |\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y) -
  F_Y^{\mathcal{X}}(\chi, y)| =
  O(h_0(n)^2) + O_{\mathrm{a.co.}}\!\left(\sqrt{\frac{\Psi_{S_{\mathcal{E}}}(\log n / n)}{
    n \ell(h_0(n))}}\right).$$
Condition $B_2$ is discharged automatically since $|\mathbf{1}_{(-\infty, y]}(Y_0)| \le 1$. -/
theorem uniformRate_biasReducedCdfEst_pointwiseY {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0))
    {F : E → ℝ → ℝ} (y : ℝ)
    (hcm : IsCondMeanVersion P (X 0) ((Set.Iic y).indicator 1 ∘ Y 0) (fun x ↦ F x y))
    (hB0 : UniformFunctionalBiasExpansion P (X 0) K S_E (fun x ↦ F x y))
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {β : ℝ} (hβ : 1 < β)
    (hB3_sum : Summable (fun n : ℕ ↦ Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * ℓ (h₀ n) / Real.log n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun χ ↦
        |biasReducedCdfEst K C g (h₀ n) n X Y χ y ω - F χ y|) '' S_E))
      (fun n ↦ h₀ n ^ 2 +
        Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) / ((n : ℝ) * ℓ (h₀ n)))) := by
  obtain ⟨hΦ_meas, hce1, hcem⟩ :=
    condExp_abs_indicator_Iic_bounds (P := P) (hX_meas 0) (hY_meas 0) y
  have h1 := uniformRate_biasReducedFunctionalEst_of_bound hX_meas hY_meas h_indep h_id
    hSE_ne hSE_tb hK hC_pos hg_one hg_orth hh₀_pos hh₀_tendsto
    (Φ := fun _ ↦ (Set.Iic y).indicator 1) (fun _ ↦ hΦ_meas)
    (mΦ := fun x ↦ F x y) (R := fun _ _ ↦ 0) (ρ := fun _ ↦ 0)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ by simpa [Function.comp_def] using hcm)
    hB0 ⟨1, zero_lt_one, 0, le_rfl, Eventually.of_forall fun _ _ _ _ _ ↦ by simp⟩
    hB1 (d_n := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, le_rfl⟩)
    zero_le_one zero_le_one zero_lt_two
    (Eventually.of_forall fun _ ↦ hce1) (Eventually.of_forall fun _ ↦ hcem)
    hβ hB3_sum (by simpa only [mul_one] using hB3_bounds)
  simpa only [biasReducedCdfEst_apply, add_zero, mul_one] using h1

/-- Uniform almost complete convergence rate over $S_{\mathcal{E}}$ at fixed $y \in \mathbb{R}$ for
the bias-reduced double-kernel conditional density estimator
$\widehat{f}_{Y, B}^{\mathcal{X}}(\cdot, y)$ (Section 3.4, line 530):
$$\sup_{\chi \in S_{\mathcal{E}}} |\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y) -
  f_Y^{\mathcal{X}}(\chi, y)| =
  O(h_0(n)^2) + O(b_n^2) +
  O_{\mathrm{a.co.}}\!\left(\sqrt{\frac{\Psi_{S_{\mathcal{E}}}(\log n / n)}{
    n b_n \ell(h_0(n))}}\right).$$ -/
theorem uniformRate_biasReducedDensEst_pointwiseY {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {K K₀ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hK₀ : IsSecondOrderSymmKernel K₀)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ b : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0))
    (hb_pos : ∀ n, 0 < b n) (hb_le1 : ∀ᶠ n in atTop, b n ≤ 1)
    {f f' f'' : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap (X 0) inferInstance) (Y 0)
      (fun ω u ↦ f (X 0 ω) u))
    {M_f M_f2 : ℝ} (hM_f : 0 ≤ M_f) (hf_bdd : ∀ x u, |f x u| ≤ M_f)
    (hM_f2 : 0 ≤ M_f2) (hf1 : ∀ x u, HasDerivAt (f x) (f' x u) u)
    (hf2 : ∀ x u, HasDerivAt (f' x) (f'' x u) u) (hf2_bdd : ∀ x u, |f'' x u| ≤ M_f2)
    (y : ℝ) (hB0 : UniformFunctionalBiasExpansion P (X 0) K S_E (fun x ↦ f x y))
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {β : ℝ} (hβ : 1 < β)
    (hB3_sum : Summable (fun n : ℕ ↦ Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * b n * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * b n * ℓ (h₀ n) / Real.log n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun χ ↦
        |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω - f χ y|) '' S_E))
      (fun n ↦ h₀ n ^ 2 + b n ^ 2 +
        Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) / ((n : ℝ) * b n * ℓ (h₀ n)))) := by
  obtain ⟨M_K0, hM_K0, hK₀_bdd⟩ := hK₀.exists_le
  let Φ : ℕ → ℝ → ℝ := fun n u ↦ (b n)⁻¹ * K₀ ((y - u) / b n)
  let R : ℕ → E → ℝ := fun n x ↦ (∫ u, (b n)⁻¹ * K₀ ((y - u) / b n) * f x u) - f x y
  let C_f2 : ℝ := M_f2 / 2 * ∫ t, t ^ 2 * K₀ t
  have hI2_nn : 0 ≤ ∫ t, t ^ 2 * K₀ t :=
    integral_nonneg fun t ↦ mul_nonneg (sq_nonneg t) (hK₀.2.1 t)
  have hCf2_nn : 0 ≤ C_f2 := mul_nonneg (div_nonneg hM_f2 zero_le_two) hI2_nn
  have hΦ_props : ∀ n, Measurable (Φ n) ∧
      (P[fun ω ↦ |Φ n (Y 0 ω)| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P] fun _ ↦ M_f) ∧
      (∀ m : ℕ, 2 ≤ m →
        Integrable (fun ω ↦ |Φ n (Y 0 ω)| ^ m) P ∧
        P[fun ω ↦ |Φ n (Y 0 ω)| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
          fun _ ↦ (m ! : ℝ) / 2 * (M_K0 / b n) ^ (m - 2) * ((2 * M_K0 * M_f + 1) / b n)) :=
    fun n ↦ condDensity_kernel_condExp_bounds (hX_meas 0) (hY_meas 0) hK₀ hf_meas hcd
      hM_f hf_bdd hM_K0 hK₀_bdd y (hb_pos n)
  have hcm : ∀ n, IsCondMeanVersion P (X 0) (fun ω ↦ Φ n (Y 0 ω)) (fun x ↦ f x y + R n x) := by
    intro n
    have hint : Integrable (Φ n ∘ Y 0) P :=
      Integrable.of_bound ((hΦ_props n).1.comp (hY_meas 0)).aestronglyMeasurable ((b n)⁻¹ * M_K0)
        (.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, Φ]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hb_pos n)),
            abs_of_nonneg (hK₀.2.1 _)]
          exact mul_le_mul_of_nonneg_left (hK₀_bdd _) (inv_nonneg.mpr (hb_pos n).le))
    have hcm0 := isCondMeanVersion_of_isCondDensity (P := P) (X₀ := X 0) (Y₀ := Y 0) (Φ := Φ n)
      hf_meas (hΦ_props n).1 hint hcd
    have heq : (fun x ↦ f x y + R n x) = fun x ↦ ∫ u, Φ n u * f x u := by
      ext x; dsimp [R, Φ]; ring
    simpa only [Function.comp_def, heq] using hcm0
  have h1 := uniformRate_biasReducedFunctionalEst_of_bound hX_meas hY_meas h_indep h_id
    hSE_ne hSE_tb hK hC_pos hg_one hg_orth hh₀_pos hh₀_tendsto
    (Φ := Φ) (fun n ↦ (hΦ_props n).1)
    (mΦ := fun x ↦ f x y) (R := R) (ρ := fun n ↦ C_f2 * b n ^ 2)
    (Eventually.of_forall fun n ↦ mul_nonneg hCf2_nn (sq_nonneg _))
    hcm hB0
    ⟨1, zero_lt_one, 1, zero_le_one, Eventually.of_forall fun n _ _ x _ ↦ by
      rw [one_mul]
      exact condDensity_secondOrder_taylor_bound hK₀ hM_f2 hf1 hf2 hf2_bdd (hb_pos n) x y⟩
    hB1 (d_n := b)
    (by filter_upwards [hb_le1] with n hbn; exact ⟨hb_pos n, hbn⟩)
    hM_f hM_K0 (by positivity)
    (Eventually.of_forall fun n ↦ (hΦ_props n).2.1)
    (Eventually.of_forall fun n ↦ (hΦ_props n).2.2)
    hβ hB3_sum hB3_bounds
  let C_scale : ℝ := max 1 C_f2
  have hC_scale : 0 < C_scale := zero_lt_one.trans_le (le_max_left _ _)
  refine (h1.mono_abs (Eventually.of_forall fun n ω ↦ by
      simp only [biasReducedDensEst_apply, Φ]; exact le_rfl)).mono_right
    hC_scale (Eventually.of_forall fun n ↦ ?_)
  have h2 : C_f2 * b n ^ 2 ≤ C_scale * b n ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have h1' : h₀ n ^ 2 ≤ C_scale * h₀ n ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
  have h3' : Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) / ((n : ℝ) * b n * ℓ (h₀ n))) ≤
      C_scale * Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) / ((n : ℝ) * b n * ℓ (h₀ n))) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left _ _)
  linarith

end UniformFunctionalRates

end Papers.arxiv_2511_16389
