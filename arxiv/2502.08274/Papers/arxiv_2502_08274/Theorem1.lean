module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kuba,
   "A note on mixed Poisson distributions", arXiv:2502.08274 (v1),
   https://arxiv.org/abs/2502.08274v1. Original paper copyright (c) 2025 Markus Kuba, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2502_08274.MixedPoissonDefs
public import Papers.arxiv_2502_08274.MixedPoissonCoupling
public import Papers.arxiv_2502_08274.NormalVarianceMixture
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Theorem 1: Scaling Limits, Convergence in Probability, and Mixed-Poisson CLT

Formalization of Theorem 1 and Remark 1 of Markus Kuba, *A note on mixed
Poisson distributions* (`arXiv:2502.08274v1`), plus two proof-display errata:
1. `theorem1_div_moments` and `theorem1_div_tendstoInDistribution`: under moment determinacy of
   $X \ge 0$, $Y_\rho / \rho \to X$ in all integer moments and in distribution.
2. `theorem1_chebyshev_bound`, `theorem1_div_tendstoInMeasure`, and
   `errata_the1_centered_sq_formula_ne`: assuming only $X \in L^1(P)$ and $X \ge 0$ a.e.,
   Chebyshev's inequality gives $P(|Y_\rho / \rho - X| \ge a) \le \mathbb{E}[X] / (\rho a^2)$ and
   $Y_\rho / \rho \to X$ in probability (with a counterexample to `MomSeqLimit.tex:264-265`).
3. `charFun_sqrt_mul_div_sub`, `tendsto_charFun_sqrt_mul_div_sub`,
   `tendstoInDistribution_sqrt_mul_div_sub`, `theorem1`, `mgf_sqrt_mul_div_sub`,
   `tendsto_mgf_sqrt_mul_div_sub`, and `errata_the1_exp_taylor_sign_ne`: unconditionally,
   $\sqrt{\rho}(Y_\rho / \rho - X) \to \mathcal{N}(0, X)$ in distribution via Lévy's theorem;
   under an exponential-moment hypothesis, MGF convergence holds (with a counterexample to the
   Taylor sign error at `MomSeqLimit.tex:297`).
4. `remark1_poisson_clt` and `nonvacuity_theorem1`: $X \equiv 1$ specialization and a
   non-degenerate two-point Cox-process witness.

## Source correspondence

`MomSeqLimit.tex` (`arXiv:2502.08274v1`), Section 2: Theorem 1
(`\label{the1}`, lines 177–189, 240–310) and Remark 1 (lines 191–193). Errata:
`MomSeqLimit.tex:264-265` (`- 2 \rho \E(XY)` vs `- \frac{2}{\rho} \E(XY)`) and
`MomSeqLimit.tex:297,301` (`- t^2/(2\rho)` vs `+ t^2/(2\rho)`).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2502_08274

/-! ### Part 1: Scaled moment convergence and convergence in distribution -/

private lemma pow_natCast_of_hasLaw_mixedPoissonRealLaw_sep
    {Ω_X Ω_Y : Type*} [MeasurableSpace Ω_X] [MeasurableSpace Ω_Y]
    {P_X : Measure Ω_X} {P_Y : Measure Ω_Y} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {X : Ω_X → ℝ} {Y : Ω_Y → ℕ} {ρ : ℝ}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P_X.map X)) P_Y) (hX : AEMeasurable X P_X)
    (hρ : 0 ≤ ρ) (hX_nn : 0 ≤ᵐ[P_X] X) {s : ℕ} (hXs : Integrable (fun ω ↦ X ω ^ s) P_X) :
    Integrable (fun ω ↦ (Y ω : ℝ) ^ s) P_Y ∧
      ∫ ω, (Y ω : ℝ) ^ s ∂P_Y =
        ∑ j ∈ Finset.range (s + 1),
          (Nat.stirlingSecond s j : ℝ) * ρ ^ j * ∫ ω, X ω ^ j ∂P_X := by
  let P' : Measure (Ω_X × Ω_Y) := P_X.prod P_Y
  have hX' : AEMeasurable (X ∘ Prod.fst) P' :=
    hX.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving
  have hX'_map : P'.map (X ∘ Prod.fst) = P_X.map X := by
    have hX_map : AEMeasurable X (P'.map Prod.fst) := by rwa [measurePreserving_fst.map_eq]
    rw [← AEMeasurable.map_map_of_aemeasurable hX_map measurable_fst.aemeasurable,
      measurePreserving_fst.map_eq]
  have hY' : HasLaw (Y ∘ Prod.snd) (mixedPoissonRealLaw ρ.toNNReal (P'.map (X ∘ Prod.fst))) P' :=
    by rw [hX'_map]; exact hY.comp measurePreserving_snd.hasLaw
  have hXs' : Integrable (fun q : Ω_X × Ω_Y ↦ (X ∘ Prod.fst) q ^ s) P' :=
    (measurePreserving_fst.integrable_comp (g := fun ω ↦ X ω ^ s)
      (hX.pow_const s).aestronglyMeasurable).mpr hXs
  refine ⟨(measurePreserving_snd.integrable_comp (g := fun ω ↦ (Y ω : ℝ) ^ s)
    ((Measurable.of_discrete.comp_aemeasurable hY.aemeasurable).pow_const s).aestronglyMeasurable
    ).mp (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY' hX' hXs').1, ?_⟩
  have h_eq := integral_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY' hX' hρ
    (measurePreserving_fst.quasiMeasurePreserving.ae hX_nn) hXs'
  have h_lhs : ∫ q, ((Y ∘ Prod.snd) q : ℝ) ^ s ∂P' = ∫ ω, (Y ω : ℝ) ^ s ∂P_Y := by
    have h1 := integral_map (μ := P') measurable_snd.aemeasurable (f := fun ω : Ω_Y ↦ (Y ω : ℝ) ^ s)
      (by
        rw [measurePreserving_snd.map_eq]
        exact (Measurable.of_discrete.comp_aemeasurable hY.aemeasurable).pow_const s
          |>.aestronglyMeasurable)
    rw [measurePreserving_snd.map_eq] at h1; exact h1.symm
  rw [h_lhs] at h_eq; rw [h_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := integral_map (μ := P') measurable_fst.aemeasurable (f := fun ω : Ω_X ↦ X ω ^ j) (by
    rw [measurePreserving_fst.map_eq]; exact (hX.pow_const j).aestronglyMeasurable)
  rw [measurePreserving_fst.map_eq] at h1; congr 1; exact h1.symm

/-- Moment convergence in Theorem 1: if `0 ≤ᵐ[P_X] X`, the law of `X` is moment-determinate,
and `Y ρ` eventually has mixed Poisson law `mixedPoissonRealLaw ρ.toNNReal (P_X.map X)`, then
for every `s : ℕ`, `∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂(P_Y ρ) → ∫ ω, X ω ^ s ∂P_X` as `ρ → ∞`. -/
theorem theorem1_div_moments {Ω_X : Type*} [MeasurableSpace Ω_X]
    {Ω_Y : ℝ → Type*} [∀ ρ, MeasurableSpace (Ω_Y ρ)]
    {P_X : Measure Ω_X} [IsProbabilityMeasure P_X]
    {P_Y : (ρ : ℝ) → Measure (Ω_Y ρ)} [∀ ρ, IsProbabilityMeasure (P_Y ρ)]
    {X : Ω_X → ℝ} (hX : AEMeasurable X P_X) (hX_nn : 0 ≤ᵐ[P_X] X)
    (hdet : IsMomentDeterminate ((P_X.map X).toProbabilityMeasure))
    {Y : (ρ : ℝ) → Ω_Y ρ → ℕ}
    (hY : ∀ᶠ ρ in atTop, HasLaw (Y ρ) (mixedPoissonRealLaw ρ.toNNReal (P_X.map X)) (P_Y ρ))
    (s : ℕ) :
    Tendsto (fun ρ : ℝ ↦ ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂(P_Y ρ)) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P_X)) := by
  have hX_pow : ∀ j : ℕ, Integrable (fun ω ↦ X ω ^ j) P_X := fun j ↦
    (integrable_map_measure (continuous_pow j).aestronglyMeasurable hX).mp (hdet.integrable_pow j)
  have h_eq : (fun ρ : ℝ ↦ ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂(P_Y ρ)) =ᶠ[atTop]
      fun ρ : ℝ ↦ (∫ ω, X ω ^ s ∂P_X) + ∑ j ∈ Finset.range s,
        ((Nat.stirlingSecond s j : ℝ) * ∫ ω, X ω ^ j ∂P_X) / ρ ^ (s - j) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hY] with ρ hρ hY_ρ
    rw [show (fun ω ↦ ((Y ρ ω : ℝ) / ρ) ^ s) = fun ω ↦ (1 / ρ ^ s) * (Y ρ ω : ℝ) ^ s by
        ext ω; rw [div_pow, one_div, mul_comm, div_eq_mul_inv],
      integral_const_mul,
      (pow_natCast_of_hasLaw_mixedPoissonRealLaw_sep hY_ρ hX hρ.le hX_nn (hX_pow s)).2,
      Finset.sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, one_mul, mul_add,
      Finset.mul_sum, show (1 / ρ ^ s) * (ρ ^ s * ∫ ω, X ω ^ s ∂P_X) = ∫ ω, X ω ^ s ∂P_X by
        field_simp [hρ.ne'], add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsub : ρ ^ s = ρ ^ j * ρ ^ (s - j) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
    rw [one_div, hsub]; field_simp [hρ.ne']
  have h0 : Tendsto (fun ρ : ℝ ↦ ∑ j ∈ Finset.range s,
      ((Nat.stirlingSecond s j : ℝ) * ∫ ω, X ω ^ j ∂P_X) / ρ ^ (s - j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range s) fun j hj ↦ tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)) :
        Tendsto (fun ρ : ℝ ↦ ρ ^ (s - j)) atTop atTop)
  exact (by simpa using tendsto_const_nhds.add h0 :
    Tendsto (fun ρ : ℝ ↦ (∫ ω, X ω ^ s ∂P_X) + ∑ j ∈ Finset.range s,
      ((Nat.stirlingSecond s j : ℝ) * ∫ ω, X ω ^ j ∂P_X) / ρ ^ (s - j)) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P_X))).congr' h_eq.symm

/-- Convergence in distribution in Theorem 1: under moment determinacy of `X ≥ 0`,
`Y ρ / ρ → X` in distribution (`TendstoInDistribution`) as `ρ → ∞`. -/
theorem theorem1_div_tendstoInDistribution {Ω_X : Type*} [MeasurableSpace Ω_X]
    {Ω_Y : ℝ → Type*} [∀ ρ, MeasurableSpace (Ω_Y ρ)]
    {P_X : Measure Ω_X} [IsProbabilityMeasure P_X]
    {P_Y : (ρ : ℝ) → Measure (Ω_Y ρ)} [∀ ρ, IsProbabilityMeasure (P_Y ρ)]
    {X : Ω_X → ℝ} (hX : AEMeasurable X P_X) (hX_nn : 0 ≤ᵐ[P_X] X)
    (hdet : IsMomentDeterminate ((P_X.map X).toProbabilityMeasure))
    {Y : (ρ : ℝ) → Ω_Y ρ → ℕ} (hY_meas : ∀ ρ : ℝ, AEMeasurable (Y ρ) (P_Y ρ))
    (hY : ∀ᶠ ρ in atTop, HasLaw (Y ρ) (mixedPoissonRealLaw ρ.toNNReal (P_X.map X)) (P_Y ρ)) :
    TendstoInDistribution (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop X P_Y P_X := by
  have h_ae : ∀ ρ : ℝ, AEMeasurable (fun ω ↦ (Y ρ ω : ℝ) / ρ) (P_Y ρ) := fun ρ ↦
    (Measurable.of_discrete.comp_aemeasurable (hY_meas ρ)).div_const ρ
  rw [MeasureTheory.tendstoInDistribution_iff_forall_seq_tendsto h_ae hX]
  intro u hu
  refine ⟨fun n ↦ h_ae (u n), hX, ?_⟩
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ((P_Y (u n)).map fun ω ↦ (Y (u n) ω : ℝ) / u n).toProbabilityMeasure
  let μ : ProbabilityMeasure ℝ := (P_X.map X).toProbabilityMeasure
  have hX_pow : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P_X := fun k ↦
    (integrable_map_measure (continuous_pow k).aestronglyMeasurable hX).mp (hdet.integrable_pow k)
  refine ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
    (μs := μs) (μ := μ) hdet (fun k ↦ ?_) (fun k ↦ ?_)
  · filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ)), hu.eventually hY] with n hn hYn
    rw [show (μs n : Measure ℝ) = (P_Y (u n)).map (fun ω ↦ (Y (u n) ω : ℝ) / u n) from rfl,
      integrable_map_measure (continuous_pow k).aestronglyMeasurable (h_ae (u n))]
    change Integrable (fun ω ↦ ((Y (u n) ω : ℝ) / u n) ^ k) (P_Y (u n))
    rw [show (fun ω ↦ ((Y (u n) ω : ℝ) / u n) ^ k) =
        fun ω ↦ (1 / u n ^ k) * (Y (u n) ω : ℝ) ^ k by
          ext ω; rw [div_pow, one_div, mul_comm, div_eq_mul_inv]]
    exact (pow_natCast_of_hasLaw_mixedPoissonRealLaw_sep hYn hX hn.le hX_nn
      (hX_pow k)).1.const_mul _
  · have h_lhs : (fun n : ℕ ↦ ∫ x : ℝ, x ^ k ∂(μs n : Measure ℝ)) =
        fun n : ℕ ↦ ∫ ω, ((Y (u n) ω : ℝ) / u n) ^ k ∂(P_Y (u n)) := by
      ext n; exact integral_map (h_ae (u n)) (continuous_pow k).aestronglyMeasurable
    rw [h_lhs, show (μ : Measure ℝ) = P_X.map X from rfl,
      integral_map hX (continuous_pow k).aestronglyMeasurable]
    exact (theorem1_div_moments hX hX_nn hdet hY k).comp hu

/-! ### Part 2: Convergence in probability via Chebyshev's inequality -/

/-- Sharp Chebyshev bound in Theorem 1: assuming only `0 ≤ᵐ[P] X` and `Integrable X P` (no moment
determinacy or second moment required), for `0 < ρ`, `0 < a`, and
`HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P`,
`P.real {ω | a ≤ |(Y ω : ℝ) / ρ - X ω|} ≤ (∫ ω, X ω ∂P) / (ρ * a ^ 2)`. -/
theorem theorem1_chebyshev_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hX_nn : 0 ≤ᵐ[P] X) (hX_int : Integrable X P)
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) :
    P.real {ω | a ≤ |(Y ω : ℝ) / ρ - X ω|} ≤ (∫ ω, X ω ∂P) / (ρ * a ^ 2) := by
  have hint := integrable_div_sub_sq_of_hasCondDistrib_poissonRateKernel h hρ hX_nn hX_int
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω ↦ ((Y ω : ℝ) / ρ - X ω) ^ 2) (ae_of_all _ fun ω ↦ sq_nonneg _) hint (a ^ 2)
  have hset : {ω | a ≤ |(Y ω : ℝ) / ρ - X ω|} = {ω | a ^ 2 ≤ ((Y ω : ℝ) / ρ - X ω) ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq, ← sq_abs ((Y ω : ℝ) / ρ - X ω)]
    exact ⟨fun hle ↦ pow_le_pow_left₀ ha.le hle 2, fun hsq ↦ by
      by_contra! hlt; linarith [sq_lt_sq' (by linarith [abs_nonneg ((Y ω : ℝ) / ρ - X ω)]) hlt]⟩
  rw [hset, le_div_iff₀ (mul_pos hρ (sq_pos_of_pos ha))]
  calc P.real {ω | a ^ 2 ≤ ((Y ω : ℝ) / ρ - X ω) ^ 2} * (ρ * a ^ 2)
    _ = ρ * (a ^ 2 * P.real {ω | a ^ 2 ≤ ((Y ω : ℝ) / ρ - X ω) ^ 2}) := by ring
    _ ≤ ρ * ∫ ω, ((Y ω : ℝ) / ρ - X ω) ^ 2 ∂P := mul_le_mul_of_nonneg_left hmarkov hρ.le
    _ = ∫ ω, X ω ∂P := by
        rw [integral_div_sub_sq_of_hasCondDistrib_poissonRateKernel h hρ hX_nn hX_int,
          mul_div_cancel₀ _ hρ.ne']

/-- Convergence in probability in Theorem 1: assuming only `0 ≤ᵐ[P] X`, `Integrable X P`, and
`∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P`,
`Y ρ / ρ → X` in `P`-measure as `ρ → ∞`. -/
theorem theorem1_div_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {Y : ℝ → Ω → ℕ}
    (hX_nn : 0 ≤ᵐ[P] X) (hX_int : Integrable X P)
    (hY : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P) :
    TendstoInMeasure P (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop X := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro a ha
  have hupper : Tendsto (fun ρ : ℝ ↦ (∫ ω, X ω ∂P) / (ρ * a ^ 2)) atTop (𝓝 0) := by
    rw [show (fun ρ : ℝ ↦ (∫ ω, X ω ∂P) / (ρ * a ^ 2)) =
        fun ρ : ℝ ↦ ((∫ ω, X ω ∂P) / a ^ 2) * ρ⁻¹ by ext ρ; ring,
      ← mul_zero ((∫ ω, X ω ∂P) / a ^ 2)]
    exact tendsto_const_nhds.mul tendsto_inv_atTop_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper
  filter_upwards [eventually_gt_atTop (0 : ℝ), hY] with ρ hρ hY_ρ
  simpa only [Real.norm_eq_abs] using theorem1_chebyshev_bound hρ ha hX_nn hX_int hY_ρ

private lemma hasCondDistrib_const_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℕ} {ρ : ℝ} (hY : HasLaw Y (poissonMeasure ρ.toNNReal) P) :
    HasCondDistrib Y (fun _ : Ω ↦ (1 : ℝ)) (poissonRateKernel ρ.toNNReal) P := by
  refine ⟨measurable_const.aemeasurable.prodMk hY.aemeasurable, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul]
  ext B hB
  rw [Measure.map_apply_of_aemeasurable (measurable_const.aemeasurable.prodMk hY.aemeasurable) hB,
    Measure.compProd_apply hB, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hB),
    poissonRateKernel_apply, Real.toNNReal_one, mul_one]
  change P (Y ⁻¹' (Prod.mk (1 : ℝ) ⁻¹' B)) = _
  rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable (hB.preimage measurable_prodMk_left),
    hY.map_eq]

/-- Counterexample to the misprinted intermediate expansion in the proof of Theorem 1
(`MomSeqLimit.tex:264-265`): for `X ≡ 1`, `ρ = 2`, and `Y ∼ Po(2)`, the true value of
`∫ ω, ((Y ω : ℝ) / ρ - X ω) ^ 2 ∂P` is `1 / 2`, whereas the literal expression
`(1 / ρ ^ 2) * ∫ ω, (Y ω : ℝ) ^ 2 ∂P - 2 * ρ * ∫ ω, X ω * (Y ω : ℝ) ∂P + ∫ ω, X ω ^ 2 ∂P`
equals `-11 / 2`. -/
theorem errata_the1_centered_sq_formula_ne :
    let P : Measure ℕ := poissonMeasure (2 : ℝ≥0)
    let X : ℕ → ℝ := fun _ ↦ 1
    let Y : ℕ → ℕ := id
    let ρ : ℝ := 2
    HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P ∧
      ∫ ω, ((Y ω : ℝ) / ρ - X ω) ^ 2 ∂P = 1 / 2 ∧
      (1 / ρ ^ 2) * ∫ ω, (Y ω : ℝ) ^ 2 ∂P - 2 * ρ * ∫ ω, X ω * (Y ω : ℝ) ∂P +
        ∫ ω, X ω ^ 2 ∂P = -11 / 2 ∧
      ∫ ω, ((Y ω : ℝ) / ρ - X ω) ^ 2 ∂P ≠
        (1 / ρ ^ 2) * ∫ ω, (Y ω : ℝ) ^ 2 ∂P - 2 * ρ * ∫ ω, X ω * (Y ω : ℝ) ∂P +
          ∫ ω, X ω ^ 2 ∂P := by
  intro P X Y ρ
  have hcond : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P :=
    hasCondDistrib_const_one ⟨aemeasurable_id, by rw [Measure.map_id]; norm_num [P, ρ]⟩
  have htrue : ∫ ω, ((Y ω : ℝ) / ρ - X ω) ^ 2 ∂P = 1 / 2 := by
    rw [integral_div_sub_sq_of_hasCondDistrib_poissonRateKernel hcond (by norm_num)
      (ae_of_all _ fun _ ↦ zero_le_one) (integrable_const _)]
    simp [X, ρ]
  have hY2 : ∫ ω, (Y ω : ℝ) ^ 2 ∂P = 6 := by
    have hsq := TauCeti.Probability.integral_sq_map_cast_poissonMeasure (2 : ℝ≥0)
    rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hsq
    norm_num at hsq; exact hsq
  have herr : (1 / ρ ^ 2) * ∫ ω, (Y ω : ℝ) ^ 2 ∂P - 2 * ρ * ∫ ω, X ω * (Y ω : ℝ) ∂P +
      ∫ ω, X ω ^ 2 ∂P = -11 / 2 := by
    rw [hY2, show ∫ ω, X ω * (Y ω : ℝ) ∂P = 2 by simp [P, X, Y]]
    simp only [X, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]; norm_num [ρ]
  exact ⟨hcond, htrue, herr, by rw [htrue, herr]; norm_num⟩

/-! ### Part 3: Central Limit Theorem, MGF Convergence, and Remark 1 -/

private lemma sqrt_div_self {ρ : ℝ} (hρ : 0 < ρ) : Real.sqrt ρ / ρ = 1 / Real.sqrt ρ := by
  conv_lhs => rhs; rw [← Real.mul_self_sqrt hρ.le]
  field_simp [(Real.sqrt_pos.mpr hρ).ne']

private lemma integral_poissonRateKernel_complex_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (h : HasCondDistrib Y X (poissonRateKernel ρ) P) {f : ℝ × ℕ → ℂ} (hf_meas : Measurable f)
    (hf : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P =
      ∫ ω, (∫ ℓ, f (X ω, ℓ) ∂poissonMeasure (ρ * Real.toNNReal (X ω))) ∂P := by
  have hf_comp : Integrable f ((P.map X) ⊗ₘ poissonRateKernel ρ) := by
    rw [← h.map_eq]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable h.aemeasurable).mpr hf
  calc ∫ ω, f (X ω, Y ω) ∂P
    _ = ∫ z, f z ∂((P.map X) ⊗ₘ poissonRateKernel ρ) := by
        rw [← h.map_eq, integral_map h.aemeasurable hf_meas.aestronglyMeasurable]
    _ = ∫ x, (∫ ℓ, f (x, ℓ) ∂poissonRateKernel ρ x) ∂(P.map X) :=
        Measure.integral_compProd hf_comp
    _ = ∫ ω, (∫ ℓ, f (X ω, ℓ) ∂poissonMeasure (ρ * Real.toNNReal (X ω))) ∂P := by
        simpa only [poissonRateKernel_apply] using integral_map h.aemeasurable_fst
          (hf_meas.stronglyMeasurable.integral_kernel_prod_right'
            (κ := poissonRateKernel ρ)).aestronglyMeasurable

/-- Exact characteristic function identity for the scaled centered mixed Poisson variable
`√ρ * (Y / ρ - X)` at fixed `0 < ρ`. -/
theorem charFun_sqrt_mul_div_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hX_nn : 0 ≤ᵐ[P] X) (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) (t : ℝ) :
    charFun (P.map fun ω ↦ Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω)) t =
      ∫ ω, Complex.exp ((X ω : ℂ) *
        ((ρ : ℂ) * (Complex.exp (Complex.I * (t : ℂ) / (Real.sqrt ρ : ℂ)) - 1) -
          Complex.I * (t : ℂ) * (Real.sqrt ρ : ℂ))) ∂P := by
  have hW_ae : AEMeasurable (fun ω ↦ Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω)) P :=
    ((Measurable.of_discrete.comp_aemeasurable h.aemeasurable_snd).div_const ρ |>.sub
      h.aemeasurable_fst).const_mul (Real.sqrt ρ)
  let f : ℝ × ℕ → ℂ := fun p ↦
    Complex.exp (((t * (Real.sqrt ρ * ((p.2 : ℝ) / ρ - p.1)) : ℝ) : ℂ) * Complex.I)
  have hf_meas : Measurable f := by fun_prop
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      (hf_meas.comp_aemeasurable h.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simp only [f]; rw [Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, integral_map hW_ae (by fun_prop),
    show (fun ω ↦ Complex.exp ((t : ℂ) *
        ((Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω) : ℝ) : ℂ) * Complex.I)) =
      fun ω ↦ f (X ω, Y ω) by ext ω; simp [f, mul_assoc],
    integral_poissonRateKernel_complex_of_hasCondDistrib h hf_meas hf_int]
  refine integral_congr_ae ?_
  filter_upwards [hX_nn] with ω hω
  set r : ℝ≥0 := ρ.toNNReal * Real.toNNReal (X ω)
  have hdiv : (Real.sqrt ρ : ℂ) / (ρ : ℂ) = 1 / (Real.sqrt ρ : ℂ) := by
    exact_mod_cast sqrt_div_self hρ
  have hsplit : ∀ ℓ : ℕ, f (X ω, ℓ) =
      Complex.exp (-(Complex.I * (t : ℂ) * (Real.sqrt ρ : ℂ) * (X ω : ℂ))) *
        Complex.exp ((((ℓ : ℝ) * (t / Real.sqrt ρ) : ℝ) : ℂ) * Complex.I) := fun ℓ ↦ by
    dsimp only [f]; rw [← Complex.exp_add]; congr 1; push_cast
    calc ((t : ℂ) * ((Real.sqrt ρ : ℂ) * ((ℓ : ℂ) / (ρ : ℂ) - (X ω : ℂ)))) * Complex.I
      _ = Complex.I * (t : ℂ) * (ℓ : ℂ) * ((Real.sqrt ρ : ℂ) / (ρ : ℂ)) -
          Complex.I * (t : ℂ) * (Real.sqrt ρ : ℂ) * (X ω : ℂ) := by ring
      _ = -(Complex.I * (t : ℂ) * (Real.sqrt ρ : ℂ) * (X ω : ℂ)) +
          ((ℓ : ℂ) * ((t : ℂ) / (Real.sqrt ρ : ℂ))) * Complex.I := by rw [hdiv]; ring
  simp_rw [hsplit, integral_const_mul]
  have hchar : ∫ ℓ : ℕ, Complex.exp ((((ℓ : ℝ) * (t / Real.sqrt ρ) : ℝ) : ℂ) * Complex.I)
      ∂poissonMeasure r =
      Complex.exp ((r : ℂ) * (Complex.exp (((t / Real.sqrt ρ : ℝ) : ℂ) * Complex.I) - 1)) := by
    have hc := ProbabilityTheory.charFun_map_cast_poissonMeasure r (t / Real.sqrt ρ)
    rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hc
    rwa [show (fun ℓ : ℕ ↦ Complex.exp ((((ℓ : ℝ) * (t / Real.sqrt ρ) : ℝ) : ℂ) * Complex.I)) =
      fun x : ℕ ↦ Complex.exp (((t / Real.sqrt ρ : ℝ) : ℂ) * (x : ℂ) * Complex.I) by
        ext ℓ; push_cast; ring]
  rw [hchar, ← Complex.exp_add]; congr 1
  have hrC : (r : ℂ) = (ρ : ℂ) * (X ω : ℂ) := by
    exact_mod_cast (by
      simp only [r, NNReal.coe_mul, Real.coe_toNNReal ρ hρ.le, Real.coe_toNNReal (X ω) hω])
  rw [hrC]; push_cast; ring

private lemma tendsto_complex_exp_exponent (t : ℝ) :
    Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) *
      (Complex.exp (Complex.I * (t : ℂ) / (Real.sqrt ρ : ℂ)) - 1) -
        Complex.I * (t : ℂ) * (Real.sqrt ρ : ℂ))
      atTop (𝓝 (-((t : ℂ) ^ 2) / 2)) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_id
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_const_nhds.div_atTop hsqrt_top :
      Tendsto (fun ρ : ℝ ↦ |t| / Real.sqrt ρ) _ _).eventually (gt_mem_nhds zero_lt_one),
    (tendsto_const_nhds.div_atTop hsqrt_top :
      Tendsto (fun ρ : ℝ ↦ |t| ^ 3 / Real.sqrt ρ) _ _).eventually (gt_mem_nhds hε)] with
    ρ hρ hrat hcub
  set z : ℂ := Complex.I * (t : ℂ) / (Real.sqrt ρ : ℂ)
  have hz_norm : ‖z‖ = |t| / Real.sqrt ρ := by
    simp [z, Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ρ)]
  have hbound := Complex.exp_bound (hz_norm ▸ hrat.le) (n := 3) (by decide)
  rw [show ∑ m ∈ Finset.range 3, z ^ m / m.factorial = 1 + z + z ^ 2 / 2 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hbound
  have hsqC : (ρ : ℂ) = (Real.sqrt ρ : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hρ.le).symm
  have hρz : (ρ : ℂ) * z = Complex.I * (t : ℂ) * (Real.sqrt ρ : ℂ) := by
    dsimp only [z]; rw [hsqC]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne']
  have hρz2 : (ρ : ℂ) * (z ^ 2 / 2) = -((t : ℂ) ^ 2) / 2 := by
    dsimp only [z]; rw [div_pow, mul_pow, Complex.I_sq, neg_one_mul, ← hsqC]
    field_simp [Complex.ofReal_ne_zero.mpr hρ.ne']
  rw [dist_eq_norm, show (ρ : ℂ) * (Complex.exp z - 1) -
      Complex.I * (t : ℂ) * (Real.sqrt ρ : ℂ) - (-((t : ℂ) ^ 2) / 2) =
      (ρ : ℂ) * (Complex.exp z - (1 + z + z ^ 2 / 2)) by rw [← hρz, ← hρz2]; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  calc ρ * ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
    _ ≤ ρ * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_left (hbound.trans (mul_le_of_le_one_right
        (pow_nonneg (norm_nonneg _) 3) (by norm_num [Nat.factorial]))) hρ.le
    _ = |t| ^ 3 / Real.sqrt ρ := by
        rw [hz_norm, div_pow, show Real.sqrt ρ ^ 3 = Real.sqrt ρ ^ 2 * Real.sqrt ρ by ring,
          Real.sq_sqrt hρ.le]
        field_simp [(Real.sqrt_pos.mpr hρ).ne']
    _ < ε := hcub

/-- Unconditional characteristic-function convergence in Theorem 1 (requiring NO moment
assumptions on `X`): for any `AEMeasurable X P` with `0 ≤ᵐ[P] X`,
`charFun (P.map fun ω ↦ √ρ * (Y ρ ω / ρ - X ω)) t → charFun (normalVarianceMixture (P.map X)) t`
as `ρ → ∞`. -/
theorem tendsto_charFun_sqrt_mul_div_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nn : 0 ≤ᵐ[P] X)
    {Y : ℝ → Ω → ℕ}
    (hY : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P) (t : ℝ) :
    Tendsto (fun ρ : ℝ ↦ charFun (P.map fun ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) t)
      atTop (𝓝 (charFun (normalVarianceMixture (P.map X)) t)) := by
  let g : ℝ → ℂ := fun ρ ↦
    (ρ : ℂ) * (Complex.exp (Complex.I * (t : ℂ) / (Real.sqrt ρ : ℂ)) - 1) -
      Complex.I * (t : ℂ) * (Real.sqrt ρ : ℂ)
  have hF_tend : Tendsto (fun ρ : ℝ ↦ ∫ ω, Complex.exp ((X ω : ℂ) * g ρ) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (-((t : ℂ) ^ 2 * (X ω : ℂ)) / 2) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
      (Eventually.of_forall fun ρ ↦ (Complex.continuous_exp.measurable.comp_aemeasurable
        ((Complex.continuous_ofReal.measurable.comp_aemeasurable hX).mul_const (g ρ))
        ).aestronglyMeasurable)
      ?_ (integrable_const (1 : ℝ)) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
      filter_upwards [hX_nn] with ω hω
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre_g : (g ρ).re = ρ * (Real.cos (t / Real.sqrt ρ) - 1) := by
        have harg : Complex.I * (t : ℂ) / (Real.sqrt ρ : ℂ) =
            ((t / Real.sqrt ρ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        simp only [g, harg, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.one_re, Complex.I_re, Complex.I_im, mul_zero]
        rw [Complex.exp_ofReal_mul_I_re]
      rw [show ((X ω : ℂ) * g ρ).re = X ω * (g ρ).re by simp, hre_g]
      exact mul_nonpos_of_nonneg_of_nonpos hω
        (mul_nonpos_of_nonneg_of_nonpos hρ (sub_nonpos.mpr (Real.cos_le_one _)))
    · refine ae_of_all _ fun ω ↦ ?_
      have hexp := (Complex.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul (tendsto_complex_exp_exponent t) :
          Tendsto (fun ρ ↦ (X ω : ℂ) * g ρ) atTop (𝓝 ((X ω : ℂ) * (-((t : ℂ) ^ 2) / 2))))
      rwa [show (X ω : ℂ) * (-((t : ℂ) ^ 2) / 2) = -((t : ℂ) ^ 2 * (X ω : ℂ)) / 2 by ring]
        at hexp
  rw [charFun_normalVarianceMixture_map hX hX_nn t]
  refine hF_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hY] with ρ hρ hY_ρ
  exact (charFun_sqrt_mul_div_sub hρ hX_nn hY_ρ t).symm

/-- Unconditional Central Limit Theorem in Theorem 1 (requiring NO moment assumptions on `X`):
if `0 ≤ᵐ[P] X`, `Y ρ` is `P`-a.e. measurable for all `ρ > 0`, and
`∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P`, then
`√ρ * (Y ρ / ρ - X) → N(0, X)` in distribution as `ρ → ∞`. -/
theorem tendstoInDistribution_sqrt_mul_div_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nn : 0 ≤ᵐ[P] X)
    {Y : ℝ → Ω → ℕ} (hY_meas : ∀ ρ : ℝ, 0 < ρ → AEMeasurable (Y ρ) P)
    (hY : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P) :
    TendstoInDistribution (fun ρ ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (normalVarianceMixture (P.map X)) := by
  have hW_ae : ∀ ρ : ℝ, AEMeasurable (fun ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) P := by
    intro ρ; rcases le_or_gt ρ 0 with hρ | hρ
    · rw [show (fun ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) = fun _ ↦ 0 by
        ext ω; rw [Real.sqrt_eq_zero_of_nonpos hρ, zero_mul]]; exact aemeasurable_const
    · exact ((Measurable.of_discrete.comp_aemeasurable (hY_meas ρ hρ)).div_const ρ |>.sub
        hX).const_mul (Real.sqrt ρ)
  rw [MeasureTheory.tendstoInDistribution_iff_forall_seq_tendsto hW_ae aemeasurable_id]
  intro u hu
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ hW_ae (u n)) aemeasurable_id fun t ↦ ?_
  simpa only [Measure.map_id, Function.comp_def] using
    (tendsto_charFun_sqrt_mul_div_sub hX hX_nn hY t).comp hu

/-- **Theorem 1** (`\label{the1}` of `MomSeqLimit.tex`): for a nonnegative random variable `X`
whose distribution is moment-determinate and a family `(Y ρ)` with
`∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P`, as `ρ → ∞`:
1. every `s`-th moment of `Y ρ / ρ` converges to `∫ ω, X ω ^ s ∂P`,
2. `Y ρ / ρ → X` in distribution,
3. `Y ρ / ρ → X` in probability (`TendstoInMeasure`), and
4. `√ρ * (Y ρ / ρ - X) → N(0, X)` in distribution (`normalVarianceMixture (P.map X)`). -/
theorem theorem1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nn : 0 ≤ᵐ[P] X)
    (hdet : IsMomentDeterminate ((P.map X).toProbabilityMeasure))
    {Y : ℝ → Ω → ℕ} (hY_meas : ∀ ρ : ℝ, AEMeasurable (Y ρ) P)
    (hY : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P) :
    (∀ s : ℕ, Tendsto (fun ρ : ℝ ↦ ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂P) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P))) ∧
    TendstoInDistribution (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop X (fun _ ↦ P) P ∧
    TendstoInMeasure P (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop X ∧
    TendstoInDistribution (fun ρ ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (normalVarianceMixture (P.map X)) := by
  have hY_law : ∀ᶠ ρ in atTop, HasLaw (Y ρ) (mixedPoissonRealLaw ρ.toNNReal (P.map X)) P :=
    hY.mono fun _ h ↦ hasLaw_mixedPoissonRealLaw_of_hasCondDistrib h
  have hX_int : Integrable X P := by
    simpa only [Function.comp_def, pow_one] using
      (integrable_map_measure (continuous_pow 1).aestronglyMeasurable hX).mp
        (hdet.integrable_pow 1)
  exact ⟨theorem1_div_moments hX hX_nn hdet hY_law,
    theorem1_div_tendstoInDistribution hX hX_nn hdet hY_meas hY_law,
    theorem1_div_tendstoInMeasure hX_nn hX_int hY,
    tendstoInDistribution_sqrt_mul_div_sub hX hX_nn (fun ρ _ ↦ hY_meas ρ) hY⟩

/-! ### Moment-generating function convergence and Taylor sign erratum -/

/-- Exact MGF identity for `√ρ * (Y / ρ - X)` at fixed `0 < ρ` and `t : ℝ`, whenever
`ω ↦ exp (X ω * (ρ * (exp (t / √ρ) - 1) - t * √ρ))` is `P`-integrable. -/
theorem mgf_sqrt_mul_div_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hX_nn : 0 ≤ᵐ[P] X)
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) (t : ℝ)
    (hint : Integrable (fun ω ↦
      Real.exp (X ω * (ρ * (Real.exp (t / Real.sqrt ρ) - 1) - t * Real.sqrt ρ))) P) :
    Integrable (fun ω ↦ Real.exp (t * (Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω)))) P ∧
      mgf (fun ω ↦ Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω)) P t =
        ∫ ω, Real.exp (X ω * (ρ * (Real.exp (t / Real.sqrt ρ) - 1) - t * Real.sqrt ρ)) ∂P := by
  let f : ℝ × ℕ → ℝ := fun p ↦ Real.exp (t * (Real.sqrt ρ * ((p.2 : ℝ) / ρ - p.1)))
  have hf_meas : Measurable f := by fun_prop
  have hinner : ∀ x : ℝ,
      Integrable (fun ℓ : ℕ ↦ f (x, ℓ)) (poissonMeasure (ρ.toNNReal * Real.toNNReal x)) ∧
      ∫ ℓ : ℕ, f (x, ℓ) ∂poissonMeasure (ρ.toNNReal * Real.toNNReal x) =
        Real.exp (-(t * Real.sqrt ρ * x)) *
          Real.exp (((ρ.toNNReal * Real.toNNReal x : ℝ≥0) : ℝ) *
            (Real.exp (t / Real.sqrt ρ) - 1)) := by
    intro x; set r : ℝ≥0 := ρ.toNNReal * Real.toNNReal x
    rw [show (fun ℓ : ℕ ↦ f (x, ℓ)) = fun ℓ : ℕ ↦
        Real.exp (-(t * Real.sqrt ρ * x)) * Real.exp ((t / Real.sqrt ρ) * (ℓ : ℝ)) by
      ext ℓ; dsimp only [f]; rw [← Real.exp_add]; congr 1
      calc t * (Real.sqrt ρ * ((ℓ : ℝ) / ρ - x))
        _ = t * (ℓ : ℝ) * (Real.sqrt ρ / ρ) - t * Real.sqrt ρ * x := by ring
        _ = -(t * Real.sqrt ρ * x) + t / Real.sqrt ρ * (ℓ : ℝ) := by rw [sqrt_div_self hρ]; ring]
    have hexp_int : Integrable (fun ℓ : ℕ ↦ Real.exp ((t / Real.sqrt ρ) * (ℓ : ℝ)))
        (poissonMeasure r) :=
      (integrable_map_measure (g := fun z : ℝ ↦ Real.exp ((t / Real.sqrt ρ) * z))
        (by fun_prop) Measurable.of_discrete.aemeasurable).mp
        (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r (t / Real.sqrt ρ))
    refine ⟨hexp_int.const_mul _, ?_⟩
    rw [integral_const_mul]; congr 1
    have hmgf := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) (t / Real.sqrt ρ)
    rwa [mgf, integral_map Measurable.of_discrete.aemeasurable
      ((measurable_const_mul _).exp.aestronglyMeasurable)] at hmgf
  have houter_ae :
      (fun ω ↦ ∫ ℓ : ℕ, f (X ω, ℓ) ∂poissonMeasure (ρ.toNNReal * Real.toNNReal (X ω))) =ᵐ[P]
        fun ω ↦ Real.exp (X ω * (ρ * (Real.exp (t / Real.sqrt ρ) - 1) - t * Real.sqrt ρ)) := by
    filter_upwards [hX_nn] with ω hω
    rw [(hinner (X ω)).2, ← Real.exp_add]
    congr 1; simp only [NNReal.coe_mul, Real.coe_toNNReal ρ hρ.le, Real.coe_toNNReal (X ω) hω]
    ring
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P := by
    rw [integrable_poissonRateKernel_iff_of_hasCondDistrib h hf_meas]
    refine ⟨ae_of_all _ fun x ↦ (hinner x).1, hint.congr (houter_ae.symm.mono fun ω hω ↦ ?_)⟩
    dsimp only
    rw [show (fun ℓ : ℕ ↦ ‖f (X ω, ℓ)‖) = fun ℓ : ℕ ↦ f (X ω, ℓ) from
      funext fun ℓ ↦ Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hω
  refine ⟨hf_int, ?_⟩
  change ∫ ω, f (X ω, Y ω) ∂P = _
  rw [integral_poissonRateKernel_of_hasCondDistrib h hf_meas hf_int]
  exact integral_congr_ae houter_ae

private lemma tendsto_real_exp_exponent (t : ℝ) :
    Tendsto (fun ρ : ℝ ↦ ρ * (Real.exp (t / Real.sqrt ρ) - 1) - t * Real.sqrt ρ)
      atTop (𝓝 (t ^ 2 / 2)) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_id
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_const_nhds.div_atTop hsqrt_top :
      Tendsto (fun ρ : ℝ ↦ |t| / Real.sqrt ρ) _ _).eventually (gt_mem_nhds zero_lt_one),
    (tendsto_const_nhds.div_atTop hsqrt_top :
      Tendsto (fun ρ : ℝ ↦ |t| ^ 3 / Real.sqrt ρ) _ _).eventually (gt_mem_nhds hε)] with
    ρ hρ hrat hcub
  set u : ℝ := t / Real.sqrt ρ
  have hu_abs : |u| = |t| / Real.sqrt ρ := by
    simp [u, abs_div, abs_of_nonneg (Real.sqrt_nonneg ρ)]
  have hbound := Real.exp_bound (hu_abs ▸ hrat.le) (n := 3) (by decide)
  rw [show ∑ m ∈ Finset.range 3, u ^ m / m.factorial = 1 + u + u ^ 2 / 2 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hbound
  have hsq : ρ = Real.sqrt ρ ^ 2 := (Real.sq_sqrt hρ.le).symm
  have hsqrt_ne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hρu : ρ * u = t * Real.sqrt ρ := by
    dsimp only [u]; (conv_lhs => lhs; rw [hsq]); field_simp [hsqrt_ne]
  have hρu2 : ρ * (u ^ 2 / 2) = t ^ 2 / 2 := by
    dsimp only [u]; rw [div_pow, ← hsq]; field_simp [hρ.ne']
  rw [Real.dist_eq, show ρ * (Real.exp u - 1) - t * Real.sqrt ρ - t ^ 2 / 2 =
      ρ * (Real.exp u - (1 + u + u ^ 2 / 2)) by rw [← hρu, ← hρu2]; ring,
    abs_mul, abs_of_nonneg hρ.le]
  calc ρ * |Real.exp u - (1 + u + u ^ 2 / 2)|
    _ ≤ ρ * |u| ^ 3 := mul_le_mul_of_nonneg_left (hbound.trans (mul_le_of_le_one_right
        (pow_nonneg (abs_nonneg _) 3) (by norm_num [Nat.factorial]))) hρ.le
    _ = |t| ^ 3 / Real.sqrt ρ := by
        rw [hu_abs, div_pow, show Real.sqrt ρ ^ 3 = Real.sqrt ρ ^ 2 * Real.sqrt ρ by ring,
          Real.sq_sqrt hρ.le]
        field_simp [hsqrt_ne]
    _ < ε := hcub

/-- Moment-generating function convergence in Theorem 1: if
`∃ δ > 0, Integrable (fun ω ↦ Real.exp ((t ^ 2 / 2 + δ) * X ω)) P`, then eventually
`mgf (fun ω ↦ √ρ * (Y ρ ω / ρ - X ω)) P t = ∫ ω, exp (X ω * (ρ * (exp (t / √ρ) - 1) - t * √ρ)) ∂P`
and it converges to `mgf id (normalVarianceMixture (P.map X)) t` as `ρ → ∞`. -/
theorem tendsto_mgf_sqrt_mul_div_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nn : 0 ≤ᵐ[P] X)
    {Y : ℝ → Ω → ℕ}
    (hY : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P) (t : ℝ)
    (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp ((t ^ 2 / 2 + δ) * X ω)) P) :
    (∀ᶠ ρ in atTop,
      mgf (fun ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) P t =
        ∫ ω, Real.exp (X ω * (ρ * (Real.exp (t / Real.sqrt ρ) - 1) - t * Real.sqrt ρ)) ∂P) ∧
    Tendsto (fun ρ : ℝ ↦ mgf (fun ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) P t) atTop
      (𝓝 (mgf id (normalVarianceMixture (P.map X)) t)) := by
  obtain ⟨δ, hδ_pos, hδ_int⟩ := hδ
  let c : ℝ → ℝ := fun ρ ↦ ρ * (Real.exp (t / Real.sqrt ρ) - 1) - t * Real.sqrt ρ
  have hc_tend : Tendsto c atTop (𝓝 (t ^ 2 / 2)) := tendsto_real_exp_exponent t
  have hc_le : ∀ᶠ ρ in atTop, c ρ ≤ t ^ 2 / 2 + δ :=
    hc_tend.eventually (ge_mem_nhds (by linarith))
  have hle_exp : ∀ a ≤ t ^ 2 / 2 + δ, ∀ᵐ ω ∂P,
      ‖Real.exp (X ω * a)‖ ≤ Real.exp ((t ^ 2 / 2 + δ) * X ω) := fun a ha ↦ by
    filter_upwards [hX_nn] with ω hω
    simp only [Pi.zero_apply] at hω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]; nlinarith
  have hint_c : ∀ᶠ ρ in atTop, Integrable (fun ω ↦ Real.exp (X ω * c ρ)) P :=
    hc_le.mono fun ρ hρ ↦ hδ_int.mono' ((hX.mul_const (c ρ)).exp.aestronglyMeasurable)
      (hle_exp _ hρ)
  have hmgf_eq : ∀ᶠ ρ in atTop,
      mgf (fun ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) P t =
        ∫ ω, Real.exp (X ω * c ρ) ∂P := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hY, hint_c] with ρ hρ hY_ρ h_int
    exact (mgf_sqrt_mul_div_sub hρ hX_nn hY_ρ t h_int).2
  have hlimit_int : Integrable (fun ω ↦ Real.exp (t ^ 2 * X ω / 2)) P := by
    refine (hδ_int.mono' ((hX.mul_const (t ^ 2 / 2)).exp.aestronglyMeasurable)
      (hle_exp _ (by linarith))).congr (ae_of_all _ fun ω ↦ by ring_nf)
  have hF_tend : Tendsto (fun ρ : ℝ ↦ ∫ ω, Real.exp (X ω * c ρ) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (t ^ 2 * X ω / 2) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ Real.exp ((t ^ 2 / 2 + δ) * X ω))
      (Eventually.of_forall fun ρ ↦ (hX.mul_const (c ρ)).exp.aestronglyMeasurable)
      (hc_le.mono fun _ h ↦ hle_exp _ h) hδ_int (ae_of_all _ fun ω ↦ ?_)
    have hexp := (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hc_tend :
      Tendsto (fun ρ ↦ X ω * c ρ) atTop (𝓝 (X ω * (t ^ 2 / 2))))
    rwa [show X ω * (t ^ 2 / 2) = t ^ 2 * X ω / 2 by ring] at hexp
  rw [mgf_normalVarianceMixture_map hX hX_nn hlimit_int]
  exact ⟨hmgf_eq, hF_tend.congr' (hmgf_eq.mono fun _ h ↦ h.symm)⟩

/-- Counterexample to the Taylor-expansion sign error in `MomSeqLimit.tex:297`: the paper claims
`exp(t / √ρ) - 1 = t / √ρ - t^2 / (2 * ρ) + O(ρ^{-3/2})`, whereas for `t = 1` the quantity
`ρ * (exp(1 / √ρ) - 1 - (1 / √ρ - 1 / (2 * ρ)))` converges to `1` rather than `0` (and
`exp(1) - 1 ≠ 1 - 1 / 2`). -/
theorem errata_the1_exp_taylor_sign_ne :
    Real.exp 1 - 1 ≠ 1 - 1 ^ 2 / 2 ∧
      Tendsto (fun ρ : ℝ ↦
        ρ * (Real.exp (1 / Real.sqrt ρ) - 1 - (1 / Real.sqrt ρ - 1 / (2 * ρ)))) atTop (𝓝 1) ∧
      ¬ Tendsto (fun ρ : ℝ ↦
        ρ * (Real.exp (1 / Real.sqrt ρ) - 1 - (1 / Real.sqrt ρ - 1 / (2 * ρ)))) atTop (𝓝 0) := by
  have h1 : Real.exp 1 - 1 ≠ 1 - 1 ^ 2 / 2 := by
    have h := Real.add_one_lt_exp one_ne_zero; linarith
  have h2 : Tendsto (fun ρ : ℝ ↦
      ρ * (Real.exp (1 / Real.sqrt ρ) - 1 - (1 / Real.sqrt ρ - 1 / (2 * ρ)))) atTop (𝓝 1) := by
    have h_eq : (fun ρ : ℝ ↦
        ρ * (Real.exp (1 / Real.sqrt ρ) - 1 - (1 / Real.sqrt ρ - 1 / (2 * ρ)))) =ᶠ[atTop]
        fun ρ : ℝ ↦ (ρ * (Real.exp (1 / Real.sqrt ρ) - 1) - 1 * Real.sqrt ρ) + 1 / 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      have h1_term : ρ * (1 / Real.sqrt ρ) = 1 * Real.sqrt ρ := by
        (conv_lhs => lhs; rw [← Real.sq_sqrt hρ.le])
        field_simp [(Real.sqrt_pos.mpr hρ).ne']
      have h2_term : ρ * (1 / (2 * ρ)) = 1 / 2 := by field_simp [hρ.ne']
      calc ρ * (Real.exp (1 / Real.sqrt ρ) - 1 - (1 / Real.sqrt ρ - 1 / (2 * ρ)))
        _ = ρ * (Real.exp (1 / Real.sqrt ρ) - 1) - ρ * (1 / Real.sqrt ρ) + ρ * (1 / (2 * ρ)) := by
            ring
        _ = (ρ * (Real.exp (1 / Real.sqrt ρ) - 1) - 1 * Real.sqrt ρ) + 1 / 2 := by
            rw [h1_term, h2_term]
    have hlim :
        Tendsto (fun ρ : ℝ ↦ (ρ * (Real.exp (1 / Real.sqrt ρ) - 1) - 1 * Real.sqrt ρ) + 1 / 2)
          atTop (𝓝 1) := by
      convert (tendsto_real_exp_exponent 1).add (tendsto_const_nhds (x := (1 / 2 : ℝ))) using 2
      norm_num
    exact hlim.congr' h_eq.symm
  exact ⟨h1, h2, fun h0 ↦ one_ne_zero (tendsto_nhds_unique h2 h0)⟩

/-! ### Remark 1: Specialization to classical Poisson CLT and non-vacuity -/

/-- **Remark 1** (`MomSeqLimit.tex:191-193`): specializing `theorem1` to constant `X ≡ 1` gives
`mixedPoissonRealLaw ρ.toNNReal (P.map 1) = poissonMeasure ρ.toNNReal`,
`normalVarianceMixture (P.map 1) = gaussianReal 0 1`, `Y ρ / ρ → 1` in moments, distribution, and
probability, and the classical Poisson CLT `√ρ * (Y ρ / ρ - 1) → N(0, 1)` in distribution. -/
theorem remark1_poisson_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℕ} (hY_meas : ∀ ρ : ℝ, AEMeasurable (Y ρ) P)
    (hY : ∀ᶠ ρ in atTop, HasLaw (Y ρ) (poissonMeasure ρ.toNNReal) P) :
    (∀ ρ : ℝ, mixedPoissonRealLaw ρ.toNNReal (P.map (fun _ : Ω ↦ (1 : ℝ))) =
      poissonMeasure ρ.toNNReal) ∧
    normalVarianceMixture (P.map (fun _ : Ω ↦ (1 : ℝ))) = gaussianReal 0 1 ∧
    (∀ s : ℕ, Tendsto (fun ρ : ℝ ↦ ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂P) atTop (𝓝 1)) ∧
    TendstoInDistribution (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop (fun _ : Ω ↦ (1 : ℝ))
      (fun _ ↦ P) P ∧
    TendstoInMeasure P (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop (fun _ : Ω ↦ (1 : ℝ)) ∧
    TendstoInDistribution (fun ρ ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - 1)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let X₁ : Ω → ℝ := fun _ ↦ 1
  have hmap1 : P.map X₁ = Measure.dirac (1 : ℝ) := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hnvm : normalVarianceMixture (P.map X₁) = gaussianReal 0 1 := by
    rw [hmap1, normalVarianceMixture_dirac_of_nonneg zero_le_one]; rfl
  have hdet : IsMomentDeterminate ((P.map X₁).toProbabilityMeasure) :=
    ProbabilityTheory.isMomentDeterminate_of_isCompact_support (K := {1}) isCompact_singleton
      (by rw [show (((P.map X₁).toProbabilityMeasure : ProbabilityMeasure ℝ) : Measure ℝ) =
        Measure.dirac 1 from hmap1]; simp)
  have hthm := theorem1 measurable_const.aemeasurable (ae_of_all _ fun _ ↦ zero_le_one) hdet
    hY_meas (hY.mono fun _ h ↦ hasCondDistrib_const_one h)
  exact ⟨fun _ ↦ by rw [hmap1, mixedPoissonRealLaw_dirac_one], hnvm,
    fun s ↦ by simpa [X₁] using hthm.1 s, hthm.2.1, hthm.2.2.1,
    by simpa only [X₁, hnvm] using hthm.2.2.2⟩

/-- Non-vacuity witness for `theorem1` on a non-degenerate mixing law `(1/2) δ₁ + (1/2) δ₂`
realized via `exists_cox_hasCondDistrib_family`. -/
theorem nonvacuity_theorem1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Y : ℝ → Ω → ℕ),
      AEMeasurable X P ∧ (0 ≤ᵐ[P] X) ∧ IsMomentDeterminate ((P.map X).toProbabilityMeasure) ∧
      (∀ ρ : ℝ, AEMeasurable (Y ρ) P) ∧
      (∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P) ∧
      (P.map X ≠ Measure.dirac (∫ ω, X ω ∂P)) ∧
      ((∀ s : ℕ, Tendsto (fun ρ : ℝ ↦ ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂P) atTop
        (𝓝 (∫ ω, X ω ^ s ∂P))) ∧
      TendstoInDistribution (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop X (fun _ ↦ P) P ∧
      TendstoInMeasure P (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop X ∧
      TendstoInDistribution (fun ρ ω ↦ Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (normalVarianceMixture (P.map X))) := by
  let μX : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  have hμX_prob : IsProbabilityMeasure μX := ⟨by
    simp only [μX, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩
  have hμX_nn : 0 ≤ᵐ[μX] (id : ℝ → ℝ) := by
    rw [EventuallyLE, ae_iff,
      show {a : ℝ | ¬ (0 : ℝ → ℝ) a ≤ id a} = Set.Iio 0 from Set.ext fun _ ↦ not_le]
    simp only [μX, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iio]
    norm_num [Set.indicator_apply]
  obtain ⟨Ω, mΩ, P, hP, X, Y₀, hX_meas, hX_law, hX_nn, hcond₀⟩ :=
    exists_cox_hasCondDistrib_family μX hμX_nn
  let Y : ℝ → Ω → ℕ := fun ρ ω ↦ if 0 ≤ ρ then Y₀ ρ ω else 0
  have hY_eq : ∀ {ρ}, 0 ≤ ρ → Y ρ = Y₀ ρ := fun hρ ↦ by ext ω; simp [Y, hρ]
  have hY_meas : ∀ ρ : ℝ, AEMeasurable (Y ρ) P := fun ρ ↦ by
    by_cases hρ : 0 ≤ ρ
    · rw [hY_eq hρ]; exact (hcond₀ ρ hρ).aemeasurable_snd
    · rw [show Y ρ = fun _ ↦ 0 by ext ω; simp [Y, hρ]]; exact aemeasurable_const
  have hcond : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P :=
    (eventually_ge_atTop (0 : ℝ)).mono fun ρ hρ ↦ by rw [hY_eq hρ]; exact hcond₀ ρ hρ
  have hdet : IsMomentDeterminate ((P.map X).toProbabilityMeasure) :=
    ProbabilityTheory.isMomentDeterminate_of_isCompact_support (K := ({1, 2} : Set ℝ)) (by simp)
      (by change (P.map X) ({1, 2} : Set ℝ)ᶜ = 0; rw [hX_law.map_eq]; simp [μX])
  have hnondeg : P.map X ≠ Measure.dirac (∫ ω, X ω ∂P) := by
    intro hdir
    have hmean : ∫ ω, X ω ∂P = 3 / 2 := by
      rw [hX_law.integral_eq,
        show μX = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 from rfl,
        integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
          ((integrable_dirac (by simp)).smul_measure (by norm_num))]
      simp; norm_num
    have h1 := congrArg (fun ν : Measure ℝ ↦ ν {1}) hdir
    rw [hX_law.map_eq, hmean] at h1
    simp only [μX, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), Set.mem_singleton_iff,
      Set.indicator_apply] at h1
    norm_num at h1
  exact ⟨Ω, mΩ, P, hP, X, Y, hX_meas.aemeasurable, hX_nn, hdet, hY_meas, hcond, hnondeg,
    theorem1 hX_meas.aemeasurable hX_nn hdet hY_meas hcond⟩

end Papers.arxiv_2502_08274
