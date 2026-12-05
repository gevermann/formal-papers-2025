module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2502_04662.ConcentrationAndCoupling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Pi

/-!
# Robust Univariate Mean Estimation under Huber-Contaminated Markovian Data

Formalization of Section 4 and Appendix D (Steps 1–5) of Sreejeet Maity and Aritra Mitra,
*Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental Limits*
(`Main.tex`, `arXiv:2502.04662v1`), proving the finite-sample
high-probability error guarantee for `RUMEM` with explicit universal constant $C = 150$.

## Main declarations

- Observation laws and stationary statistics: `stationaryMean`,
  `stationaryMean_mul_coord_eq_steadyTDRewardVec`, `corruptionCoinMeasure`, `markovPrefixLaw`,
  `cleanProductKernel`, `huberContaminatedKernel`, `huberMarkovSampleLaw`,
  `stationaryCleanMeasure`.
- Appendix D concentration and radius bounds: `bernoulli_corruption_tail_le`,
  `variance_stationaryCleanMeasure_le`, `iid_bucket_mean_tail_le`,
  `iid_clean_buckets_bad_prob_le`, `rumem_deviation_le_universalConst`.
- Main `RUMEM` guarantees ($C = 150$) and witness: `rumem_error_prob_le_of_huberProcess`,
  `rumem_error_prob_le_of_isErgodicMarkovChain`, `rumem_error_prob_le_huberMarkovSampleLaw`,
  `rumem_error_bound`, `exists_rumem_error_bound`, `witness_flipChainFinTwo_rumem`.

## Source correspondence

- `\label{sec:RobustMeanEst}`,
  `\label{eqn:RUMEMbnd}` (`Main.tex:284–322`): `stationaryMean`, `huberContaminatedKernel`,
  `huberMarkovSampleLaw`, `rumem_error_prob_le_of_huberProcess`,
  `rumem_error_prob_le_of_isErgodicMarkovChain`, `rumem_error_prob_le_huberMarkovSampleLaw`,
  `rumem_error_bound`, `exists_rumem_error_bound`.
- `\label{app:proofrobustmeanest}`, `\label{eqn:finalrumem}`
  (`Main.tex:559–715`): `bernoulli_corruption_tail_le`, `variance_stationaryCleanMeasure_le`,
  `iid_bucket_mean_tail_le`, `iid_clean_buckets_bad_prob_le`,
  `rumem_deviation_le_universalConst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04662

open scoped BigOperators Matrix InnerProductSpace Topology NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Huber-Contaminated Markovian Observation Model and Stationary Statistics -/

section ObservationModel

private lemma isProbabilityMeasure_convex_add {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal ε • μ + ENNReal.ofReal (1 - ε) • ν) :=
  ⟨by simp [← ENNReal.ofReal_add hε0 (sub_nonneg.mpr hε1)]⟩

/-- Bernoulli corruption indicator measure on `Bool` returning `true` w.p. `ε` and `false`
w.p. `1 - ε`. -/
noncomputable def corruptionCoinMeasure (ε : ℝ) : Measure Bool :=
  ENNReal.ofReal ε • Measure.dirac true + ENNReal.ofReal (1 - ε) • Measure.dirac false
lemma corruptionCoinMeasure_def (ε : ℝ) : corruptionCoinMeasure ε =
    ENNReal.ofReal ε • Measure.dirac true + ENNReal.ofReal (1 - ε) • Measure.dirac false := by rfl
lemma isProbabilityMeasure_corruptionCoinMeasure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure (corruptionCoinMeasure ε) := isProbabilityMeasure_convex_add _ _ hε0 hε1

/-- Huber-contaminated state-conditional observation law
$(1 - \epsilon) \mathcal{D}(\cdot \mid s) + \epsilon \mathcal{Q}$. -/
noncomputable def huberContaminatedKernel {S : Type*} (D : S → Measure ℝ) (Q : Measure ℝ)
    (ε : ℝ) (s : S) : Measure ℝ := ENNReal.ofReal (1 - ε) • D s + ENNReal.ofReal ε • Q
lemma huberContaminatedKernel_def {S : Type*} (D : S → Measure ℝ) (Q : Measure ℝ) (ε : ℝ)
    (s : S) : huberContaminatedKernel D Q ε s =
      ENNReal.ofReal (1 - ε) • D s + ENNReal.ofReal ε • Q := by rfl
lemma isProbabilityMeasure_huberContaminatedKernel {S : Type*} {D : S → Measure ℝ}
    (hD : ∀ s, IsProbabilityMeasure (D s)) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : S) :
    IsProbabilityMeasure (huberContaminatedKernel D Q ε s) := by
  have := hD s; rw [huberContaminatedKernel_def, add_comm]
  exact isProbabilityMeasure_convex_add Q (D s) hε0 hε1

/-- Stationary mean $\bar{f} = \sum_{x \in S} \pi(x) F(x)$ of a bounded state function `F`. -/
def stationaryMean {S : Type*} [Fintype S] (π : S → ℝ) (F : S → ℝ) : ℝ := ∑ x : S, π x * F x
lemma stationaryMean_def {S : Type*} [Fintype S] (π : S → ℝ) (F : S → ℝ) :
    stationaryMean π F = ∑ x : S, π x * F x := by rfl

/-- Bound $|\bar{f}| \le \psi$ when $\pi$ is a probability distribution and $|F(x)| \le \psi$. -/
theorem abs_stationaryMean_le {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsProbDist π)
    {F : S → ℝ} {ψ : ℝ} (hF : ∀ x : S, |F x| ≤ ψ) : |stationaryMean π F| ≤ ψ := by
  rw [stationaryMean_def]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ ?_).trans_eq
    (by rw [← sum_mul, hπ.sum_eq_one, one_mul]))
  rw [abs_mul, abs_of_nonneg (hπ.nonneg x)]; exact mul_le_mul_of_nonneg_left (hF x) (hπ.nonneg x)

/-- Identification of the `i`-th coordinate of $\bar{b} = \Phi^\top D R_\mu$ with the stationary
mean of $s \mapsto [\phi(s)]_i R_\mu(s)$. -/
theorem stationaryMean_mul_coord_eq_steadyTDRewardVec {S : Type*} [Fintype S] {K : ℕ}
    (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (i : Fin K) :
    stationaryMean π (fun s ↦ ϕ s i * R s) = steadyTDRewardVec π ϕ R i := by
  rw [stationaryMean_def, steadyTDRewardVec_coord]; exact sum_congr rfl fun s _ ↦ by ring

section MarkovAndClean

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Product Markov kernel $x \mapsto \bigotimes_{k < N} \mathcal{D}(\cdot \mid x_k)$ generating
conditionally independent clean observations along a state trajectory `x : Fin N → S`. -/
noncomputable def cleanProductKernel (D : S → Measure ℝ) (N : ℕ) : Kernel (Fin N → S) (Fin N → ℝ) :=
  ⟨fun x ↦ Measure.pi (fun k : Fin N ↦ D (x k)), Measurable.of_discrete⟩
@[simp] lemma cleanProductKernel_apply (D : S → Measure ℝ) (N : ℕ) (x : Fin N → S) :
    cleanProductKernel D N x = Measure.pi (fun k : Fin N ↦ D (x k)) := by rfl
lemma isMarkovKernel_cleanProductKernel {D : S → Measure ℝ}
    (hD : ∀ x : S, IsProbabilityMeasure (D x)) (N : ℕ) : IsMarkovKernel (cleanProductKernel D N) :=
  ⟨fun x ↦ by have := fun k ↦ hD (x k); rw [cleanProductKernel_apply]; infer_instance⟩

/-- Finite-horizon marginal law of the stationary Markov chain $(X_0, \dots, X_{N-1})$ with
transition matrix `P` and initial distribution `π`. -/
noncomputable def markovPrefixLaw [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (N : ℕ) : Measure (Fin N → S) :=
  (markovChainLaw hπ_prob.toPMF.toMeasure (markovKernel hP)).map (fun traj (k : Fin N) ↦ traj k.val)
lemma markovPrefixLaw_def [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (N : ℕ) : markovPrefixLaw hP hπ_prob N =
    (markovChainLaw hπ_prob.toPMF.toMeasure (markovKernel hP)).map
      (fun traj (k : Fin N) ↦ traj k.val) := by rfl
lemma isProbabilityMeasure_markovPrefixLaw [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ_prob : IsProbDist π) (N : ℕ) :
    IsProbabilityMeasure (markovPrefixLaw hP hπ_prob N) :=
  ⟨by rw [markovPrefixLaw_def, Measure.map_apply (by fun_prop) .univ]; simp⟩

/-- Joint distribution on `Fin N → ℝ` of `N` Huber-contaminated Markovian observations
$\tilde{f}_k \sim (1 - \epsilon)\mathcal{D}(\cdot \mid X_k) + \epsilon \mathcal{Q}$. -/
noncomputable def huberMarkovSampleLaw [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ_prob : IsProbDist π) (D : S → Measure ℝ)
    (Q : Measure ℝ) (ε : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (markovPrefixLaw hP hπ_prob N ⊗ₘ
    cleanProductKernel (huberContaminatedKernel D Q ε) N).map Prod.snd
lemma huberMarkovSampleLaw_def [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ_prob : IsProbDist π) (D : S → Measure ℝ)
    (Q : Measure ℝ) (ε : ℝ) (N : ℕ) : huberMarkovSampleLaw hP hπ_prob D Q ε N =
    (markovPrefixLaw hP hπ_prob N ⊗ₘ
      cleanProductKernel (huberContaminatedKernel D Q ε) N).map Prod.snd := by rfl

/-- Stationary single-sample clean marginal distribution $\pi \otimes_m \mathcal{D}$ on `ℝ`. -/
noncomputable def stationaryCleanMeasure {π : S → ℝ} (hπ_prob : IsProbDist π) (D : S → Measure ℝ) :
    Measure ℝ := (hπ_prob.toPMF.toMeasure ⊗ₘ ⟨D, Measurable.of_discrete⟩).map Prod.snd
lemma stationaryCleanMeasure_def {π : S → ℝ} (hπ_prob : IsProbDist π) (D : S → Measure ℝ) :
    stationaryCleanMeasure hπ_prob D =
      (hπ_prob.toPMF.toMeasure ⊗ₘ ⟨D, Measurable.of_discrete⟩).map Prod.snd := by rfl
lemma isProbabilityMeasure_stationaryCleanMeasure {π : S → ℝ} (hπ_prob : IsProbDist π)
    {D : S → Measure ℝ} (hD : ∀ x, IsProbabilityMeasure (D x)) :
    IsProbabilityMeasure (stationaryCleanMeasure hπ_prob D) := by
  have : IsMarkovKernel ⟨D, Measurable.of_discrete⟩ := ⟨fun x ↦ hD x⟩
  exact ⟨by rw [stationaryCleanMeasure_def, Measure.map_apply measurable_snd .univ]; simp⟩

lemma memLp_stationaryCleanMeasure {π : S → ℝ} (hπ_prob : IsProbDist π) {D : S → Measure ℝ}
    (hD_prob : ∀ x, IsProbabilityMeasure (D x)) (hD_L2 : ∀ x, MemLp id 2 (D x)) :
    MemLp id 2 (stationaryCleanMeasure hπ_prob D) := by
  have : IsMarkovKernel ⟨D, Measurable.of_discrete⟩ := ⟨fun x ↦ hD_prob x⟩
  rw [stationaryCleanMeasure_def, memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable,
    integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      measurable_snd.aemeasurable]
  exact (Measure.integrable_compProd_iff (measurable_snd.pow_const 2).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x ↦ (memLp_two_iff_integrable_sq
      measurable_id.aestronglyMeasurable).mp (hD_L2 x), Integrable.of_finite⟩

private lemma integral_stationaryCleanMeasure_fn {π : S → ℝ} (hπ_prob : IsProbDist π)
    {D : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x)) {g : ℝ → ℝ}
    (hg : Measurable g) (hint : ∀ x, Integrable g (D x)) :
    ∫ r, g r ∂(stationaryCleanMeasure hπ_prob D) = ∑ x : S, π x * ∫ r, g r ∂(D x) := by
  have : IsMarkovKernel ⟨D, Measurable.of_discrete⟩ := ⟨fun x ↦ hD_prob x⟩
  rw [stationaryCleanMeasure_def, integral_map (f := fun r : ℝ ↦ g r)
    measurable_snd.aemeasurable hg.aestronglyMeasurable,
    Measure.integral_compProd ((Measure.integrable_compProd_iff (f := fun p : S × ℝ ↦ g p.2)
      (hg.comp measurable_snd).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hint, Integrable.of_finite⟩), integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hπ_prob.toReal_toPMF_apply]; rfl

lemma integral_stationaryCleanMeasure {π : S → ℝ} (hπ_prob : IsProbDist π) {D : S → Measure ℝ}
    (hD_prob : ∀ x, IsProbabilityMeasure (D x)) (hD_L2 : ∀ x, MemLp id 2 (D x)) {F : S → ℝ}
    (hD_mean : ∀ x, ∫ r, r ∂(D x) = F x) :
    ∫ r, r ∂(stationaryCleanMeasure hπ_prob D) = stationaryMean π F := by
  rw [integral_stationaryCleanMeasure_fn (g := fun r : ℝ ↦ r) hπ_prob hD_prob measurable_id
    fun x ↦ (hD_L2 x).integrable one_le_two, stationaryMean_def]; simp_rw [hD_mean]

private lemma variance_eq_integral_sq_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) : variance id μ = (∫ r, r ^ 2 ∂μ) - (∫ r, r ∂μ) ^ 2 := by
  have h1 : Integrable (fun r : ℝ ↦ r) μ := hμ.integrable one_le_two
  have h2 : Integrable (fun r : ℝ ↦ r ^ 2) μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp hμ
  rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]
  have hsub := integral_sub h2 (h1.const_mul (2 * ∫ y, y ∂μ))
  have hadd := integral_add (h2.sub (h1.const_mul (2 * ∫ y, y ∂μ)))
    (integrable_const ((∫ y, y ∂μ) ^ 2))
  rw [integral_const_mul] at hsub
  simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at hsub hadd
  rw [show (fun r : ℝ ↦ (r - ∫ y, y ∂μ) ^ 2) =
    fun r ↦ (r ^ 2 - (2 * ∫ y, y ∂μ) * r) + (∫ y, y ∂μ) ^ 2 from by ext r; ring, hadd, hsub]
  ring

/-- Second-moment and variance bound $\mathrm{Var}(f(X_i)) \le \psi^2 + \rho^2 \le
2\max\{\psi,\rho\}^2$ for a single clean stationary sample. -/
theorem variance_stationaryCleanMeasure_le {π : S → ℝ} (hπ_prob : IsProbDist π)
    {D : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hD_L2 : ∀ x, MemLp id 2 (D x)) {F : S → ℝ} {ψ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hD_mean : ∀ x, ∫ r, r ∂(D x) = F x) (hF : ∀ x, |F x| ≤ ψ)
    (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) :
    variance id (stationaryCleanMeasure hπ_prob D) ≤ 2 * max ψ ρ ^ 2 := by
  have := isProbabilityMeasure_stationaryCleanMeasure hπ_prob hD_prob
  rw [variance_eq_integral_sq_sub (memLp_stationaryCleanMeasure hπ_prob hD_prob hD_L2),
    integral_stationaryCleanMeasure_fn (g := fun r : ℝ ↦ r ^ 2) hπ_prob hD_prob
      (measurable_id.pow_const 2) fun x ↦
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp (hD_L2 x)]
  have hsum : ∑ x : S, π x * ∫ r, r ^ 2 ∂(D x) ≤ 2 * max ψ ρ ^ 2 := by
    refine (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ_prob.nonneg x)).trans_eq
      (by rw [← sum_mul, hπ_prob.sum_eq_one, one_mul])
    have := hD_prob x; have hvx := variance_eq_integral_sq_sub (hD_L2 x); rw [hD_mean x] at hvx
    have hFx2 : F x ^ 2 ≤ max ψ ρ ^ 2 := (sq_abs (F x)).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) ((hF x).trans (le_max_left ψ ρ)) 2)
    linarith [hD_var x, pow_le_pow_left₀ hρ (le_max_right ψ ρ) 2]
  nlinarith [sq_nonneg (∫ r, r ∂(stationaryCleanMeasure hπ_prob D))]

lemma map_compProd_cleanProductKernel_mul {N : ℕ} (μX : Measure (Fin N → S))
    {D : S → Measure ℝ} (hD : ∀ s, IsProbabilityMeasure (D s)) (a : S → ℝ) :
    (μX ⊗ₘ cleanProductKernel D N).map
        (fun p : (Fin N → S) × (Fin N → ℝ) ↦ (p.1, fun k : Fin N ↦ a (p.1 k) * p.2 k)) =
      μX ⊗ₘ cleanProductKernel (fun s ↦ (D s).map (fun r : ℝ ↦ a s * r)) N := by
  let D' : S → Measure ℝ := fun s ↦ (D s).map (fun r : ℝ ↦ a s * r)
  have hD' : ∀ s, IsProbabilityMeasure (D' s) := fun s ↦
    ⟨by rw [Measure.map_apply (measurable_const_mul (a s)) .univ]; simp⟩
  have := isMarkovKernel_cleanProductKernel hD N; have := isMarkovKernel_cleanProductKernel hD' N
  have hφ : Measurable (fun p : (Fin N → S) × (Fin N → ℝ) ↦ (p.1, fun k ↦ a (p.1 k) * p.2 k)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦
      ((Measurable.of_discrete (f := a)).comp ((measurable_pi_apply k).comp measurable_fst)).mul
        ((measurable_pi_apply k).comp measurable_snd))
  ext E hE; rw [Measure.map_apply hφ hE, Measure.compProd_apply (hφ hE), Measure.compProd_apply hE]
  refine lintegral_congr fun x ↦ ?_
  change (cleanProductKernel D N x)
    ((fun r : Fin N → ℝ ↦ fun k : Fin N ↦ a (x k) * r k) ⁻¹' (Prod.mk x ⁻¹' E)) =
    (cleanProductKernel D' N x) (Prod.mk x ⁻¹' E)
  simp only [cleanProductKernel_apply]; have := fun k ↦ hD (x k); have := fun k ↦ hD' (x k)
  have hm_mul : Measurable (fun r : Fin N → ℝ ↦ fun k : Fin N ↦ a (x k) * r k) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_const_mul (a (x k))).comp (measurable_pi_apply k)
  rw [← Measure.map_apply hm_mul (measurable_prodMk_left hE),
    Measure.pi_map_pi fun k ↦ (measurable_const_mul (a (x k))).aemeasurable]

end MarkovAndClean

/-- Scaling helpers for coordinatewise feature-reward products `a * r` with `|a| ≤ 1`. -/
lemma memLp_id_map_mul {μ : Measure ℝ} (hμ : MemLp id 2 μ) (a : ℝ) :
    MemLp id 2 (μ.map (fun r : ℝ ↦ a * r)) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable,
    integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      (measurable_const_mul a).aemeasurable]
  simpa [Function.comp_def, mul_pow] using
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp hμ).const_mul (a ^ 2)

lemma integral_id_map_mul {μ : Measure ℝ} (a : ℝ) :
    ∫ y, y ∂(μ.map (fun r : ℝ ↦ a * r)) = a * ∫ r, r ∂μ := by
  rw [integral_map (f := fun y : ℝ ↦ y) (measurable_const_mul a).aemeasurable
    measurable_id.aestronglyMeasurable, integral_const_mul]

lemma variance_id_map_mul_le {μ : Measure ℝ} {a ρ : ℝ}
    (ha : |a| ≤ 1) (hvar : variance id μ ≤ ρ ^ 2) :
    variance id (μ.map (fun r : ℝ ↦ a * r)) ≤ ρ ^ 2 := by
  rw [variance_map measurable_id.aemeasurable (measurable_const_mul a).aemeasurable]
  change variance (fun r : ℝ ↦ a * id r) μ ≤ ρ ^ 2; rw [variance_const_mul]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [abs_le.mp ha]) (variance_nonneg id μ)).trans
    ((one_mul _).trans_le hvar)

end ObservationModel

/-! ### 2. RUMEM Hyperparameter Bounds and Algebraic Simplification -/

section ParameterBounds

lemma one_le_rumemSubsampleCount (N τ : ℕ) : 1 ≤ rumemSubsampleCount N τ := by
  rw [rumemSubsampleCount_def]; exact Nat.le_add_left 1 _

lemma le_rumemGap_mul_rumemSubsampleCount {N τ : ℕ} (hN : 1 ≤ N) (hτ : 1 ≤ τ) :
    N ≤ τ * rumemSubsampleCount N τ := by
  rw [rumemSubsampleCount_def, Nat.mul_succ]; have := Nat.div_add_mod (N - 1) τ
  have := Nat.mod_lt (N - 1) (by omega : 0 < τ); omega

lemma rumemSubsampleCount_le_two_mul_div {N τ : ℕ} (hτ : 1 ≤ τ) (hτN : τ ≤ N) :
    (rumemSubsampleCount N τ : ℝ) ≤ 2 * ((N : ℝ) / (τ : ℝ)) := by
  have hn_nat : rumemSubsampleCount N τ ≤ 2 * (N / τ) := by
    rw [rumemSubsampleCount_def]; have := Nat.div_le_div_right (c := τ) (Nat.sub_le N 1)
    have := Nat.div_pos hτN (by omega : 0 < τ); omega
  have hdiv : ((N / τ : ℕ) : ℝ) ≤ (N : ℝ) / (τ : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast Nat.div_mul_le_self N τ)
  linarith [show (rumemSubsampleCount N τ : ℝ) ≤ 2 * ((N / τ : ℕ) : ℝ) by exact_mod_cast hn_nat]

lemma rumemEffectiveCorruption_gt {ε δ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ε < rumemEffectiveCorruption ε δ n := by
  rw [rumemEffectiveCorruption_def]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (24 / δ) := Real.log_pos ((lt_div_iff₀ hδ0).mpr (by linarith))
  linarith [show 0 < 32 / (3 * (n : ℝ)) * Real.log (24 / δ) by positivity]

lemma rumemBucketCount_bounds {ε δ : ℝ} {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ε' := rumemEffectiveCorruption ε δ n; let L := rumemBucketCount ε δ N n
    1 ≤ L ∧ 12 * ε' * (n : ℝ) ≤ (L : ℝ) ∧ 256 / 7 * Real.log ((N : ℝ) / δ) ≤ (L : ℝ) := by
  intro ε' L; dsimp only [ε', L]; rw [rumemBucketCount_def]
  have hN_real : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hε'_pos : 0 < rumemEffectiveCorruption ε δ n :=
    hε0.trans_lt (rumemEffectiveCorruption_gt hn hδ0 hδ1)
  have hlogN : 0 < Real.log ((N : ℝ) / δ) := Real.log_pos ((lt_div_iff₀ hδ0).mpr (by linarith))
  have hceil := Nat.le_ceil (12 * rumemEffectiveCorruption ε δ n * n + 256 / 7 * Real.log (N / δ))
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', ?_, ?_⟩ <;>
    linarith [show 0 ≤ 12 * rumemEffectiveCorruption ε δ n * n by positivity,
      show 0 < 256 / 7 * Real.log (N / δ) by positivity]

lemma rumemBucketSize_bounds {N τ L : ℕ} (hτ : 1 ≤ τ) (hL : 1 ≤ L) (hN : 4 * L * τ ≤ N) :
    let n := rumemSubsampleCount N τ; let M := n / L
    4 ≤ M ∧ N ≤ 2 * L * τ * M := by
  intro n M; have hN_le : N ≤ τ * n := le_rumemGap_mul_rumemSubsampleCount (by nlinarith) hτ
  have h4L : 4 * L ≤ n := Nat.le_of_mul_le_mul_left
    ((show τ * (4 * L) = 4 * L * τ by ring).trans_le (hN.trans hN_le)) (by omega)
  have hM4 : 4 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr h4L
  have hn_le : n ≤ 2 * L * M := (Nat.le_of_lt (Nat.lt_mul_div_succ n (by omega : 0 < L))).trans
    ((Nat.mul_le_mul_left L (by omega : M + 1 ≤ 2 * M)).trans_eq (by ring))
  exact ⟨hM4, hN_le.trans ((Nat.mul_le_mul_left τ hn_le).trans_eq (by ring))⟩

/-- Algebraic simplification of the `RUMEM` confidence radius with explicit universal constant
$C = \mathrm{rumemUniversalConst} = 150$. -/
theorem rumem_deviation_le_universalConst {N τ : ℕ} (hτ : 2 ≤ τ) {ψ ρ ε δ : ℝ}
    (hψ : 0 ≤ ψ) (hε0 : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ N)
    (hN : 4 * rumemBucketCount ε δ N (rumemSubsampleCount N τ) * τ ≤ N) :
    let n := rumemSubsampleCount N τ; let L := rumemBucketCount ε δ N n
    4 * Real.sqrt (L : ℝ) * (Real.sqrt 2 * max ψ ρ) * Real.sqrt ((τ : ℝ) / (N : ℝ)) ≤
      rumemUniversalConst * max ψ ρ *
        (Real.sqrt ε + Real.sqrt (((τ : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / δ))) := by
  intro n L
  obtain ⟨hL1, _, _⟩ := rumemBucketCount_bounds hN2 (one_le_rumemSubsampleCount N τ) hε0 hδ0 hδ1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (one_le_rumemSubsampleCount N τ)
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (by omega)
  have hN8_real : (8 : ℝ) ≤ N := by exact_mod_cast (show 8 ≤ N by nlinarith)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 4 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  let q : ℝ := (τ : ℝ) / (N : ℝ); have hq_pos : 0 < q := div_pos hτ_pos hN_pos
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log ((N : ℝ) / δ) :=
    ((Real.lt_log_iff_exp_lt zero_lt_two).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])).le.trans
      (Real.log_le_log zero_lt_two ((lt_div_iff₀ hδ0).mpr (by linarith)).le)
  have h24 : 24 / δ ≤ ((N : ℝ) / δ) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : 24 * δ ≤ (N : ℝ) ^ 2) hδ0.le).trans_eq'
      (by ring)
  have hlog24 : Real.log (24 / δ) ≤ 2 * Real.log ((N : ℝ) / δ) :=
    (Real.log_le_log (by positivity) h24).trans_eq (by rw [Real.log_pow]; norm_num)
  have hxe : 12 * rumemEffectiveCorruption ε δ n * (n : ℝ) =
      12 * ε * (n : ℝ) + 128 * Real.log (24 / δ) := by
    rw [rumemEffectiveCorruption_def]; field_simp [hn_pos.ne']; ring
  have hlog24_nn : 0 ≤ Real.log (24 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hceil : (L : ℝ) < 12 * ε * (n : ℝ) + 128 * Real.log (24 / δ) +
      256 / 7 * Real.log ((N : ℝ) / δ) + 1 := by
    dsimp only [L]; rw [rumemBucketCount_def, hxe]; exact Nat.ceil_lt_add_one (by positivity)
  have hn_le := rumemSubsampleCount_le_two_mul_div (by omega) (by nlinarith : τ ≤ N)
  have hεN_nn : 0 ≤ ε * ((N : ℝ) / (τ : ℝ)) := by positivity
  have hL_bd :
      (L : ℝ) ≤ 27 * ε * ((N : ℝ) / (τ : ℝ)) + (2304 / 7) * Real.log ((N : ℝ) / δ) := by
    have : 12 * ε * (n : ℝ) ≤ 24 * ε * ((N : ℝ) / (τ : ℝ)) := by nlinarith
    linarith
  have hprod_le : 32 * (L : ℝ) * q ≤ 864 * ε + (73728 / 7) * (q * Real.log ((N : ℝ) / δ)) := by
    have h1 : 32 * (27 * ε * ((N : ℝ) / (τ : ℝ))) * q = 864 * ε := by
      dsimp only [q]; field_simp [hN_pos.ne', hτ_pos.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_right hL_bd (by positivity : 0 ≤ 32 * q)]
  have hsqrt_le : 4 * Real.sqrt (L : ℝ) * Real.sqrt 2 * Real.sqrt q ≤
      150 * (Real.sqrt ε + Real.sqrt (q * Real.log ((N : ℝ) / δ))) := by
    rw [show 4 * Real.sqrt (L : ℝ) * Real.sqrt 2 * Real.sqrt q = Real.sqrt (32 * (L : ℝ) * q) by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
        ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]; congr 1; ring]
    refine (Real.sqrt_le_sqrt hprod_le).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hsq1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
    have hsq2 : Real.sqrt (q * Real.log ((N : ℝ) / δ)) ^ 2 = q * Real.log ((N : ℝ) / δ) :=
      Real.sq_sqrt (mul_nonneg hq_pos.le (by linarith))
    nlinarith [Real.sqrt_nonneg ε, Real.sqrt_nonneg (q * Real.log ((N : ℝ) / δ))]
  rw [rumemUniversalConst_def]
  exact (by ring : 4 * Real.sqrt (L : ℝ) * (Real.sqrt 2 * max ψ ρ) * Real.sqrt q =
      max ψ ρ * (4 * Real.sqrt (L : ℝ) * Real.sqrt 2 * Real.sqrt q)).trans_le
    ((mul_le_mul_of_nonneg_left hsqrt_le (le_max_of_le_left hψ)).trans_eq (by ring))

end ParameterBounds

/-! ### 3. Corruption Tail, Bucket Chebyshev, and Conditional Hoeffding Bounds -/

section AppendixDSteps

/-- Subsample index `ℓ * (n / L) + m` inside `Fin n` for bucket `ℓ : Fin L` and entry
`m : Fin (n / L)`. -/
def bucketSubIdx {n L : ℕ} (ℓ : Fin L) (m : Fin (n / L)) : Fin n :=
  ⟨ℓ.val * (n / L) + m.val, lt_of_lt_of_le
    ((Nat.add_lt_add_left m.isLt _).trans_le ((Nat.succ_mul ℓ.val _).symm.trans_le
      (Nat.mul_le_mul_right _ ℓ.isLt))) (Nat.mul_div_le n L)⟩

private noncomputable def bucketMean {n L : ℕ} (f : Fin n → ℝ) (ℓ : Fin L) : ℝ :=
  sampleMean (fun m : Fin (n / L) ↦ f (bucketSubIdx ℓ m))

private lemma measurableSet_gt_abs_sub (c Δ : ℝ) : MeasurableSet {y : ℝ | Δ < |y - c|} :=
  ((continuous_abs.comp (continuous_id.sub continuous_const)).isOpen_preimage _ isOpen_Ioi
    ).measurableSet

private lemma measurable_bucketMean {n L : ℕ} (ℓ : Fin L) :
    Measurable (fun f : Fin n → ℝ ↦ bucketMean f ℓ) :=
  measurable_sampleMean_fin.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

private lemma bucketSubIdx_injective {n L : ℕ} {ℓ₁ ℓ₂ : Fin L} {m₁ m₂ : Fin (n / L)}
    (h : bucketSubIdx ℓ₁ m₁ = bucketSubIdx ℓ₂ m₂) : ℓ₁ = ℓ₂ ∧ m₁ = m₂ := by
  have hv : ℓ₁.val * (n / L) + m₁.val = ℓ₂.val * (n / L) + m₂.val := congrArg Fin.val h
  have hℓ : ℓ₁.val = ℓ₂.val := by
    rcases lt_trichotomy ℓ₁.val ℓ₂.val with h | h | h
    · have := Nat.mul_le_mul_right (n / L) h; rw [Nat.succ_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right (n / L) h; rw [Nat.succ_mul] at this; omega
  exact ⟨Fin.ext hℓ, Fin.ext (Nat.add_left_cancel (by rwa [hℓ] at hv))⟩

private lemma measure_pi_map_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : κ → ι} (hf : Function.Injective f) :
    (Measure.pi μ).map (fun x (k : κ) ↦ x (f k)) = Measure.pi (fun k ↦ μ (f k)) := by
  classical
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (f k)) (.univ_pi hs)]
  let t : ι → Set α := fun i ↦ if hi : ∃ k : κ, f k = i then s (Classical.choose hi) else Set.univ
  have ht_f : ∀ k : κ, t (f k) = s k := fun k ↦ by
    have hex : ∃ k' : κ, f k' = f k := ⟨k, rfl⟩
    simp only [t, dite_eq_left hex]; rw [hf (Classical.choose_spec hex)]
  have hpre : (fun x (k : κ) ↦ x (f k)) ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun hx i ↦ ?_, fun hx k ↦ by rw [← ht_f k]; exact hx (f k)⟩
    dsimp only [t]; split_ifs with hi
    · have hx' := hx (Classical.choose hi); rwa [Classical.choose_spec hi] at hx'
    · exact Set.mem_univ _
  rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))
    (fun i _ hi ↦ by simp [t, show ¬ ∃ k, f k = i by simpa using hi]),
    Finset.prod_image fun _ _ _ _ hab ↦ hf hab]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [ht_f k]

private lemma iIndepFun_pi_disjoint_blocks {ι κ : Type*} [Fintype ι]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (S : κ → Finset ι)
    (hS : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂))
    (g : (k : κ) → (S k → α) → β) (hg : ∀ k, Measurable (g k)) :
    iIndepFun (fun k (x : ι → α) ↦ g k (fun i : S k ↦ x i.val)) (Measure.pi μ) := by
  classical
  have hcoord : iIndepFun (fun i (x : ι → α) ↦ x i) (Measure.pi μ) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T A hA
  induction T using Finset.induction_on with
  | empty => simp
  | @insert r U hr ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hr]; let T_set : Finset ι := U.biUnion S
    have hdisj : Disjoint (S r) T_set := by
      rw [Finset.disjoint_biUnion_right]; exact fun k hk ↦ hS r k fun hEq ↦ hr (hEq ▸ hk)
    let incl : ∀ k ∈ U, (T_set → α) → (S k → α) :=
      fun k hk y i ↦ y ⟨i.val, Finset.subset_biUnion_of_mem S hk i.2⟩
    let B_U : Set (T_set → α) := ⋂ k : U, (g k.1 ∘ incl k.1 k.2) ⁻¹' A k.1
    have hBU : MeasurableSet B_U := MeasurableSet.iInter fun k ↦
      ((hg k.1).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
        (hA k.1 (Finset.mem_insert_of_mem k.2))
    have hpre_U : (⋂ k ∈ U, (fun x : ι → α ↦ g k fun i : S k ↦ x i.val) ⁻¹' A k) =
        (fun x (i : T_set) ↦ x i.val) ⁻¹' B_U := by ext x; simp [B_U, incl]
    rw [hpre_U]
    exact ((hcoord.indepFun_finset (S r) T_set hdisj fun i ↦ measurable_pi_apply i
      ).measure_inter_preimage_eq_mul _ _ ((hg r) (hA r (Finset.mem_insert_self r U))) hBU
      ).trans (by rw [← hpre_U, ih fun k hk ↦ hA k (Finset.mem_insert_of_mem hk)]; rfl)

private lemma iIndepFun_cleanBucket_ind {n L : ℕ} (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (μ₀_det Δ : ℝ) (J : Finset (Fin L)) :
    iIndepFun (fun (r : Fin J.card) (f : Fin n → ℝ) ↦
      if Δ < |bucketMean f (J.equivFin.symm r).val - μ₀_det| then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin n ↦ μ₀) := by
  let e : Fin J.card ≃ J := J.equivFin.symm
  exact iIndepFun_pi_disjoint_blocks _
    (fun r ↦ Finset.univ.image fun m : Fin (n / L) ↦ bucketSubIdx (e r).val m)
    (fun r₁ r₂ hr ↦ Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦ by
      rcases Finset.mem_image.mp hi₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hi₂ with ⟨_, _, heq⟩
      exact hr (e.injective (Subtype.ext (bucketSubIdx_injective heq).1.symm)))
    (fun r u ↦ if Δ < |sampleMean (fun m : Fin (n / L) ↦
        u ⟨bucketSubIdx (e r).val m, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩) - μ₀_det|
      then 1 else 0)
    fun _ ↦
      (Measurable.ite (measurableSet_gt_abs_sub μ₀_det Δ) measurable_const measurable_const).comp
        (measurable_sampleMean_fin.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))

/-- Bernstein tail bound on the number of corrupted samples among `n` i.i.d. `Bernoulli(ε)`
corruption indicators. -/
theorem bernoulli_corruption_tail_le {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μW : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ corruptionCoinMeasure ε)
    let ε' := rumemEffectiveCorruption ε δ n
    μW.real {w : Fin n → Bool | 3 * ε' * (n : ℝ) / 2 ≤ ∑ j : Fin n, if w j then (1 : ℝ) else 0} ≤
      Real.exp (-3 * ε' * (n : ℝ) / 32) ∧ Real.exp (-3 * ε' * (n : ℝ) / 32) ≤ δ / 24 := by
  intro μW ε'; have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hε'_gt : ε < ε' := rumemEffectiveCorruption_gt hn hδ0 hδ1
  have hε'_pos : 0 < ε' := hε0.trans_lt hε'_gt
  let coinVal : Bool → ℝ := fun b ↦ if b then 1 else 0
  let sqErr : Bool → ℝ := fun b ↦ (coinVal b - ε) ^ 2
  let W : Fin n → (Fin n → Bool) → ℝ := fun j w ↦ coinVal (w j)
  have hW_meas : ∀ j : Fin n, Measurable (W j) := fun j ↦
    (Measurable.of_discrete (f := coinVal)).comp (measurable_pi_apply j)
  have hcoin_real : ∀ b : Bool, (corruptionCoinMeasure ε).real {b} = if b then ε else 1 - ε :=
    fun b ↦ by rw [Measure.real_def, corruptionCoinMeasure_def]; cases b <;>
      simp [ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)]
  have hexp_bool : ∀ (j : Fin n) (g : Bool → ℝ),
      ∫ w, g (w j) ∂μW = ε * g true + (1 - ε) * g false := fun j g ↦ by
    change ∫ w, g (Function.eval j w) ∂μW = _
    rw [← integral_map (measurable_pi_apply j).aemeasurable
      (Measurable.of_discrete (f := g)).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ corruptionCoinMeasure ε) j).map_eq,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [hcoin_real]
  have hW_mean : ∀ j : Fin n, ∫ w, W j w ∂μW = ε := fun j ↦ by
    change ∫ w, coinVal (w j) ∂μW = ε; rw [hexp_bool j coinVal]; simp [coinVal]
  have hW_var : ∀ j : Fin n, variance (W j) μW ≤ ε := fun j ↦ by
    rw [variance_eq_integral (hW_meas j).aemeasurable, hW_mean j]
    change ∫ w, sqErr (w j) ∂μW ≤ ε; rw [hexp_bool j sqErr]
    simp only [sqErr, coinVal, ↓reduceIte, Bool.false_eq_true]; nlinarith [sq_nonneg ε]
  have hsub : {w : Fin n → Bool | 3 * ε' * (n : ℝ) / 2 ≤ ∑ j : Fin n, W j w} ⊆
      {w : Fin n → Bool | ε' / 2 ≤ (1 / (n : ℝ)) * (∑ j : Fin n, W j w) - ε} := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    have : 3 * ε' / 2 ≤ (1 / (n : ℝ)) * (∑ j : Fin n, W j w) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]; linarith
    linarith
  have hbern := measureReal_sampleMean_sub_ge_le_bernstein_centered hn
    (iIndepFun_pi fun _ ↦ (Measurable.of_discrete (f := coinVal)).aemeasurable)
    (fun j ↦ (hW_meas j).aemeasurable) zero_lt_one hW_mean
    (fun j ↦ Eventually.of_forall fun w ↦ by
      dsimp only [W, coinVal]; cases w j <;> simp [abs_of_nonneg, hε0, sub_nonneg.mpr hε1]
      linarith) (half_pos hε'_pos)
  let vAvg : ℝ := (1 / (n : ℝ)) * ∑ j : Fin n, variance (W j) μW
  have hvar_avg : vAvg ≤ ε := by
    dsimp only [vAvg]; rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]
    exact (sum_le_sum fun j _ ↦ hW_var j).trans_eq (by simp [mul_comm])
  have hvar_nn : 0 ≤ vAvg := mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ variance_nonneg _ _)
  have hden_pos : 0 < 2 * vAvg + 2 * 1 * (ε' / 2) / 3 := by linarith
  have hden_le : 2 * vAvg + 2 * 1 * (ε' / 2) / 3 ≤ (8 / 3) * ε' := by linarith
  have hexp_le : -(n : ℝ) * (ε' / 2) ^ 2 / (2 * vAvg + 2 * 1 * (ε' / 2) / 3) ≤
      -3 * ε' * (n : ℝ) / 32 := by
    have hfrac := div_le_div_of_nonneg_left (a := (n : ℝ) * (ε' / 2) ^ 2)
      (by positivity) hden_pos hden_le
    have hid : ((n : ℝ) * (ε' / 2) ^ 2) / ((8 / 3) * ε') = 3 * ε' * (n : ℝ) / 32 := by
      field_simp [hε'_pos.ne']; ring
    rw [show -(n : ℝ) * (ε' / 2) ^ 2 / (2 * vAvg + 2 * 1 * (ε' / 2) / 3) =
      -(((n : ℝ) * (ε' / 2) ^ 2) / (2 * vAvg + 2 * 1 * (ε' / 2) / 3)) by ring]
    exact (neg_le_neg (hid.symm.trans_le hfrac)).trans_eq (by ring)
  refine ⟨(measureReal_mono hsub).trans (hbern.trans (Real.exp_le_exp.mpr hexp_le)), ?_⟩
  have harg : -3 * ε' * (n : ℝ) / 32 ≤ -Real.log (24 / δ) := by
    dsimp only [ε']; rw [rumemEffectiveCorruption_def]
    have hcancel : -3 * (ε + 32 / (3 * (n : ℝ)) * Real.log (24 / δ)) * (n : ℝ) / 32 =
        -3 * ε * (n : ℝ) / 32 - Real.log (24 / δ) := by field_simp [hn_pos.ne']; ring
    rw [hcancel]; nlinarith
  exact (Real.exp_le_exp.mpr harg).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div])

/-- Chebyshev tail bound for a single uncorrupted bucket mean of `M` i.i.d. stationary clean
observations. -/
theorem iid_bucket_mean_tail_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π : S → ℝ} (hπ_prob : IsProbDist π) {D : S → Measure ℝ}
    (hD_prob : ∀ x, IsProbabilityMeasure (D x)) (hD_L2 : ∀ x, MemLp id 2 (D x))
    {F : S → ℝ} {ψ ρ : ℝ} (hρ : 0 ≤ ρ) (hD_mean : ∀ x, ∫ r, r ∂(D x) = F x)
    (hF : ∀ x, |F x| ≤ ψ) (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) {N τ L M : ℕ}
    (hN : 2 ≤ N) (hτ : 1 ≤ τ) (hL : 1 ≤ L) (hM : 1 ≤ M) (hN_le : N ≤ 2 * L * τ * M) :
    let μClean := stationaryCleanMeasure hπ_prob D; let barσ := Real.sqrt 2 * max ψ ρ
    let Δ := 4 * Real.sqrt (L : ℝ) * barσ * Real.sqrt ((τ : ℝ) / (N : ℝ))
    (Measure.pi (fun _ : Fin M ↦ μClean)).real
      {b : Fin M → ℝ | Δ < |sampleMean b - stationaryMean π F|} ≤ 1 / 4 := by
  intro μClean barσ Δ; have := isProbabilityMeasure_stationaryCleanMeasure hπ_prob hD_prob
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hL2 := memLp_stationaryCleanMeasure hπ_prob hD_prob hD_L2
  have hmean := integral_stationaryCleanMeasure hπ_prob hD_prob hD_L2 hD_mean
  have hvar := variance_stationaryCleanMeasure_le hπ_prob hD_prob hD_L2 hρ hD_mean hF hD_var
  obtain ⟨x₀⟩ : Nonempty S := by by_contra! h; simpa using hπ_prob.sum_eq_one
  let μPi := Measure.pi (fun _ : Fin M ↦ μClean)
  rcases (le_max_of_le_left ((abs_nonneg (F x₀)).trans (hF x₀)) : 0 ≤ max ψ ρ).eq_or_lt with
    hmax0 | hmax_pos
  · have hvar0 : variance id μClean = 0 :=
      le_antisymm (by simpa [← hmax0] using hvar) (variance_nonneg id μClean)
    have h0 : μPi {b : Fin M → ℝ | 0 < |sampleMean b - stationaryMean π F|} = 0 := by
      rw [show {b : Fin M → ℝ | 0 < |sampleMean b - stationaryMean π F|} =
          ⋃ k : ℕ, {b : Fin M → ℝ | 1 / ((k : ℝ) + 1) ≤
            |(∑ j : Fin M, b j) / (Fintype.card (Fin M) : ℝ) - ∫ a, a ∂μClean|} by
        ext b; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, sampleMean_apply, Fintype.card_fin]
        rw [hmean]; exact ⟨fun hb ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt hb; ⟨k, hk.le⟩,
          fun ⟨_, hk⟩ ↦ lt_of_lt_of_le (by positivity) hk⟩]
      exact measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp
        ((TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin M) hL2
          (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).trans_eq (by
          change ENNReal.ofReal (variance id μClean / _) = 0; simp [hvar0]))
    rw [show Δ = 0 by simp [Δ, barσ, ← hmax0], Measure.real_def, h0]; norm_num
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hΔ_pos : 0 < Δ := by dsimp only [Δ, barσ]; positivity
    have hsub : {b : Fin M → ℝ | Δ < |sampleMean b - stationaryMean π F|} ⊆
        {b : Fin M → ℝ | Δ ≤
          |(∑ j : Fin M, b j) / (Fintype.card (Fin M) : ℝ) - ∫ a, a ∂μClean|} := fun b hb ↦ by
      simp only [Set.mem_ofPred_eq, sampleMean_apply, Fintype.card_fin] at hb ⊢
      rw [hmean]; exact hb.le
    have hfrac_le : variance id μClean / (Fintype.card (Fin M) * Δ ^ 2) ≤ 1 / 4 := by
      have hΔ_sq : Δ ^ 2 = 16 * (L : ℝ) * (2 * max ψ ρ ^ 2) * ((τ : ℝ) / (N : ℝ)) := by
        dsimp only [Δ, barσ]; rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL_pos.le,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt (div_nonneg hτ_pos.le hN_pos.le)]; ring
      rw [Fintype.card_fin, hΔ_sq]
      calc variance id μClean /
            ((M : ℝ) * (16 * (L : ℝ) * (2 * max ψ ρ ^ 2) * ((τ : ℝ) / (N : ℝ))))
          ≤ (2 * max ψ ρ ^ 2) /
              ((M : ℝ) * (16 * (L : ℝ) * (2 * max ψ ρ ^ 2) * ((τ : ℝ) / (N : ℝ)))) :=
            div_le_div_of_nonneg_right hvar (by positivity)
        _ = (N : ℝ) / (16 * (L : ℝ) * (τ : ℝ) * (M : ℝ)) := by
            field_simp [hmax_pos.ne', hN_pos.ne', hτ_pos.ne', hL_pos.ne', hM_pos.ne']
        _ ≤ (2 * (L : ℝ) * (τ : ℝ) * (M : ℝ)) / (16 * (L : ℝ) * (τ : ℝ) * (M : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hN_le) (by positivity)
        _ ≤ 1 / 4 := by field_simp [hL_pos.ne', hτ_pos.ne', hM_pos.ne']; norm_num
    refine (measureReal_mono hsub).trans ?_; rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin M) hL2 hΔ_pos).trans
        (ENNReal.ofReal_le_ofReal hfrac_le))

/-- Set of uncorrupted bucket indices $\mathcal{J}(w) \subseteq \mathrm{Fin}\,L$ under corruption
pattern `w : Fin n → Bool`. -/
def cleanBucketSet (n L : ℕ) (w : Fin n → Bool) : Finset (Fin L) :=
  Finset.univ.filter (fun ℓ : Fin L ↦ ∀ m : Fin (n / L), w (bucketSubIdx ℓ m) = false)

private lemma card_sdiff_cleanBucketSet_le (n L : ℕ) (w : Fin n → Bool) :
    ((Finset.univ \ cleanBucketSet n L w).card : ℝ) ≤ ∑ j : Fin n, if w j then (1 : ℝ) else 0 := by
  let C : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ w j = true)
  have hC_real : (C.card : ℝ) = ∑ j : Fin n, if w j then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]; exact sum_congr rfl fun j _ ↦ by cases w j <;> simp
  refine (Nat.cast_le.mpr ?_).trans_eq hC_real
  by_cases hM : 0 < n / L
  · have hex : ∀ ℓ ∈ Finset.univ \ cleanBucketSet n L w,
        ∃ m : Fin (n / L), w (bucketSubIdx ℓ m) = true := fun ℓ hℓ ↦ by
      have hnot : ¬ ∀ m : Fin (n / L), w (bucketSubIdx ℓ m) = false := by
        simpa [cleanBucketSet] using (Finset.mem_sdiff.mp hℓ).2
      push Not at hnot; obtain ⟨m, hm⟩ := hnot; exact ⟨m, Bool.eq_true_of_not_eq_false hm⟩
    let f : Fin L → Fin n := fun ℓ ↦ if h : ∃ m : Fin (n / L), w (bucketSubIdx ℓ m) = true then
        bucketSubIdx ℓ (Classical.choose h) else bucketSubIdx ℓ ⟨0, hM⟩
    refine Finset.card_le_card_of_injOn f (fun ℓ hℓ ↦ ?_) (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hfeq ↦ ?_)
    · have h := hex ℓ hℓ; simp only [f, dite_eq_left h, C, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]; exact Classical.choose_spec h
    · have h1 := hex ℓ₁ hℓ₁; have h2 := hex ℓ₂ hℓ₂
      simp only [f, dite_eq_left h1, dite_eq_left h2] at hfeq; exact (bucketSubIdx_injective hfeq).1
  · have huniv : Finset.univ \ cleanBucketSet n L w = ∅ := by
      ext ℓ; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, cleanBucketSet,
        Finset.mem_filter, Finset.notMem_empty, iff_false, not_not]
      exact fun m ↦ False.elim (hM (Nat.zero_lt_of_lt m.isLt))
    simp [huniv]

private lemma det_bad_medianOfMeans_imp {n L : ℕ} [NeZero L]
    (y fClean fAdv : Fin n → ℝ) (w : Fin n → Bool) (μ₀ Δ ε' : ℝ)
    (hy : ∀ j : Fin n, y j = if w j then fAdv j else fClean j)
    (hbad : Δ < |medianOfMeans (fun (ℓ : Fin L) (m : Fin (n / L)) ↦ y (bucketSubIdx ℓ m)) - μ₀|) :
    (3 * ε' * (n : ℝ) / 2 ≤ ∑ j : Fin n, if w j then (1 : ℝ) else 0) ∨
      ((L : ℝ) / 2 - 3 * ε' * (n : ℝ) / 2 ≤ (((cleanBucketSet n L w).filter
        (fun ℓ : Fin L ↦ Δ < |bucketMean fClean ℓ - μ₀|)).card : ℝ)) := by
  by_cases hcorr : 3 * ε' * (n : ℝ) / 2 ≤ ∑ j : Fin n, if w j then (1 : ℝ) else 0
  · exact Or.inl hcorr
  · right; push Not at hcorr
    let J := cleanBucketSet n L w
    let S_all := Finset.univ.filter (fun ℓ : Fin L ↦ Δ < |bucketMean y ℓ - μ₀|)
    have hmaj : (L : ℝ) / 2 ≤ (S_all.card : ℝ) := lt_abs_medianOfMeans_sub_imp_card_le
      (fun (ℓ : Fin L) (m : Fin (n / L)) ↦ y (bucketSubIdx ℓ m)) μ₀ Δ hbad
    have hcl : ∀ ℓ ∈ J, bucketMean y ℓ = bucketMean fClean ℓ := fun ℓ hℓ ↦
      congrArg sampleMean (funext fun m ↦ by simp [hy, (Finset.mem_filter.mp hℓ).2 m])
    have hinter_eq : S_all ∩ J = J.filter (fun ℓ : Fin L ↦ Δ < |bucketMean fClean ℓ - μ₀|) := by
      ext ℓ; dsimp only [S_all]
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by rwa [← hcl ℓ h2]⟩, fun ⟨h2, h1⟩ ↦ ⟨by rwa [hcl ℓ h2], h2⟩⟩
    have hsdiff_le : ((S_all \ J).card : ℝ) ≤ ∑ j : Fin n, if w j then (1 : ℝ) else 0 :=
      (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl))).trans
        (card_sdiff_cleanBucketSet_le n L w)
    have hadd : (S_all.card : ℝ) = ((S_all ∩ J).card : ℝ) + ((S_all \ J).card : ℝ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff S_all J).symm
    rw [hinter_eq] at hadd; linarith

private noncomputable def cleanBadCount (n L : ℕ) (μ₀ Δ : ℝ) (f : Fin n → ℝ)
    (w : Fin n → Bool) : ℝ :=
  ∑ ℓ : Fin L, (if ℓ ∈ cleanBucketSet n L w then (1 : ℝ) else 0) *
    (if Δ < |bucketMean f ℓ - μ₀| then (1 : ℝ) else 0)

private lemma cleanBadCount_eq_card (n L : ℕ) (μ₀ Δ : ℝ) (f : Fin n → ℝ) (w : Fin n → Bool) :
    cleanBadCount n L μ₀ Δ f w =
      (((cleanBucketSet n L w).filter (fun ℓ : Fin L ↦ Δ < |bucketMean f ℓ - μ₀|)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact ((Finset.sum_subset (Finset.subset_univ (cleanBucketSet n L w))
    (f := fun ℓ : Fin L ↦ (if ℓ ∈ cleanBucketSet n L w then (1 : ℝ) else 0) *
      (if Δ < |bucketMean f ℓ - μ₀| then (1 : ℝ) else 0))
    (fun ℓ _ hℓ ↦ by simp [hℓ])).symm).trans (Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [hℓ])

private lemma measurable_cleanBadCount (n L : ℕ) (μ₀ Δ : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → Bool) ↦ cleanBadCount n L μ₀ Δ p.1 p.2) :=
  Finset.measurable_sum Finset.univ fun ℓ _ ↦ Measurable.mul
    ((Measurable.of_discrete (f := fun w : Fin n → Bool ↦
      if ℓ ∈ cleanBucketSet n L w then (1 : ℝ) else 0)).comp measurable_snd)
    ((Measurable.ite (measurableSet_gt_abs_sub μ₀ Δ) measurable_const measurable_const).comp
      ((measurable_bucketMean ℓ).comp measurable_fst))

private def badSubsampleSet (n L : ℕ) (μ₀ Δ ε' : ℝ) : Set ((Fin n → ℝ) × (Fin n → Bool)) :=
  {p | (3 * ε' * (n : ℝ) / 2 ≤ ∑ j : Fin n, if p.2 j then (1 : ℝ) else 0) ∨
    ((L : ℝ) / 2 - 3 * ε' * (n : ℝ) / 2 ≤
      (((cleanBucketSet n L p.2).filter (fun ℓ : Fin L ↦ Δ < |bucketMean p.1 ℓ - μ₀|)).card : ℝ))}

private lemma measurableSet_badSubsample (n L : ℕ) (μ₀ Δ ε' : ℝ) :
    MeasurableSet (badSubsampleSet n L μ₀ Δ ε') := by
  unfold badSubsampleSet; simp_rw [← cleanBadCount_eq_card]; rw [Set.ofPred_or]
  exact ((MeasurableSet.of_discrete (s := {w : Fin n → Bool |
      3 * ε' * (n : ℝ) / 2 ≤ ∑ j : Fin n, if w j then (1 : ℝ) else 0})).preimage
    measurable_snd).union (measurableSet_le measurable_const (measurable_cleanBadCount n L μ₀ Δ))

/-- Conditional Hoeffding and Fubini bound on the probability that either the corruption count
exceeds $3\epsilon' n / 2$ or at least $L/2 - 3\epsilon' n / 2$ uncorrupted buckets deviate from
$\bar{f}$ by more than $\Delta$ under i.i.d. sampling. -/
theorem iid_clean_buckets_bad_prob_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π : S → ℝ} (hπ_prob : IsProbDist π) {D : S → Measure ℝ}
    (hD_prob : ∀ x, IsProbabilityMeasure (D x)) (hD_L2 : ∀ x, MemLp id 2 (D x))
    {F : S → ℝ} {ψ ρ ε δ : ℝ} (hρ : 0 ≤ ρ) (hD_mean : ∀ x, ∫ r, r ∂(D x) = F x)
    (hF : ∀ x, |F x| ≤ ψ) (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {N τ : ℕ} (hN2 : 2 ≤ N) (hτ : 1 ≤ τ)
    (hN : 4 * rumemBucketCount ε δ N (rumemSubsampleCount N τ) * τ ≤ N) :
    let n := rumemSubsampleCount N τ; let L := rumemBucketCount ε δ N n
    let ε' := rumemEffectiveCorruption ε δ n; let barσ := Real.sqrt 2 * max ψ ρ
    let Δ := 4 * Real.sqrt (L : ℝ) * barσ * Real.sqrt ((τ : ℝ) / (N : ℝ))
    let μIID : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ stationaryCleanMeasure hπ_prob D)
    let μW : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ corruptionCoinMeasure ε)
    (μIID.prod μW).real
      {p : (Fin n → ℝ) × (Fin n → Bool) |
        (3 * ε' * (n : ℝ) / 2 ≤ ∑ j : Fin n, if p.2 j then (1 : ℝ) else 0) ∨
        ((L : ℝ) / 2 - 3 * ε' * (n : ℝ) / 2 ≤ (((cleanBucketSet n L p.2).filter (fun ℓ : Fin L ↦
            Δ < |sampleMean (fun m : Fin (n / L) ↦ p.1 (bucketSubIdx ℓ m)) -
              stationaryMean π F|)).card : ℝ))} ≤
      δ / 24 + Real.exp (-7 * (L : ℝ) / 256) := by
  intro n L ε' barσ Δ μIID μW; have := isProbabilityMeasure_stationaryCleanMeasure hπ_prob hD_prob
  have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
  have hn1 : 1 ≤ n := one_le_rumemSubsampleCount N τ
  obtain ⟨hL1, h12εn, _⟩ := rumemBucketCount_bounds hN2 hn1 hε0 hδ0 hδ1
  obtain ⟨hM4, hN_le⟩ := rumemBucketSize_bounds hτ hL1 hN
  let μ₀ := stationaryMean π F; let thr := (L : ℝ) / 2 - 3 * ε' * (n : ℝ) / 2
  let tailBd := Real.exp (-7 * (L : ℝ) / 256)
  let E2 : Set (Fin n → Bool) :=
    {w | ∑ j : Fin n, (if w j then (1 : ℝ) else 0) < 3 * ε' * (n : ℝ) / 2}
  let A : Set ((Fin n → ℝ) × (Fin n → Bool)) :=
    {p | p.2 ∈ E2 ∧ thr ≤ cleanBadCount n L μ₀ Δ p.1 p.2}
  have hA_meas : MeasurableSet A := (measurable_snd (MeasurableSet.of_discrete (s := E2))).inter
    (measurableSet_le measurable_const (measurable_cleanBadCount n L μ₀ Δ))
  change (μIID.prod μW).real (badSubsampleSet n L μ₀ Δ ε') ≤ _
  have hsub_union : badSubsampleSet n L μ₀ Δ ε' ⊆ (Set.univ ×ˢ E2ᶜ) ∪ A := by
    rintro ⟨f, w⟩ hfw
    simp only [badSubsampleSet, Set.mem_ofPred_eq, ← cleanBadCount_eq_card] at hfw
    by_cases hw : w ∈ E2
    · exact Or.inr ⟨hw, hfw.resolve_left (not_le.mpr hw)⟩
    · exact Or.inl ⟨Set.mem_univ f, hw⟩
  have hE2c_real : (μIID.prod μW).real (Set.univ ×ˢ E2ᶜ) ≤ δ / 24 := by
    rw [Measure.real_def, Measure.prod_prod, measure_univ, one_mul, ← Measure.real_def,
      show E2ᶜ = {w : Fin n → Bool |
        3 * ε' * (n : ℝ) / 2 ≤ ∑ j : Fin n, if w j then (1 : ℝ) else 0} by ext w; simp [E2]]
    have hbern := bernoulli_corruption_tail_le hn1 hε0 hε1 hδ0 hδ1; exact hbern.1.trans hbern.2
  have hm_set : MeasurableSet {y : ℝ | Δ < |y - μ₀|} := measurableSet_gt_abs_sub μ₀ Δ
  have hfiber : ∀ w ∈ E2,
      μIID.real {f : Fin n → ℝ | thr ≤ cleanBadCount n L μ₀ Δ f w} ≤ tailBd := by
    intro w (hw_lt : ∑ j : Fin n, (if w j then (1 : ℝ) else 0) < 3 * ε' * (n : ℝ) / 2)
    let J := cleanBucketSet n L w; let j := J.card
    have hj_ge : 7 * (L : ℝ) / 8 ≤ (j : ℝ) := by
      have hcast : ((Finset.univ \ J).card : ℝ) + (j : ℝ) = (L : ℝ) := by
        exact_mod_cast
          (by simpa [j] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J))
      linarith [card_sdiff_cleanBucketSet_le n L w]
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hj_pos.ne')
    let e : Fin j ≃ J := J.equivFin.symm
    let Y : Fin j → (Fin n → ℝ) → ℝ := fun r f ↦
      if Δ < |bucketMean f (e r).val - μ₀| then 1 else 0
    have hY_meas : ∀ r : Fin j, Measurable (Y r) := fun r ↦
      (Measurable.ite hm_set measurable_const measurable_const).comp (measurable_bucketMean _)
    have hY_mean_le : ∀ r : Fin j, ∫ f, Y r f ∂μIID ≤ 1 / 4 := fun r ↦ by
      let B : Set (Fin (n / L) → ℝ) := {b | Δ < |sampleMean b - μ₀|}
      have hB : MeasurableSet B := hm_set.preimage measurable_sampleMean_fin
      have hm_proj : Measurable (fun (f : Fin n → ℝ) (m : Fin (n / L)) ↦
          f (bucketSubIdx (e r).val m)) := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      rw [show Y r = ((fun f m ↦ f (bucketSubIdx (e r).val m)) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))
          from rfl, integral_indicator (hm_proj hB), setIntegral_const, smul_eq_mul, mul_one]
      change μIID.real ((fun f m ↦ f (bucketSubIdx (e r).val m)) ⁻¹' B) ≤ 1 / 4
      rw [← map_measureReal_apply hm_proj hB,
        measure_pi_map_comp_injective _ fun _ _ h ↦ (bucketSubIdx_injective h).2]
      exact iid_bucket_mean_tail_le hπ_prob hD_prob hD_L2 hρ hD_mean hF hD_var hN2 hτ hL1
        ((by omega : 1 ≤ 4).trans hM4) hN_le
    have hsum_Y : ∀ f : Fin n → ℝ, ∑ r : Fin j, Y r f = cleanBadCount n L μ₀ Δ f w := fun f ↦ by
      rw [cleanBadCount_eq_card]
      have hbij : ∑ r : Fin j, Y r f =
          ∑ ℓ ∈ J, if Δ < |bucketMean f ℓ - μ₀| then (1 : ℝ) else 0 := by
        refine Finset.sum_bij (fun r _ ↦ (e r).val) (fun r _ ↦ (e r).2)
          (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) ?_ (fun _ _ ↦ rfl)
        exact fun ℓ hℓ ↦ ⟨e.symm ⟨ℓ, hℓ⟩, Finset.mem_univ _, by simp⟩
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> simp
    have hj_le_L : (j : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (show j ≤ L from (Finset.card_le_univ J).trans_eq (Fintype.card_fin L))
    have hsub_hoeff : {f : Fin n → ℝ | thr ≤ cleanBadCount n L μ₀ Δ f w} ⊆
        {f : Fin n → ℝ | (1 / 8 : ℝ) ≤ (1 / (j : ℝ)) * (∑ r : Fin j, Y r f) -
          (1 / (j : ℝ)) * ∑ r : Fin j, ∫ f', Y r f' ∂μIID} := fun f hf ↦ by
      simp only [Set.mem_ofPred_eq, ← hsum_Y f] at hf ⊢
      have hdiv_ge : thr / (L : ℝ) ≤ (1 / (j : ℝ)) * (∑ r : Fin j, Y r f) := by
        rw [one_div, inv_mul_eq_div]
        exact (div_le_div_of_nonneg_left (by dsimp only [thr]; linarith) hj_pos hj_le_L).trans
          (div_le_div_of_nonneg_right hf hj_pos.le)
      have hfrac_ge : (3 / 8 : ℝ) ≤ thr / (L : ℝ) := by
        rw [le_div_iff₀ hL_pos]; dsimp only [thr]; linarith
      have havg_le : (1 / (j : ℝ)) * ∑ r : Fin j, ∫ f', Y r f' ∂μIID ≤ 1 / 4 := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hj_pos]
        exact (sum_le_sum fun r _ ↦ hY_mean_le r).trans_eq (by simp; ring)
      linarith
    exact (measureReal_mono hsub_hoeff).trans ((measureReal_sampleMean_sub_ge_le_hoeffding hj1
      (iIndepFun_cleanBucket_ind (stationaryCleanMeasure hπ_prob D) μ₀ Δ J)
      (fun r ↦ (hY_meas r).aemeasurable) zero_lt_one
      (fun r ↦ Eventually.of_forall fun f ↦ by split_ifs <;> norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans (Real.exp_le_exp.mpr (by linarith)))
  have hA_real : (μIID.prod μW).real A ≤ tailBd := by
    rw [Measure.real_def]; refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ?_
    rw [Measure.prod_apply_symm hA_meas]
    refine (lintegral_mono fun w ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    by_cases hw : w ∈ E2
    · rw [show (fun f ↦ (f, w)) ⁻¹' A =
          {f : Fin n → ℝ | thr ≤ cleanBadCount n L μ₀ Δ f w} by ext f; simp [A, hw]]
      have hf_bd := hfiber w hw; rw [Measure.real_def] at hf_bd
      exact (ENNReal.ofReal_toReal (measure_ne_top μIID _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hf_bd)
    · rw [show (fun f ↦ (f, w)) ⁻¹' A = ∅ by ext f; simp [A, hw]]; simp
  exact ((measureReal_mono hsub_union).trans (measureReal_union_le _ _)).trans
    (add_le_add hE2c_real hA_real)

end AppendixDSteps

/-! ### 4. Subsampled Markov Coupling and RUMEM Performance Guarantees -/

section MainTheorems

private lemma compProd_snd_prod_le_add_coupling {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ₁ μ₂ : Measure α} (κ : Kernel α β)
    [IsMarkovKernel κ] (ν : Measure γ) [IsProbabilityMeasure ν] {Γ : Measure (α × α)}
    [IsProbabilityMeasure Γ] (hΓ : TauCeti.IsCoupling Γ μ₁ μ₂)
    (hneq : MeasurableSet {p : α × α | p.1 ≠ p.2}) {E : Set (β × γ)} (hE : MeasurableSet E) :
    (((μ₁ ⊗ₘ κ).map Prod.snd).prod ν).real E ≤
      (((μ₂ ⊗ₘ κ).map Prod.snd).prod ν).real E + Γ.real {p : α × α | p.1 ≠ p.2} := by
  have : IsProbabilityMeasure μ₁ := by rw [← hΓ.measurePreserving_fst.map_eq]; infer_instance
  have : IsProbabilityMeasure μ₂ := by rw [← hΓ.measurePreserving_snd.map_eq]; infer_instance
  let ν₁ := (μ₁ ⊗ₘ κ).map Prod.snd; let ν₂ := (μ₂ ⊗ₘ κ).map Prod.snd
  have : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have h1d : ∀ A : Set β, MeasurableSet A → ν₁ A ≤ ν₂ A + Γ {p : α × α | p.1 ≠ p.2} := fun A hA ↦ by
    dsimp only [ν₁, ν₂]
    rw [Measure.map_apply measurable_snd hA, Measure.map_apply measurable_snd hA,
      Measure.compProd_apply (measurable_snd hA), Measure.compProd_apply (measurable_snd hA)]
    simp_rw [show ∀ a : α, Prod.mk a ⁻¹' (Prod.snd ⁻¹' A) = A from fun _ ↦ rfl]
    rw [← hΓ.lintegral_comp_fst (Kernel.measurable_coe κ hA).aemeasurable,
      ← hΓ.lintegral_comp_snd (Kernel.measurable_coe κ hA).aemeasurable]
    have hm_κ : Measurable (fun p : α × α ↦ κ p.2 A) :=
      (Kernel.measurable_coe κ hA).comp measurable_snd
    refine (lintegral_mono fun p ↦ ?_).trans_eq
      (by rw [lintegral_add_left hm_κ _, lintegral_indicator_one hneq])
    by_cases hp : p.1 = p.2
    · simp [hp]
    · rw [Set.indicator_of_mem hp]; exact (prob_le_one (μ := κ p.1) (s := A)).trans le_add_self
  have henn : (ν₁.prod ν) E ≤ (ν₂.prod ν) E + Γ {p : α × α | p.1 ≠ p.2} := by
    rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hE]
    refine (lintegral_mono fun y ↦ h1d _ ((measurable_id.prodMk measurable_const) hE)).trans_eq ?_
    rw [lintegral_add_right _ measurable_const]; simp
  rw [Measure.real_def, Measure.real_def, Measure.real_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) henn

private lemma map_subsample_compProd {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N n : ℕ} (μX : Measure (Fin N → S)) [IsProbabilityMeasure μX]
    {D : S → Measure ℝ} (hD : ∀ s, IsProbabilityMeasure (D s)) {ι : Fin n → Fin N}
    (hι : Function.Injective ι) :
    (μX ⊗ₘ cleanProductKernel D N).map
        (fun p : (Fin N → S) × (Fin N → ℝ) ↦ fun j : Fin n ↦ p.2 (ι j)) =
      ((μX.map (fun x (j : Fin n) ↦ x (ι j))) ⊗ₘ cleanProductKernel D n).map Prod.snd := by
  have := isMarkovKernel_cleanProductKernel hD N; have := isMarkovKernel_cleanProductKernel hD n
  have hψ : Measurable (fun x : Fin N → S ↦ fun j : Fin n ↦ x (ι j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (ι j)
  have hφ : Measurable (fun p : (Fin N → S) × (Fin N → ℝ) ↦ fun j : Fin n ↦ p.2 (ι j)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (ι j)).comp measurable_snd
  have : IsProbabilityMeasure (μX.map (fun x (j : Fin n) ↦ x (ι j))) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
  ext A hA; rw [Measure.map_apply hφ hA, Measure.map_apply measurable_snd hA,
    Measure.compProd_apply (hφ hA), Measure.compProd_apply (measurable_snd hA)]
  simp_rw [show ∀ y : Fin n → S, Prod.mk y ⁻¹' (Prod.snd ⁻¹' A) = A from fun _ ↦ rfl]
  rw [lintegral_map (Kernel.measurable_coe _ hA) hψ]; refine lintegral_congr fun x ↦ ?_
  change (cleanProductKernel D N x) ((fun f : Fin N → ℝ ↦ fun j : Fin n ↦ f (ι j)) ⁻¹' A) =
    (cleanProductKernel D n (fun j : Fin n ↦ x (ι j))) A
  rw [← Measure.map_apply (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (ι j)) hA]
  simp only [cleanProductKernel_apply]; have := fun k ↦ hD (x k)
  rw [measure_pi_map_comp_injective _ hι]

private lemma map_snd_pi_compProd {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π : S → ℝ} (hπ_prob : IsProbDist π) {D : S → Measure ℝ}
    (hD : ∀ s, IsProbabilityMeasure (D s)) (n : ℕ) :
    ((Measure.pi fun _ : Fin n ↦ hπ_prob.toPMF.toMeasure) ⊗ₘ cleanProductKernel D n).map
        Prod.snd = Measure.pi (fun _ : Fin n ↦ stationaryCleanMeasure hπ_prob D) := by
  have := isMarkovKernel_cleanProductKernel hD n
  have := isProbabilityMeasure_stationaryCleanMeasure hπ_prob hD
  have : IsMarkovKernel ⟨D, Measurable.of_discrete⟩ := ⟨fun x ↦ hD x⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_snd (.univ_pi hs),
    Measure.compProd_apply (measurable_snd (.univ_pi hs))]
  simp_rw [show ∀ x : Fin n → S, Prod.mk x ⁻¹' (Prod.snd ⁻¹' Set.univ.pi s) = Set.univ.pi s
    from fun _ ↦ rfl, cleanProductKernel_apply, Measure.pi_pi]
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun j ↦
    (Measurable.of_discrete (f := fun s₀ : S ↦ D s₀ (s j)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [stationaryCleanMeasure_def, Measure.map_apply measurable_snd (hs j),
    Measure.compProd_apply (measurable_snd (hs j))]; rfl

private lemma measurableSet_rumem_bad_good (τMix N : ℕ) (ε δ μ₀ rad : ℝ) :
    MeasurableSet {y : Fin N → ℝ | rad < |rumem τMix N ε δ y - μ₀|} ∧
    MeasurableSet {y : Fin N → ℝ | |rumem τMix N ε δ y - μ₀| ≤ rad} :=
  ⟨(measurableSet_gt_abs_sub μ₀ rad).preimage (measurable_rumem τMix N ε δ),
   (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      measurable_const).preimage (measurable_rumem τMix N ε δ)⟩

/-- Performance guarantee for `RUMEM` under general adaptive Huber contamination: applies to any
Markovian state sequence `(X_k)` with conditionally independent clean observations
`fClean_k ~ D(X_k)`, independent `Bernoulli(ε)` corruption indicators `W_k`, and arbitrary
measurable corrupted outputs `fAdv_k`, with explicit universal constant
`rumemUniversalConst = 150`. -/
theorem rumem_error_prob_le_of_huberProcess {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) (hmix : ∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ 1 / 4)
    {D : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hD_L2 : ∀ x, MemLp id 2 (D x)) {F : S → ℝ} {ψ ρ : ℝ} (hψ : 0 ≤ ψ) (hρ : 0 ≤ ρ)
    (hD_mean : ∀ x, ∫ r, r ∂(D x) = F x) (hF : ∀ x, |F x| ≤ ψ)
    (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : max 2 (4 * rumemBucketCount ε δ N (rumemSubsampleCount N
      (rumemGap (markovMixingTime P π) N δ)) * rumemGap (markovMixingTime P π) N δ) ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin N → Ω → S) (fClean : Fin N → Ω → ℝ) (W : Fin N → Ω → Bool)
    (fAdv : Fin N → Ω → ℝ) (hX_meas : ∀ k, Measurable (X k))
    (hfClean_meas : ∀ k, Measurable (fClean k)) (hW_meas : ∀ k, Measurable (W k))
    (hfAdv_meas : ∀ k, Measurable (fAdv k))
    (hIndep : IndepFun (fun ω ↦ (fun k : Fin N ↦ X k ω, fun k : Fin N ↦ fClean k ω))
      (fun ω (k : Fin N) ↦ W k ω) μ)
    (hW_law : μ.map (fun ω (k : Fin N) ↦ W k ω) =
      Measure.pi (fun _ : Fin N ↦ corruptionCoinMeasure ε))
    (hXF_law : μ.map (fun ω ↦ (fun k : Fin N ↦ X k ω, fun k : Fin N ↦ fClean k ω)) =
      markovPrefixLaw hP hπ_prob N ⊗ₘ cleanProductKernel D N) :
    let τMix := markovMixingTime P π; let τ := rumemGap τMix N δ
    let fTilde : Fin N → Ω → ℝ := fun k ω ↦ if W k ω then fAdv k ω else fClean k ω
    let rad := rumemUniversalConst * max ψ ρ *
      (Real.sqrt ε + Real.sqrt (((τ : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / δ)))
    μ.real {ω | rad < |rumem τMix N ε δ (fun k ↦ fTilde k ω) - stationaryMean π F|} ≤ δ ∧
    1 - δ ≤ μ.real {ω | |rumem τMix N ε δ (fun k ↦ fTilde k ω) - stationaryMean π F| ≤ rad} := by
  intro τMix τ fTilde rad; have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_cap : 4 * rumemBucketCount ε δ N (rumemSubsampleCount N τ) * τ ≤ N :=
    (le_max_right _ _).trans hN
  have hτMix1 : 1 ≤ τMix := by
    dsimp only [τMix]; rw [markovMixingTime_def]; exact (markovMixingTimeEta_spec hmix).1
  have hτ2 : 2 ≤ τ := two_le_rumemGap hτMix1 (by omega) hδ0 hδ1.le; have hτ1 : 1 ≤ τ := by omega
  let n := rumemSubsampleCount N τ; let L := rumemBucketCount ε δ N n
  let ε' := rumemEffectiveCorruption ε δ n; let μ₀ := stationaryMean π F
  obtain ⟨hL1, _, h256log⟩ :=
    rumemBucketCount_bounds hN2 (one_le_rumemSubsampleCount N τ) hε0 hδ0 hδ1
  have : NeZero L := ⟨Nat.ne_of_gt hL1⟩
  let Δ := 4 * Real.sqrt (L : ℝ) * (Real.sqrt 2 * max ψ ρ) * Real.sqrt ((τ : ℝ) / (N : ℝ))
  have hΔ_le_rad : Δ ≤ rad := rumem_deviation_le_universalConst hτ2 hψ hε0 hδ0 hδ1 hN2 hN_cap
  let ι : Fin n → Fin N := fun j ↦ ⟨j.val * τ, by
    have hj : j.val ≤ (N - 1) / τ := by
      have h : j.val < rumemSubsampleCount N τ := j.isLt
      rw [rumemSubsampleCount_def] at h; exact Nat.lt_succ_iff.mp h
    exact lt_of_le_of_lt ((Nat.mul_le_mul_right τ hj).trans (Nat.div_mul_le_self (N - 1) τ))
      (by omega)⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < τ) (congrArg Fin.val h))
  let E_bad := badSubsampleSet n L μ₀ Δ ε'
  have hE_bad_meas : MeasurableSet E_bad := measurableSet_badSubsample n L μ₀ Δ ε'
  let fTVec : Ω → Fin N → ℝ := fun ω k ↦ fTilde k ω
  let subPair : Ω → (Fin n → ℝ) × (Fin n → Bool) :=
    fun ω ↦ (fun j ↦ fClean (ι j) ω, fun j ↦ W (ι j) ω)
  have hsub_ω : {ω | rad < |rumem τMix N ε δ (fTVec ω) - μ₀|} ⊆ subPair ⁻¹' E_bad := by
    intro ω hω; simp only [fTVec, Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
    have hbad_Δ := hΔ_le_rad.trans_lt hω
    rw [rumem_def, rumemWithParams_eq_medianOfMeans (by omega : 1 ≤ N) hτ1] at hbad_Δ
    exact det_bad_medianOfMeans_imp (fun j ↦ fTilde (ι j) ω) (fun j ↦ fClean (ι j) ω)
      (fun j ↦ fAdv (ι j) ω) (fun j ↦ W (ι j) ω) μ₀ Δ ε' (fun _ ↦ rfl) hbad_Δ
  let μ_X_sub : Measure (Fin n → S) :=
    (markovChainLaw hπ_prob.toPMF.toMeasure (markovKernel hP)).map
      (fun traj (j : Fin n) ↦ traj (j.val * τ))
  let μ_W_sub : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ corruptionCoinMeasure ε)
  have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
  have := isProbabilityMeasure_markovPrefixLaw hP hπ_prob N
  have := isMarkovKernel_cleanProductKernel hD_prob n
  have hmap_sub : μ.map subPair =
      ((μ_X_sub ⊗ₘ cleanProductKernel D n).map Prod.snd).prod μ_W_sub := by
    let φ : ((Fin N → S) × (Fin N → ℝ)) → (Fin n → ℝ) := fun p j ↦ p.2 (ι j)
    let ψ : (Fin N → Bool) → (Fin n → Bool) := fun w j ↦ w (ι j)
    have hφ : Measurable φ :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (ι j)).comp measurable_snd
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (ι j)
    rw [(hIndep.comp hφ hψ).map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr fun j ↦ hfClean_meas (ι j)).aemeasurable
      (measurable_pi_iff.mpr fun j ↦ hW_meas (ι j)).aemeasurable]
    congr 1
    · rw [show μ.map (fun ω (j : Fin n) ↦ fClean (ι j) ω) =
          (μ.map (fun ω ↦ (fun k : Fin N ↦ X k ω, fun k : Fin N ↦ fClean k ω))).map φ by
          rw [Measure.map_map hφ ((measurable_pi_iff.mpr hX_meas).prodMk
            (measurable_pi_iff.mpr hfClean_meas))]; rfl,
        hXF_law, map_subsample_compProd (markovPrefixLaw hP hπ_prob N) hD_prob hι_inj,
        show (markovPrefixLaw hP hπ_prob N).map (fun x (j : Fin n) ↦ x (ι j)) = μ_X_sub by
          rw [markovPrefixLaw_def]; exact Measure.map_map
            (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (ι j))
            (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val)]
    · rw [show μ.map (fun ω (j : Fin n) ↦ W (ι j) ω) = (μ.map (fun ω (k : Fin N) ↦ W k ω)).map ψ by
          rw [Measure.map_map hψ (measurable_pi_iff.mpr hW_meas)]; rfl,
        hW_law]; exact measure_pi_map_comp_injective _ hι_inj
  obtain ⟨Γ, _, hΓ_coup, hΓ_neq⟩ := exists_coupling_subsampled_markov_iid hP hπ_prob n τ
  have hmix_le := (rumemSubsample_mixing_error_le hP hπ_prob hπ_stat hmix hN2 hδ0 hδ1).2
  have hcoup_bd := compProd_snd_prod_le_add_coupling (cleanProductKernel D n) μ_W_sub
    hΓ_coup MeasurableSet.of_discrete hE_bad_meas
  rw [map_snd_pi_compProd hπ_prob hD_prob n] at hcoup_bd
  have hiid_bd : ((Measure.pi fun _ : Fin n ↦ stationaryCleanMeasure hπ_prob D).prod
      μ_W_sub).real E_bad ≤ δ / 24 + Real.exp (-7 * (L : ℝ) / 256) :=
    iid_clean_buckets_bad_prob_le hπ_prob hD_prob hD_L2 hρ hD_mean hF hD_var
      hε0 hε1 hδ0 hδ1 hN2 hτ1 hN_cap
  have hexpL_le : Real.exp (-7 * (L : ℝ) / 256) ≤ δ / 8 := by
    have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 8 ≤ N by nlinarith)
    exact (Real.exp_le_exp.mpr (by linarith)).trans ((by
      rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0), inv_div] :
      Real.exp (-Real.log ((N : ℝ) / δ)) = δ / (N : ℝ)).trans_le
      (div_le_div_of_nonneg_left hδ0.le (by norm_num) hN8))
  have hmeas_pair : Measurable subPair :=
    (measurable_pi_iff.mpr fun j ↦ hfClean_meas (ι j)).prodMk
      (measurable_pi_iff.mpr fun j ↦ hW_meas (ι j))
  have hbad_le : μ.real {ω | rad < |rumem τMix N ε δ (fTVec ω) - μ₀|} ≤ δ := by
    have hstep := (measureReal_mono (μ := μ) hsub_ω).trans_eq
      ((map_measureReal_apply hmeas_pair hE_bad_meas).symm.trans (by rw [hmap_sub]))
    linarith [hstep.trans hcoup_bd, hiid_bd, hΓ_neq, hexpL_le, hmix_le]
  refine ⟨hbad_le, ?_⟩
  have hgood_meas : MeasurableSet {ω | |rumem τMix N ε δ (fTVec ω) - μ₀| ≤ rad} :=
    (measurableSet_rumem_bad_good τMix N ε δ μ₀ rad).2.preimage
      (measurable_pi_iff.mpr fun k ↦ Measurable.ite ((hW_meas k) (measurableSet_singleton true))
        (hfAdv_meas k) (hfClean_meas k))
  have hcompl := measureReal_compl hgood_meas (μ := μ)
  rw [probReal_univ, show {ω | |rumem τMix N ε δ (fTVec ω) - μ₀| ≤ rad}ᶜ =
      {ω | rad < |rumem τMix N ε δ (fTVec ω) - μ₀|} by ext ω; simp [not_le]] at hcompl
  linarith

/-- Specialization of `rumem_error_prob_le_of_huberProcess` under `IsErgodicMarkovChain P`. -/
theorem rumem_error_prob_le_of_isErgodicMarkovChain {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {D : S → Measure ℝ}
    (hD_prob : ∀ x, IsProbabilityMeasure (D x)) (hD_L2 : ∀ x, MemLp id 2 (D x))
    {F : S → ℝ} {ψ ρ : ℝ} (hψ : 0 ≤ ψ) (hρ : 0 ≤ ρ) (hD_mean : ∀ x, ∫ r, r ∂(D x) = F x)
    (hF : ∀ x, |F x| ≤ ψ) (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) {ε δ : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : max 2 (4 * rumemBucketCount ε δ N (rumemSubsampleCount N
      (rumemGap (markovMixingTime P π) N δ)) * rumemGap (markovMixingTime P π) N δ) ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin N → Ω → S) (fClean : Fin N → Ω → ℝ) (W : Fin N → Ω → Bool)
    (fAdv : Fin N → Ω → ℝ) (hX_meas : ∀ k, Measurable (X k))
    (hfClean_meas : ∀ k, Measurable (fClean k)) (hW_meas : ∀ k, Measurable (W k))
    (hfAdv_meas : ∀ k, Measurable (fAdv k))
    (hIndep : IndepFun (fun ω ↦ (fun k : Fin N ↦ X k ω, fun k : Fin N ↦ fClean k ω))
      (fun ω (k : Fin N) ↦ W k ω) μ)
    (hW_law : μ.map (fun ω (k : Fin N) ↦ W k ω) =
      Measure.pi (fun _ : Fin N ↦ corruptionCoinMeasure ε))
    (hXF_law : μ.map (fun ω ↦ (fun k : Fin N ↦ X k ω, fun k : Fin N ↦ fClean k ω)) =
      markovPrefixLaw hP hπ_prob N ⊗ₘ cleanProductKernel D N) :
    let τMix := markovMixingTime P π; let τ := rumemGap τMix N δ
    let fTilde : Fin N → Ω → ℝ := fun k ω ↦ if W k ω then fAdv k ω else fClean k ω
    let rad := rumemUniversalConst * max ψ ρ *
      (Real.sqrt ε + Real.sqrt (((τ : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / δ)))
    μ.real {ω | rad < |rumem τMix N ε δ (fun k ↦ fTilde k ω) - stationaryMean π F|} ≤ δ ∧
    1 - δ ≤ μ.real {ω | |rumem τMix N ε δ (fun k ↦ fTilde k ω) - stationaryMean π F| ≤ rad} :=
  rumem_error_prob_le_of_huberProcess hP hπ_prob hπ_stat
    (exists_mixingDist_le_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat (by norm_num))
    hD_prob hD_L2 hψ hρ hD_mean hF hD_var hε0 hε1 hδ0 hδ1 hN
    X fClean W fAdv hX_meas hfClean_meas hW_meas hfAdv_meas hIndep hW_law hXF_law

private lemma measurable_mixVec (N : ℕ) :
    Measurable (fun z : (Fin N → ℝ) × ((Fin N → Bool) × (Fin N → ℝ)) ↦
      fun k : Fin N ↦ if z.2.1 k then z.2.2 k else z.1 k) :=
  measurable_pi_iff.mpr fun k ↦ Measurable.ite
    (MeasurableSet.preimage (measurableSet_singleton true)
      ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    ((measurable_pi_apply k).comp measurable_fst)

private lemma map_mix_single (D₀ Q : Measure ℝ) [IsProbabilityMeasure D₀]
    [IsProbabilityMeasure Q] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (D₀.prod ((corruptionCoinMeasure ε).prod Q)).map
      (fun v : ℝ × (Bool × ℝ) ↦ if v.2.1 then v.2.2 else v.1) =
      ENNReal.ofReal (1 - ε) • D₀ + ENNReal.ofReal ε • Q := by
  have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
  have hmix : Measurable (fun v : ℝ × (Bool × ℝ) ↦ if v.2.1 then v.2.2 else v.1) :=
    Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
      (measurable_snd.comp measurable_snd) measurable_fst
  ext s hs; have hind : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  have hm1 : Measurable (fun v : ℝ × (Bool × ℝ) ↦ s.indicator 1 (if v.2.1 then v.2.2 else v.1)) :=
    hind.comp hmix
  rw [← lintegral_indicator_one hs, lintegral_map (f := s.indicator 1) hind hmix,
    lintegral_prod _ hm1.aemeasurable]
  have hinner : ∀ r : ℝ, ∫⁻ bq : Bool × ℝ, s.indicator 1 (if bq.1 then bq.2 else r)
      ∂((corruptionCoinMeasure ε).prod Q) =
      ENNReal.ofReal ε * Q s + ENNReal.ofReal (1 - ε) * s.indicator 1 r := fun r ↦ by
    have hm_bq : Measurable (fun bq : Bool × ℝ ↦ s.indicator 1 (if bq.1 then bq.2 else r)) :=
      hind.comp (Measurable.ite
        (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const)
    rw [lintegral_prod _ hm_bq.aemeasurable, lintegral_fintype, Fintype.sum_bool]
    simp [lintegral_indicator_one hs, corruptionCoinMeasure_def]; ring
  simp_rw [hinner]
  rw [lintegral_add_left measurable_const _, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hind, lintegral_indicator_one hs]; simp [add_comm]

/-- Performance guarantee for `RUMEM` under the Huber-contaminated Markovian sample law
`huberMarkovSampleLaw P π D Q ε N` with explicit universal constant `rumemUniversalConst = 150`. -/
theorem rumem_error_prob_le_huberMarkovSampleLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) (hmix : ∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ 1 / 4)
    {D : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hD_L2 : ∀ x, MemLp id 2 (D x)) {F : S → ℝ} {ψ ρ : ℝ} (hψ : 0 ≤ ψ) (hρ : 0 ≤ ρ)
    (hD_mean : ∀ x, ∫ r, r ∂(D x) = F x) (hF : ∀ x, |F x| ≤ ψ)
    (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : max 2 (4 * rumemBucketCount ε δ N (rumemSubsampleCount N
      (rumemGap (markovMixingTime P π) N δ)) * rumemGap (markovMixingTime P π) N δ) ≤ N) :
    let τMix := markovMixingTime P π; let τ := rumemGap τMix N δ
    let rad := rumemUniversalConst * max ψ ρ *
      (Real.sqrt ε + Real.sqrt (((τ : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / δ)))
    (huberMarkovSampleLaw hP hπ_prob D Q ε N).real
      {y : Fin N → ℝ | rad < |rumem τMix N ε δ y - stationaryMean π F|} ≤ δ ∧
    1 - δ ≤ (huberMarkovSampleLaw hP hπ_prob D Q ε N).real
      {y : Fin N → ℝ | |rumem τMix N ε δ y - stationaryMean π F| ≤ rad} := by
  intro τMix τ rad; have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
  have := isProbabilityMeasure_markovPrefixLaw hP hπ_prob N
  have := isMarkovKernel_cleanProductKernel hD_prob N
  have := isMarkovKernel_cleanProductKernel
    (fun s ↦ isProbabilityMeasure_huberContaminatedKernel hD_prob Q hε0 hε1 s) N
  let Ω₀ := ((Fin N → S) × (Fin N → ℝ)) × ((Fin N → Bool) × (Fin N → ℝ))
  let μ_XF := markovPrefixLaw hP hπ_prob N ⊗ₘ cleanProductKernel D N
  have : IsProbabilityMeasure μ_XF := by dsimp only [μ_XF]; infer_instance
  let μ_W : Measure (Fin N → Bool) := Measure.pi (fun _ : Fin N ↦ corruptionCoinMeasure ε)
  let μ_Q : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ Q)
  let μ₀ : Measure Ω₀ := μ_XF.prod (μ_W.prod μ_Q)
  let g : (Fin N → ℝ) × ((Fin N → Bool) × (Fin N → ℝ)) → Fin N → ℝ :=
    fun z k ↦ if z.2.1 k then z.2.2 k else z.1 k
  let obs : Ω₀ → Fin N → ℝ := fun ω ↦ g (ω.1.2, ω.2)
  have hg : Measurable g := measurable_mixVec N
  have hobs_meas : Measurable obs :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hmap_obs : μ₀.map obs = huberMarkovSampleLaw hP hπ_prob D Q ε N := by
    ext E hE
    rw [Measure.map_apply hobs_meas hE, huberMarkovSampleLaw_def,
      Measure.map_apply measurable_snd hE, Measure.prod_apply (hobs_meas hE),
      Measure.compProd_apply (measurable_snd hE)]
    have hm_sec : Measurable (fun x : (Fin N → S) × (Fin N → ℝ) ↦
        (μ_W.prod μ_Q) (Prod.mk x ⁻¹' (obs ⁻¹' E))) := by
      simp_rw [← lintegral_indicator_one (measurable_prodMk_left (hobs_meas hE))]
      exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hobs_meas hE)).lintegral_prod_right'
    change ∫⁻ x, _ ∂(markovPrefixLaw hP hπ_prob N ⊗ₘ cleanProductKernel D N) = _
    rw [Measure.lintegral_compProd hm_sec]; refine lintegral_congr fun x ↦ ?_
    have : IsProbabilityMeasure (cleanProductKernel D N x) := by
      rw [cleanProductKernel_apply]; have := fun k ↦ hD_prob (x k); infer_instance
    rw [show ∫⁻ f : Fin N → ℝ, (μ_W.prod μ_Q) (Prod.mk (x, f) ⁻¹' (obs ⁻¹' E))
        ∂(cleanProductKernel D N x) = ((cleanProductKernel D N x).prod (μ_W.prod μ_Q)).map g E
      by rw [Measure.map_apply hg hE, Measure.prod_apply (hg hE)]; rfl]
    congr 1; simp only [cleanProductKernel_apply]
    let eProd : (Fin N → ℝ × (Bool × ℝ)) ≃ᵐ (Fin N → ℝ) × ((Fin N → Bool) × (Fin N → ℝ)) :=
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Bool × ℝ) (Fin N)).trans
        ((MeasurableEquiv.refl _).prodCongr
          (MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (Fin N)))
    have hmp : MeasurePreserving eProd
        (Measure.pi fun k : Fin N ↦ (D (x k)).prod ((corruptionCoinMeasure ε).prod Q))
        ((Measure.pi fun k : Fin N ↦ D (x k)).prod (μ_W.prod μ_Q)) :=
      ((MeasurePreserving.id _).prod
        (measurePreserving_arrowProdEquivProdArrow Bool ℝ (Fin N) _ _)).comp
        (measurePreserving_arrowProdEquivProdArrow ℝ (Bool × ℝ) (Fin N) _ _)
    have hm_single : Measurable (fun v : ℝ × (Bool × ℝ) ↦ if v.2.1 then v.2.2 else v.1) :=
      Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
        (measurable_snd.comp measurable_snd) measurable_fst
    have := fun k ↦ hD_prob (x k)
    have := fun k ↦ isProbabilityMeasure_huberContaminatedKernel hD_prob Q hε0 hε1 (x k)
    rw [← hmp.map_eq, Measure.map_map hg eProd.measurable,
      show g ∘ eProd = fun u : Fin N → ℝ × (Bool × ℝ) ↦
        fun k : Fin N ↦ if (u k).2.1 then (u k).2.2 else (u k).1 from rfl,
      Measure.pi_map_pi fun _ ↦ hm_single.aemeasurable]
    exact congrArg Measure.pi (funext fun k ↦ map_mix_single (D (x k)) Q hε0 hε1)
  obtain ⟨hset1, hset2⟩ := measurableSet_rumem_bad_good τMix N ε δ (stationaryMean π F) rad
  rw [← hmap_obs, map_measureReal_apply hobs_meas hset1, map_measureReal_apply hobs_meas hset2]
  exact rumem_error_prob_le_of_huberProcess hP hπ_prob hπ_stat hmix hD_prob hD_L2
    hψ hρ hD_mean hF hD_var hε0 hε1 hδ0 hδ1 hN (μ := μ₀)
    (fun k ω ↦ ω.1.1 k) (fun k ω ↦ ω.1.2 k) (fun k ω ↦ ω.2.1 k) (fun k ω ↦ ω.2.2 k)
    (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))
    (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))
    (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
    (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    ((indepFun_prod measurable_id (measurable_fst.comp measurable_id)).comp
      measurable_id measurable_id)
    (by rw [show (fun (ω : Ω₀) (k : Fin N) ↦ ω.2.1 k) = Prod.fst ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod]
        simp [μ_W, measure_univ])
    (by rw [show (fun (ω : Ω₀) ↦ (fun k : Fin N ↦ ω.1.1 k, fun k : Fin N ↦ ω.1.2 k)) =
          Prod.fst from rfl, Measure.map_fst_prod]; simp [μ_XF, measure_univ])

/-- Explicit-constant `RUMEM` performance guarantee ($C = \mathrm{rumemUniversalConst} = 150$)
under the Huber-contaminated Markovian sample law. -/
theorem rumem_error_bound {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (hmix : ∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ 1 / 4) {D : S → Measure ℝ}
    (hD_prob : ∀ x, IsProbabilityMeasure (D x)) (hD_L2 : ∀ x, MemLp id 2 (D x))
    {F : S → ℝ} {ψ ρ : ℝ} (hψ : 0 ≤ ψ) (hρ : 0 ≤ ρ) (hD_mean : ∀ x, ∫ r, r ∂(D x) = F x)
    (hF : ∀ x, |F x| ≤ ψ) (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : max 2 (4 * rumemBucketCount ε δ N (rumemSubsampleCount N
      (rumemGap (markovMixingTime P π) N δ)) * rumemGap (markovMixingTime P π) N δ) ≤ N) :
    let τMix := markovMixingTime P π; let τ := rumemGap τMix N δ
    let rad := rumemUniversalConst * max ψ ρ *
      (Real.sqrt ε + Real.sqrt (((τ : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / δ)))
    1 - δ ≤ (huberMarkovSampleLaw hP hπ_prob D Q ε N).real
      {y : Fin N → ℝ | |rumem τMix N ε δ y - stationaryMean π F| ≤ rad} :=
  (rumem_error_prob_le_huberMarkovSampleLaw hP hπ_prob hπ_stat hmix hD_prob hD_L2
    hψ hρ hD_mean hF hD_var Q hε0 hε1 hδ0 hδ1 hN).2

/-- Existential universal-constant formulation of the `RUMEM` performance guarantee: there exists
a universal constant $C \ge 1$ ($C = 150$) such that for every finite-state stationary Markov chain
with quarter-TV mixing time $\tau_{\mathrm{mix}}$, every Huber contamination level
$\epsilon \in [0, 1]$, every confidence level $\delta \in (0, 1)$, and every
$N \ge \max\{2, 4 L \tau\}$, the `RUMEM` error is at most
$C \max\{\psi, \rho\} (\sqrt{\epsilon} + \sqrt{(\tau / N)\log(N / \delta)})$ with probability
at least $1 - \delta$. -/
theorem exists_rumem_error_bound.{u} : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : Type u} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
      {P : Matrix S S ℝ} (_hP : IsStochasticMatrix P) {π : S → ℝ} (_hπ_prob : IsProbDist π),
      IsStationaryMeasure P π → (∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ 1 / 4) →
      ∀ {D : S → Measure ℝ}, (∀ x, IsProbabilityMeasure (D x)) → (∀ x, MemLp id 2 (D x)) →
      ∀ {F : S → ℝ} {ψ ρ : ℝ}, 0 ≤ ψ → 0 ≤ ρ → (∀ x, ∫ r, r ∂(D x) = F x) →
      (∀ x, |F x| ≤ ψ) → (∀ x, variance id (D x) ≤ ρ ^ 2) →
      ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε δ : ℝ}, 0 ≤ ε → ε ≤ 1 → 0 < δ → δ < 1 →
      ∀ {N : ℕ}, max 2 (4 * rumemBucketCount ε δ N (rumemSubsampleCount N
        (rumemGap (markovMixingTime P π) N δ)) * rumemGap (markovMixingTime P π) N δ) ≤ N →
      let τMix := markovMixingTime P π; let τ := rumemGap τMix N δ
      let rad := C * max ψ ρ *
        (Real.sqrt ε + Real.sqrt (((τ : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / δ)))
      1 - δ ≤ (huberMarkovSampleLaw _hP _hπ_prob D Q ε N).real
        {y : Fin N → ℝ | |rumem τMix N ε δ y - stationaryMean π F| ≤ rad} :=
  ⟨rumemUniversalConst, by rw [rumemUniversalConst_def]; norm_num,
    fun {S} _ _ _ _ {P} hP {π} hπ_prob hπ_stat hmix {D} hD_prob hD_L2 {F ψ ρ}
        hψ hρ hD_mean hF hD_var Q _ {ε δ} hε0 hε1 hδ0 hδ1 {N} hN ↦
      rumem_error_bound hP hπ_prob hπ_stat hmix hD_prob hD_L2
        hψ hρ hD_mean hF hD_var Q hε0 hε1 hδ0 hδ1 hN⟩

/-- Concrete non-vacuity witness on `S = Fin 2` with a symmetric two-state Markov chain,
non-constant mean function $F(0) = 1, F(1) = -1$, corruption level $\epsilon = 0$,
confidence $\delta = 1/2$, adversarial outlier $\mathcal{Q} = \delta_{100}$, and horizon
$N = 131072$, verifying that all hypotheses of `rumem_error_prob_le_huberMarkovSampleLaw` hold
jointly with strictly positive radius. -/
theorem witness_flipChainFinTwo_rumem :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : IsStochasticMatrix P) (π : Fin 2 → ℝ)
      (hπ_prob : IsProbDist π) (D : Fin 2 → Measure ℝ) (F : Fin 2 → ℝ) (ψ ρ : ℝ)
      (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (ε δ : ℝ) (N : ℕ),
      IsStationaryMeasure P π ∧ (∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ 1 / 4) ∧
      (∀ x, IsProbabilityMeasure (D x)) ∧ (∀ x, MemLp id 2 (D x)) ∧ 0 ≤ ψ ∧ 0 ≤ ρ ∧
      (∀ x, ∫ r, r ∂(D x) = F x) ∧ (∀ x, |F x| ≤ ψ) ∧ (∀ x, variance id (D x) ≤ ρ ^ 2) ∧
      0 ≤ ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
      max 2 (4 * rumemBucketCount ε δ N (rumemSubsampleCount N
        (rumemGap (markovMixingTime P π) N δ)) * rumemGap (markovMixingTime P π) N δ) ≤ N ∧
      0 < rumemUniversalConst * max ψ ρ * (Real.sqrt ε + Real.sqrt
        (((rumemGap (markovMixingTime P π) N δ : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / δ))) ∧
      1 - δ ≤ (huberMarkovSampleLaw hP hπ_prob D Q ε N).real
        {y : Fin N → ℝ | |rumem (markovMixingTime P π) N ε δ y - stationaryMean π F| ≤
          rumemUniversalConst * max ψ ρ * (Real.sqrt ε + Real.sqrt
            (((rumemGap (markovMixingTime P π) N δ : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / δ)))} := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  have hP : IsStochasticMatrix P := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
    fun i ↦ by fin_cases i <;> simp [P, Fin.sum_univ_two] <;> norm_num⟩
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hπ_prob : IsProbDist π := ⟨fun _ ↦ by norm_num [π], by simp [π]⟩
  have hπ_stat : IsStationaryMeasure P π := by
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, P, π, Fin.sum_univ_two] <;> norm_num
  have hmix1 : mixingDist P π 1 ≤ 1 / 4 := by
    rw [mixingDist_le_iff (by norm_num)]; intro x
    have htv0 : tvDistVec (fun y ↦ (P ^ 1) x y) π = 0 := by
      rw [pow_one, tvDistVec_apply]; fin_cases x <;> simp [P, π, Fin.sum_univ_two]
    linarith
  have hmix : ∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ 1 / 4 := ⟨1, le_rfl, hmix1⟩
  have hτMix_eq : markovMixingTime P π = 1 := le_antisymm
    (by rw [markovMixingTime_def]; exact markovMixingTimeEta_le le_rfl hmix1)
    (by rw [markovMixingTime_def]; exact (markovMixingTimeEta_spec hmix).1)
  let F : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let D : Fin 2 → Measure ℝ := fun i ↦ Measure.dirac (F i)
  have hD_L2 : ∀ x, MemLp id 2 (D x) := fun x ↦ by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact ⟨(measurable_id.pow_const 2).aestronglyMeasurable,
      by simp [D, HasFiniteIntegral, lintegral_dirac]⟩
  have hF : ∀ x, |F x| ≤ 1 := fun x ↦ by fin_cases x <;> norm_num [F]
  have hD_var : ∀ x, variance id (D x) ≤ 1 ^ 2 := fun x ↦ by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp [D]
  have hN_bound : max 2 (4 * rumemBucketCount 0 (1 / 2) 131072
      (rumemSubsampleCount 131072 (rumemGap (markovMixingTime P π) 131072 (1 / 2))) *
      rumemGap (markovMixingTime P π) 131072 (1 / 2)) ≤ 131072 := by
    rw [hτMix_eq]; let τ := rumemGap 1 131072 (1 / 2); let n := rumemSubsampleCount 131072 τ
    have hτ_le21 : τ ≤ 21 := by
      dsimp only [τ]; rw [rumemGap_def, Nat.ceil_le]
      exact_mod_cast (by
        rw [mul_one, Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
        : Real.logb 2 (6 * (131072 : ℝ) / (1 / 2)) * (1 : ℝ) ≤ (21 : ℝ))
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])
    have hlog48 : Real.log 48 < 6 := (Real.log_le_log (by norm_num)
      (by norm_num : (48 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ))).trans_lt
      (by rw [Real.log_pow]; push_cast; linarith)
    have hlogN : Real.log ((131072 : ℝ) / (1 / 2)) < 19 := by
      rw [show (131072 : ℝ) / (1 / 2) = (2 : ℝ) ^ (18 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast one_le_rumemSubsampleCount 131072 τ
    have hε'_eq : 12 * rumemEffectiveCorruption 0 (1 / 2) n * (n : ℝ) = 128 * Real.log 48 := by
      rw [rumemEffectiveCorruption_def]; field_simp [hn_pos.ne']; ring
    have hnn : 0 ≤ 12 * rumemEffectiveCorruption 0 (1 / 2) n * (n : ℝ) +
        256 / 7 * Real.log ((131072 : ℝ) / (1 / 2)) := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 48),
        Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 131072 / (1 / 2))]
    have hL_le : (rumemBucketCount 0 (1 / 2) 131072 n : ℝ) ≤ 1464 := by
      rw [rumemBucketCount_def]; linarith [Nat.ceil_lt_add_one hnn]
    have h4Lτ_real : (4 * rumemBucketCount 0 (1 / 2) 131072 n * τ : ℝ) ≤ 131072 := by
      have : (τ : ℝ) ≤ 21 := by exact_mod_cast hτ_le21
      nlinarith [Nat.cast_nonneg (α := ℝ) τ]
    exact max_le (by omega) (by exact_mod_cast h4Lτ_real)
  refine ⟨P, hP, π, hπ_prob, D, F, 1, 1, Measure.dirac 100, inferInstance, 0, 1 / 2, 131072,
    hπ_stat, hmix, fun _ ↦ inferInstance, hD_L2, zero_le_one, zero_le_one, fun _ ↦ by simp [D],
    hF, hD_var, le_rfl, zero_le_one, by norm_num, by norm_num, hN_bound, ?_,
    (rumem_error_prob_le_huberMarkovSampleLaw hP hπ_prob hπ_stat hmix (fun _ ↦ inferInstance)
      hD_L2 zero_le_one zero_le_one (fun _ ↦ by simp [D]) hF hD_var (Measure.dirac 100) le_rfl
      zero_le_one (by norm_num) (by norm_num) hN_bound).2⟩
  rw [rumemUniversalConst_def, max_self, hτMix_eq]
  have hτ_pos : (0 : ℝ) < (rumemGap 1 131072 (1 / 2) : ℝ) := by
    exact_mod_cast (show 0 < rumemGap 1 131072 (1 / 2) by
      have := two_le_rumemGap le_rfl (by omega : 1 ≤ 131072) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num); omega)
  have hlog_pos : 0 < Real.log ((131072 : ℝ) / (1 / 2)) := Real.log_pos (by norm_num)
  positivity

end MainTheorems

end Papers.arxiv_2502_04662
