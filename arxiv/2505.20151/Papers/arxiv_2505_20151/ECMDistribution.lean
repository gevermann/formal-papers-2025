module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, Marc Kéry, Trevor
   Hefley, "The evolving categories multinomial distribution: introduction with applications to
   movement ecology and vote transfer", arXiv:2505.20151 (v1), https://arxiv.org/abs/2505.20151v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2505_20151.Defs
public import TauCeti.Probability.Distributions.Multinomial.Moments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Distribution Properties of the Evolving Categories Multinomial (ECM) Distribution

This module establishes the characteristic function, one-time marginal multinomial distributions,
joint two-time characteristic function, two-time conditional sum-of-independent-multinomials laws,
and first- and second-moment and covariance structures of the evolving categories multinomial (ECM)
distribution.

## Main declarations

* `Papers.arxiv_2505_20151.charFun_ecmMeasure`,
  `Papers.arxiv_2505_20151.charFun_of_hasLaw_ecmMeasure`,
  `Papers.arxiv_2505_20151.integral_exp_of_hasLaw_ecmMeasure`: characteristic function of the ECM
  distribution and of ECM random arrangements.
* `Papers.arxiv_2505_20151.map_timeSlice_ecmMeasure`,
  `Papers.arxiv_2505_20151.hasLaw_timeSlice_of_hasLaw_ecmMeasure`: multinomial distribution of
  each one-time count vector `timeSlice Q k`.
* `Papers.arxiv_2505_20151.charFun_twoTime_ecmMeasure`,
  `Papers.arxiv_2505_20151.charFun_cond_timeSlice_ecmMeasure`,
  `Papers.arxiv_2505_20151.cond_timeSlice_ecmMeasure`,
  `Papers.arxiv_2505_20151.cond_timeSlice_of_hasLaw_ecmMeasure`,
  `Papers.arxiv_2505_20151.condDistrib_timeSlice_ecmMeasure`,
  `Papers.arxiv_2505_20151.condDistrib_timeSlice_of_hasLaw_ecmMeasure`: joint two-time
  characteristic function and conditional distribution of `timeSlice Q k'` given `timeSlice Q k` as
  a sum of independent multinomial vectors for `k ≠ k'`.
* `Papers.arxiv_2505_20151.integral_ecmMeasure`,
  `Papers.arxiv_2505_20151.integral_of_hasLaw_ecmMeasure`,
  `Papers.arxiv_2505_20151.integral_sumIndepMultinomial`,
  `Papers.arxiv_2505_20151.integral_mul_ecmMeasure_same_time`,
  `Papers.arxiv_2505_20151.integral_mul_ecmMeasure_diff_time`,
  `Papers.arxiv_2505_20151.covariance_ecmMeasure`,
  `Papers.arxiv_2505_20151.covariance_of_hasLaw_ecmMeasure`,
  `Papers.arxiv_2505_20151.covMatrix_map_ecmMeasure`: expectation, non-centered second moments,
  entrywise covariance, and covariance matrix scaling of the ECM distribution.

## Source correspondence

* `arXiv:2505.20151v1`, Section 2 and Appendix A.1–A.4 (`Prop:CharFunctionQ`, `Eq:CharFunctionQ`,
  `Proof:CharFunctionQ`, `Eq:CharX`, `Eq:QmarginX`, `Prop:OneTimeDistQ`, `Proof:OneTimeDistQ`,
  `Eq:CharacQkDevelopment`, `Eq:ProbMargin1Time`, `Prop:TwoTimesDistQ`, `Proof:TwoTimesDistQ`,
  `Eq:ConnectionCharacPairConditionalDist`, `Eq:JointQkQtilde{k}UsingQkMultinomial`,
  `Eq:ProbMargin2times`, `Eq:JointCharacQkQtilde{k}`, `Eq:JointCharacQkQtilde{k}Development`,
  `Eq:ConditionalCharFunctionQtildekQk`, `Prop:MomentsECM`, `Eq:MeanECM`, `Eq:CovQ`,
  `Proof:MomentsECM`, `Eq:InProofSecondMomQ`, `Eq:SecondMomentECMDevelop`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_20151

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Characteristic Function of the ECM Distribution -/

private theorem inner_pathCountMarginal_eq {n : ℕ} {m : Fin n → ℕ} (x : FullPath m → ℕ)
    (ξ : EuclideanSpace ℝ (ECMIndex m)) :
    ⟪multinomialToEuclidean (pathCountMarginal x), ξ⟫ =
      ⟪multinomialToEuclidean x, WithLp.toLp 2 (fun w ↦ ∑ k : Fin n, ξ ⟨k, w k⟩)⟫ := by
  rw [real_inner_comm, inner_multinomialToEuclidean,
    real_inner_comm, inner_multinomialToEuclidean]
  simp only [pathCountMarginal_apply, Fintype.sum_sigma]
  calc
    ∑ k : Fin n, ∑ l : Fin (m k), ξ ⟨k, l⟩ * ((∑ w with w k = l, x w : ℕ) : ℝ)
      = ∑ k : Fin n, ∑ l : Fin (m k), ∑ w with w k = l, ξ ⟨k, w k⟩ * (x w : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [(Finset.mem_filter.mp hw).2]
    _ = ∑ k : Fin n, ∑ w : FullPath m, ξ ⟨k, w k⟩ * (x w : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Finset.sum_fiberwise_of_maps_to (g := fun w : FullPath m ↦ w k)
            (fun _ _ ↦ Finset.mem_univ _) _
    _ = ∑ w : FullPath m, (∑ k : Fin n, ξ ⟨k, w k⟩) * (x w : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_mul]

/-- The characteristic function of the Euclidean pushforward of `ecmMeasure N p` at frequency
arrangement `ξ` is the `N`-th power of the full-path probability-weighted sum of trajectory phase
factors. -/
theorem charFun_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (ξ : EuclideanSpace ℝ (ECMIndex m)) :
    charFun ((ecmMeasure N p).map multinomialToEuclidean) ξ =
      (∑ w : FullPath m,
        (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))) ^ N := by
  let η : EuclideanSpace ℝ (FullPath m) := WithLp.toLp 2 (fun w ↦ ∑ k : Fin n, ξ ⟨k, w k⟩)
  have hm : Measurable (multinomialToEuclidean ∘ pathCountMarginal (n := n) (m := m)) :=
    measurable_multinomialToEuclidean.comp measurable_pathCountMarginal
  have hchar : charFun ((ecmMeasure N p).map multinomialToEuclidean) ξ =
      charFun ((multinomialMeasure N p).map multinomialToEuclidean) η := by
    rw [ecmMeasure_eq_map_multinomialMeasure,
      Measure.map_map measurable_multinomialToEuclidean measurable_pathCountMarginal,
      charFun_apply, charFun_apply,
      integral_map hm.aemeasurable (by fun_prop),
      integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply, η, inner_pathCountMarginal_eq x ξ]
  rw [hchar, charFun_map_multinomialToEuclidean_multinomialMeasure]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [η]

/-- If `Q` has law `ecmMeasure N p` under `P`, the characteristic function of its Euclidean cast
`multinomialToEuclidean ∘ Q` equals the `N`-th power of the full-path exponential sum. -/
theorem charFun_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ} {N : ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P)
    (ξ : EuclideanSpace ℝ (ECMIndex m)) :
    charFun (P.map (multinomialToEuclidean ∘ Q)) ξ =
      (∑ w : FullPath m,
        (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))) ^ N := by
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_multinomialToEuclidean.aemeasurable
    hQ.aemeasurable, hQ.map_eq, charFun_ecmMeasure]

/-- Expectation form of the characteristic function of an ECM random arrangement `Q` evaluated at
any real frequency family `ξ : ECMIndex m → ℝ`. -/
theorem integral_exp_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ} {N : ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P) (ξ : ECMIndex m → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
        ∑ k : Fin n, ∑ l : Fin (m k), (Q ω ⟨k, l⟩ : ℂ) * (ξ ⟨k, l⟩ : ℂ)) ∂P =
      (∑ w : FullPath m,
        (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))) ^ N := by
  let ξE : EuclideanSpace ℝ (ECMIndex m) := WithLp.toLp 2 ξ
  have hcomp : HasLaw (multinomialToEuclidean ∘ Q)
      ((ecmMeasure N p).map multinomialToEuclidean) P :=
    (HasLaw.mk measurable_multinomialToEuclidean.aemeasurable rfl).comp hQ
  have hrhs :
      (∑ w : FullPath m,
        (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))) ^ N =
        charFun (P.map (multinomialToEuclidean ∘ Q)) ξE := by
    rw [charFun_of_hasLaw_ecmMeasure hQ ξE]
  rw [hrhs, charFun_apply, integral_map hcomp.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [real_inner_comm, inner_multinomialToEuclidean]
  simp only [Fintype.sum_sigma, ξE]
  push_cast
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### 2. One-Time Marginal Distributions -/

private def singleTimeFreq {n : ℕ} {m : Fin n → ℕ} (k : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (m k))) : EuclideanSpace ℝ (ECMIndex m) :=
  WithLp.toLp 2 fun i ↦ if h : i.1 = k then ξ (h ▸ i.2) else 0

private theorem inner_timeSlice_eq_singleTimeFreq {n : ℕ} {m : Fin n → ℕ}
    (q : ECMIndex m → ℕ) (k : Fin n) (ξ : EuclideanSpace ℝ (Fin (m k))) :
    ⟪multinomialToEuclidean (timeSlice q k), ξ⟫ =
      ⟪multinomialToEuclidean q, singleTimeFreq k ξ⟫ := by
  rw [real_inner_comm, inner_multinomialToEuclidean,
    real_inner_comm, inner_multinomialToEuclidean]
  simp only [Fintype.sum_sigma, singleTimeFreq, WithLp.ofLp_toLp, timeSlice_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [hk']
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- At any fixed time step `k`, the one-time slice `timeSlice · k` under `ecmMeasure N p` follows
the multinomial distribution `multinomialMeasure N (oneTimeProb p k)`. -/
theorem map_timeSlice_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    (ecmMeasure N p).map (fun q ↦ timeSlice q k) = multinomialMeasure N (oneTimeProb p k) := by
  have : IsProbabilityMeasure (multinomialMeasure N (oneTimeProb p k)) :=
    isProbabilityMeasure_multinomialMeasure _ _
  have : IsProbabilityMeasure ((ecmMeasure N p).map (fun q ↦ timeSlice q k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_timeSlice k).aemeasurable).mpr inferInstance
  apply eq_of_charFun_multinomialToEuclidean
  ext ξ
  have hlhs :
      charFun (((ecmMeasure N p).map (fun q ↦ timeSlice q k)).map multinomialToEuclidean) ξ =
        charFun ((ecmMeasure N p).map multinomialToEuclidean) (singleTimeFreq k ξ) := by
    rw [Measure.map_map measurable_multinomialToEuclidean (measurable_timeSlice k),
      charFun_apply, charFun_apply,
      integral_map (measurable_multinomialToEuclidean.comp (measurable_timeSlice k)).aemeasurable
        (by fun_prop),
      integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]
    congr 1
    funext q
    simp only [Function.comp_apply, inner_timeSlice_eq_singleTimeFreq]
  rw [hlhs, charFun_ecmMeasure, charFun_map_multinomialToEuclidean_multinomialMeasure]
  congr 1
  have hstep : ∀ w : FullPath m,
      ∑ k' : Fin n, ((singleTimeFreq k ξ) ⟨k', w k'⟩ : ℂ) = (ξ (w k) : ℂ) := by
    intro w
    rw [Finset.sum_eq_single k]
    · simp [singleTimeFreq]
    · intro k' _ hk'
      simp [singleTimeFreq, hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simp_rw [hstep]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : FullPath m ↦ w k)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [oneTimeProb_weights]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [(Finset.mem_filter.mp hw).2]

/-- If `Q` has law `ecmMeasure N p` under `P`, then for every time `k` the one-time count vector
`fun ω ↦ timeSlice (Q ω) k` has law `multinomialMeasure N (oneTimeProb p k)`. -/
theorem hasLaw_timeSlice_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {k : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmMeasure N p) P) :
    HasLaw (fun ω ↦ timeSlice (Q ω) k) (multinomialMeasure N (oneTimeProb p k)) P :=
  (HasLaw.mk (measurable_timeSlice k).aemeasurable (map_timeSlice_ecmMeasure N p k)).fun_comp hQ

/-- The probability that the one-time slice at `k` equals `q` under `ecmMeasure N p` equals the
singleton mass of `q` under `multinomialMeasure N (oneTimeProb p k)`. -/
theorem ecmMeasure_timeSlice_eq_multinomialMeasure_singleton {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) (q : Fin (m k) → ℕ) :
    ecmMeasure N p {r | timeSlice r k = q} = multinomialMeasure N (oneTimeProb p k) {q} := by
  rw [← map_timeSlice_ecmMeasure N p k,
    Measure.map_apply (measurable_timeSlice k) (MeasurableSet.singleton q)]
  rfl

/-- A one-time fiber `{r | timeSlice r k = q}` has nonzero mass under `ecmMeasure N p` if and only
if `q` has nonzero singleton mass under `multinomialMeasure N (oneTimeProb p k)`. -/
theorem ecmMeasure_timeSlice_ne_zero_iff {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) (q : Fin (m k) → ℕ) :
    ecmMeasure N p {r | timeSlice r k = q} ≠ 0 ↔
      multinomialMeasure N (oneTimeProb p k) {q} ≠ 0 := by
  rw [ecmMeasure_timeSlice_eq_multinomialMeasure_singleton]

/-! ### 3. Joint Two-Time Characteristic Function and Conditional Distribution -/

private def twoTimeFreq {n : ℕ} {m : Fin n → ℕ} (k k' : Fin n)
    (ξ : Fin (m k') → ℝ) (η : Fin (m k) → ℝ) : EuclideanSpace ℝ (ECMIndex m) :=
  WithLp.toLp 2 fun i ↦
    if h' : i.1 = k' then ξ (h' ▸ i.2)
    else if h : i.1 = k then η (h ▸ i.2)
    else 0

/-- Expectation form of the joint characteristic function of `(timeSlice · k', timeSlice · k)`
under `ecmMeasure N p` for distinct times `k ≠ k'`. -/
theorem integral_exp_twoTime_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k')
    (ξ : Fin (m k') → ℝ) (η : Fin (m k) → ℝ) :
    ∫ r, Complex.exp (Complex.I *
        ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
          ∑ l : Fin (m k), (η l : ℂ) * (timeSlice r k l : ℂ))) ∂ecmMeasure N p =
      (∑ l' : Fin (m k'), ∑ l : Fin (m k),
        ((twoTimeProb p k k').weights (l, l') : ℂ) *
          Complex.exp (Complex.I * ((ξ l' : ℂ) + (η l : ℂ)))) ^ N := by
  have hfreq_sum : ∀ r : ECMIndex m → ℕ,
      ∑ j : Fin n, ∑ l : Fin (m j), (r ⟨j, l⟩ : ℂ) * (twoTimeFreq k k' ξ η ⟨j, l⟩ : ℂ) =
        (∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
          ∑ l : Fin (m k), (η l : ℂ) * (timeSlice r k l : ℂ) := by
    intro r
    classical
    rw [← Finset.sum_subset (s₁ := {k', k}) (Finset.subset_univ _)]
    · simp only [Finset.sum_pair hk.symm, twoTimeFreq, WithLp.ofLp_toLp, ↓reduceDIte, hk,
        timeSlice_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      push Not at hj
      simp [twoTimeFreq, hj.1, hj.2]
  have hlhs := integral_exp_of_hasLaw_ecmMeasure (HasLaw.id (μ := ecmMeasure N p))
    (twoTimeFreq k k' ξ η)
  simp only [id_eq] at hlhs
  simp_rw [hfreq_sum] at hlhs
  rw [hlhs]
  congr 1
  have hpath : ∀ w : FullPath m,
      ∑ j : Fin n, (twoTimeFreq k k' ξ η ⟨j, w j⟩ : ℂ) = (ξ (w k') : ℂ) + (η (w k) : ℂ) := by
    intro w
    classical
    rw [← Finset.sum_subset (s₁ := {k', k}) (Finset.subset_univ _)]
    · simp [Finset.sum_pair hk.symm, twoTimeFreq, hk]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      push Not at hj
      simp [twoTimeFreq, hj.1, hj.2]
  simp_rw [hpath]
  rw [Finset.sum_comm, ← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : FullPath m ↦ (w k, w k'))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ⟨l, l'⟩ _ ↦ ?_
  rw [twoTimeProb_weights]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rcases (Finset.mem_filter.mp hw).2 with ⟨rfl, rfl⟩
  rfl

/-- Joint two-time characteristic function of `(timeSlice · k', timeSlice · k)` under
`ecmMeasure N p` for distinct times `k ≠ k'`. -/
theorem charFun_twoTime_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k')
    (ξ : EuclideanSpace ℝ (Fin (m k'))) (η : EuclideanSpace ℝ (Fin (m k))) :
    charFun ((ecmMeasure N p).map (fun r ↦
        WithLp.toLp 2 (multinomialToEuclidean (timeSlice r k'),
          multinomialToEuclidean (timeSlice r k))))
      (WithLp.toLp 2 (ξ, η)) =
      (∑ l' : Fin (m k'), ∑ l : Fin (m k),
        ((twoTimeProb p k k').weights (l, l') : ℂ) *
          Complex.exp (Complex.I * ((ξ l' : ℂ) + (η l : ℂ)))) ^ N := by
  have hmeas : Measurable (fun r : ECMIndex m → ℕ ↦
      WithLp.toLp 2 (multinomialToEuclidean (timeSlice r k'),
        multinomialToEuclidean (timeSlice r k))) :=
    measurable_of_countable _
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop),
    ← integral_exp_twoTime_ecmMeasure N p hk ξ η]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [WithLp.prod_inner_apply]
  dsimp only [WithLp.ofLp_toLp]
  rw [real_inner_comm ξ, real_inner_comm η,
    inner_multinomialToEuclidean, inner_multinomialToEuclidean]
  push_cast
  congr 1
  ring

/-- Random-variable version of the joint two-time characteristic function of an ECM random
arrangement `Q` for `k ≠ k'`. -/
theorem charFun_twoTime_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmMeasure N p) P)
    (ξ : EuclideanSpace ℝ (Fin (m k'))) (η : EuclideanSpace ℝ (Fin (m k))) :
    charFun (P.map (fun ω ↦
        WithLp.toLp 2 (multinomialToEuclidean (timeSlice (Q ω) k'),
          multinomialToEuclidean (timeSlice (Q ω) k))))
      (WithLp.toLp 2 (ξ, η)) =
      (∑ l' : Fin (m k'), ∑ l : Fin (m k),
        ((twoTimeProb p k k').weights (l, l') : ℂ) *
          Complex.exp (Complex.I * ((ξ l' : ℂ) + (η l : ℂ)))) ^ N := by
  let f : (ECMIndex m → ℕ) →
      WithLp 2 (EuclideanSpace ℝ (Fin (m k')) × EuclideanSpace ℝ (Fin (m k))) :=
    fun r ↦ WithLp.toLp 2 (multinomialToEuclidean (timeSlice r k'),
      multinomialToEuclidean (timeSlice r k))
  have hf : Measurable f := measurable_of_countable _
  change charFun (P.map (f ∘ Q)) (WithLp.toLp 2 (ξ, η)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hQ.aemeasurable, hQ.map_eq,
    charFun_twoTime_ecmMeasure N p hk ξ η]

/-- The characteristic function of `sumIndepMultinomial p k k' q` is the product over
`l : Fin (m k)` of the multinomial characteristic functions with sizes `q l` and transition
simplices `condTransitionSimplex p k k' l`. -/
theorem charFun_sumIndepMultinomial {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (q : Fin (m k) → ℕ)
    (ξ : EuclideanSpace ℝ (Fin (m k'))) :
    charFun ((sumIndepMultinomial p k k' q).map multinomialToEuclidean) ξ =
      ∏ l : Fin (m k),
        (∑ l' : Fin (m k'),
          ((condTransitionSimplex p k k' l).weights l' : ℂ) *
            Complex.exp (Complex.I * (ξ l' : ℂ))) ^ q l := by
  let μ : Fin (m k) → Measure (Fin (m k') → ℕ) :=
    fun l ↦ multinomialMeasure (q l) (condTransitionSimplex p k k' l)
  have (l : Fin (m k)) : IsProbabilityMeasure (μ l) := isProbabilityMeasure_multinomialMeasure _ _
  have hsum_meas : Measurable (fun z : Fin (m k) → Fin (m k') → ℕ ↦ ∑ l : Fin (m k), z l) :=
    Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l
  rw [sumIndepMultinomial_def, Measure.map_map measurable_multinomialToEuclidean hsum_meas,
    charFun_apply,
    integral_map (measurable_multinomialToEuclidean.comp hsum_meas).aemeasurable (by fun_prop)]
  let g : Fin (m k) → (Fin (m k') → ℕ) → ℂ :=
    fun l v ↦ Complex.exp ((⟪multinomialToEuclidean v, ξ⟫ : ℂ) * Complex.I)
  have hpoint : ∀ z : Fin (m k) → Fin (m k') → ℕ,
      Complex.exp ((⟪multinomialToEuclidean (∑ l : Fin (m k), z l), ξ⟫ : ℂ) * Complex.I) =
        ∏ l : Fin (m k), g l (z l) := by
    intro z
    simp only [g]
    rw [real_inner_comm, inner_multinomialToEuclidean]
    simp_rw [Finset.sum_apply, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm, inner_multinomialToEuclidean]
    push_cast
    rfl
  simp_rw [Function.comp_apply, hpoint]
  rw [integral_fintype_prod_eq_prod g]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← charFun_map_multinomialToEuclidean_multinomialMeasure (q l)
      (condTransitionSimplex p k k' l) ξ,
    charFun_apply, integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]

private theorem ecmMeasure_eq_sum_cond_timeSlice {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    ecmMeasure N p =
      ∑ q ∈ Finset.piAntidiag Finset.univ N,
        (ecmMeasure N p {r | timeSlice r k = q}) •
          (ecmMeasure N p)[| {r | timeSlice r k = q}] := by
  classical
  let μ := ecmMeasure N p
  let s := Finset.piAntidiag (Finset.univ : Finset (Fin (m k))) N
  ext E hE
  symm
  have hsum :
      (∑ q ∈ s, (μ {r | timeSlice r k = q}) • μ[| {r | timeSlice r k = q}]) E =
        ∑ q ∈ s, μ {r | timeSlice r k = q} * μ[E | {r | timeSlice r k = q}] := by
    simp [smul_apply, smul_eq_mul]
  rw [hsum]
  have hterm : ∀ q ∈ s,
      μ {r | timeSlice r k = q} * μ[E | {r | timeSlice r k = q}] =
        μ ({r | timeSlice r k = q} ∩ E) := by
    intro q _
    have hset : MeasurableSet {r : ECMIndex m → ℕ | timeSlice r k = q} :=
      measurable_timeSlice k (MeasurableSet.singleton q)
    rw [mul_comm, cond_mul_eq_inter hset]
  rw [Finset.sum_congr rfl hterm]
  have hdisj : (s : Set (Fin (m k) → ℕ)).PairwiseDisjoint
      (fun q ↦ {r : ECMIndex m → ℕ | timeSlice r k = q} ∩ E) := by
    intro q₁ _ q₂ _ hne
    refine Set.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne ?_
    exact hr₁.1.symm.trans hr₂.1
  rw [← measure_biUnion_finset hdisj fun q _ ↦
    (measurable_timeSlice k (MeasurableSet.singleton q)).inter hE]
  have hbiUnion : (⋃ q ∈ s, {r : ECMIndex m → ℕ | timeSlice r k = q} ∩ E) =
      E ∩ {r : ECMIndex m → ℕ | ∑ l : Fin (m k), r ⟨k, l⟩ = N} := by
    ext r
    simp [s, Finset.mem_piAntidiag, and_comm]
  have hconull : μ {r : ECMIndex m → ℕ | ∑ l : Fin (m k), r ⟨k, l⟩ = N}ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff
      (measurableSet_eq_fun
        (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply (⟨k, l⟩ : ECMIndex m))
        measurable_const)]
    exact ecmMeasure_sum_timeSlice N p k
  rw [hbiUnion, measure_inter_conull hconull]

private theorem joint_twoTime_sum_cond {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (m k'))) (η : Fin (m k) → ℝ) :
    ∫ r, Complex.exp (Complex.I *
        ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
          ∑ l : Fin (m k), (η l : ℂ) * (timeSlice r k l : ℂ))) ∂ecmMeasure N p =
      ∑ q ∈ Finset.piAntidiag Finset.univ N,
        (((ecmMeasure N p {r | timeSlice r k = q}).toReal : ℂ) *
          charFun ((((ecmMeasure N p)[| {r | timeSlice r k = q}]).map
            (fun r ↦ timeSlice r k')).map multinomialToEuclidean) ξ) *
          Complex.exp (Complex.I * ∑ l : Fin (m k), (η l : ℂ) * (q l : ℂ)) := by
  let μ := ecmMeasure N p
  let F : (ECMIndex m → ℕ) → ℂ := fun r ↦
    Complex.exp (Complex.I *
      ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
        ∑ l : Fin (m k), (η l : ℂ) * (timeSlice r k l : ℂ)))
  have hF_bound : ∀ r, ‖F r‖ ≤ 1 := by
    intro r
    have hreal : Complex.I *
        ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
          ∑ l : Fin (m k), (η l : ℂ) * (timeSlice r k l : ℂ)) =
        (((∑ l' : Fin (m k'), ξ l' * (timeSlice r k' l' : ℝ)) +
          ∑ l : Fin (m k), η l * (timeSlice r k l : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [F, hreal, Complex.norm_exp_ofReal_mul_I, le_refl]
  conv_lhs => rw [ecmMeasure_eq_sum_cond_timeSlice N p k]
  rw [integral_finsetSum_measure (f := F) (fun q _ ↦ by
    have : IsFiniteMeasure (μ {r | timeSlice r k = q} • μ[| {r | timeSlice r k = q}]) := by
      refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
    exact (integrable_const (1 : ℝ)).mono' (measurable_of_countable F).aestronglyMeasurable
      (Filter.Eventually.of_forall hF_bound))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_smul_measure, Complex.real_smul]
  have hAe : ∀ᵐ r ∂μ[| {r | timeSlice r k = q}],
      F r = Complex.exp (Complex.I * ∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) *
        Complex.exp (Complex.I * ∑ l : Fin (m k), (η l : ℂ) * (q l : ℂ)) := by
    filter_upwards [ae_cond_mem (measurable_timeSlice k (MeasurableSet.singleton q))] with r hr
    change timeSlice r k = q at hr
    simp only [F, hr, mul_add, Complex.exp_add]
  rw [integral_congr_ae hAe, integral_mul_const, ← mul_assoc]
  congr 2
  rw [Measure.map_map measurable_multinomialToEuclidean (measurable_timeSlice k'),
    charFun_apply,
    integral_map (measurable_multinomialToEuclidean.comp (measurable_timeSlice k')).aemeasurable
      (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [real_inner_comm, inner_multinomialToEuclidean]
  push_cast
  congr 1
  ring

private theorem joint_twoTime_multinomial_expansion {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (m k'))) (η : Fin (m k) → ℝ) :
    (∑ l' : Fin (m k'), ∑ l : Fin (m k),
        ((twoTimeProb p k k').weights (l, l') : ℂ) *
          Complex.exp (Complex.I * ((ξ l' : ℂ) + (η l : ℂ)))) ^ N =
      ∑ q ∈ Finset.piAntidiag Finset.univ N,
        (((ecmMeasure N p {r | timeSlice r k = q}).toReal : ℂ) *
          ∏ l : Fin (m k),
            (∑ l' : Fin (m k'),
              ((condTransitionSimplex p k k' l).weights l' : ℂ) *
                Complex.exp (Complex.I * (ξ l' : ℂ))) ^ q l) *
          Complex.exp (Complex.I * ∑ l : Fin (m k), (η l : ℂ) * (q l : ℂ)) := by
  let φ : Fin (m k) → ℂ := fun l ↦
    ∑ l' : Fin (m k'),
      ((condTransitionSimplex p k k' l).weights l' : ℂ) * Complex.exp (Complex.I * (ξ l' : ℂ))
  have hbase :
      (∑ l' : Fin (m k'), ∑ l : Fin (m k),
          ((twoTimeProb p k k').weights (l, l') : ℂ) *
            Complex.exp (Complex.I * ((ξ l' : ℂ) + (η l : ℂ)))) =
        ∑ l : Fin (m k),
          ((oneTimeProb p k).weights l : ℂ) * Complex.exp (Complex.I * (η l : ℂ)) * φ l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [← condTransitionSimplex_weights_mul_oneTimeProb p k k' l l']
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  rw [hbase, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq_sum : ∑ l : Fin (m k), q l = N := (Finset.mem_piAntidiag.mp hq).1
  have hmass : (ecmMeasure N p {r | timeSlice r k = q}).toReal =
      (Nat.multinomial Finset.univ q : ℝ) *
        ∏ l : Fin (m k), ((oneTimeProb p k).weights l : ℝ) ^ q l := by
    rw [ecmMeasure_timeSlice_eq_multinomialMeasure_singleton, multinomialMeasure_singleton]
    simp only [hq_sum, ↓reduceIte, multinomialWeight_toReal, multinomialWeightReal_def]
  rw [hmass]
  push_cast
  have hprod :
      ∏ l : Fin (m k),
          (((oneTimeProb p k).weights l : ℂ) * Complex.exp (Complex.I * (η l : ℂ)) * φ l) ^ q l =
        (∏ l : Fin (m k), ((oneTimeProb p k).weights l : ℂ) ^ q l) *
          (∏ l : Fin (m k), φ l ^ q l) *
          Complex.exp (Complex.I * ∑ l : Fin (m k), (η l : ℂ) * (q l : ℂ)) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hexp :
        (∏ l : Fin (m k), Complex.exp (Complex.I * (η l : ℂ)) ^ q l) =
          Complex.exp (Complex.I * ∑ l : Fin (m k), (η l : ℂ) * (q l : ℂ)) := by
      simp_rw [← Complex.exp_nat_mul]
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hexp]
    ring
  rw [hprod]
  ring

/-- Conditional characteristic function of `timeSlice · k'` given `{r | timeSlice r k = q}` under
`ecmMeasure N p` for `k ≠ k'` whenever the conditioning fiber has nonzero probability. -/
theorem charFun_cond_timeSlice_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {q : Fin (m k) → ℕ} (hq : ecmMeasure N p {r | timeSlice r k = q} ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (m k'))) :
    charFun ((((ecmMeasure N p)[| {r | timeSlice r k = q}]).map
        (fun r ↦ timeSlice r k')).map multinomialToEuclidean) ξ =
      ∏ l : Fin (m k),
        (∑ l' : Fin (m k'),
          ((condTransitionSimplex p k k' l).weights l' : ℂ) *
            Complex.exp (Complex.I * (ξ l' : ℂ))) ^ q l := by
  have hq_mult : multinomialMeasure N (oneTimeProb p k) {q} ≠ 0 :=
    (ecmMeasure_timeSlice_ne_zero_iff N p k q).mp hq
  have hq_sum : ∑ l : Fin (m k), q l = N :=
    ((multinomialMeasure_singleton_ne_zero_iff N (oneTimeProb p k) q).mp hq_mult).1
  have hq_mem : q ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m k))) N :=
    Finset.mem_piAntidiag.mpr ⟨hq_sum, fun _ _ ↦ Finset.mem_univ _⟩
  have hcoeff := eq_of_sum_exp_mul_eq (Finset.piAntidiag Finset.univ N)
    (a := fun r₀ ↦ ((ecmMeasure N p {r | timeSlice r k = r₀}).toReal : ℂ) *
      charFun ((((ecmMeasure N p)[| {r | timeSlice r k = r₀}]).map
        (fun r ↦ timeSlice r k')).map multinomialToEuclidean) ξ)
    (b := fun r₀ ↦ ((ecmMeasure N p {r | timeSlice r k = r₀}).toReal : ℂ) *
      ∏ l : Fin (m k),
        (∑ l' : Fin (m k'),
          ((condTransitionSimplex p k k' l).weights l' : ℂ) *
            Complex.exp (Complex.I * (ξ l' : ℂ))) ^ r₀ l)
    (fun η ↦ by
      rw [← joint_twoTime_sum_cond N p k k' ξ η, integral_exp_twoTime_ecmMeasure N p hk ξ η,
        joint_twoTime_multinomial_expansion N p k k' ξ η])
    hq_mem
  have htoReal_ne : (ecmMeasure N p {r | timeSlice r k = q}).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hq, measure_ne_top _ _⟩
  have hcast_ne : ((ecmMeasure N p {r | timeSlice r k = q}).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr htoReal_ne
  exact mul_left_cancel₀ hcast_ne hcoeff

/-- Elementary conditional distribution of `timeSlice · k'` given `{r | timeSlice r k = q}` under
`ecmMeasure N p` for `k ≠ k'`: whenever the conditioning event has nonzero probability, the
conditional law is `sumIndepMultinomial p k k' q`. -/
theorem cond_timeSlice_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {q : Fin (m k) → ℕ} (hq : ecmMeasure N p {r | timeSlice r k = q} ≠ 0) :
    ((ecmMeasure N p)[| {r | timeSlice r k = q}]).map (fun r ↦ timeSlice r k') =
      sumIndepMultinomial p k k' q := by
  have hprob : IsProbabilityMeasure ((ecmMeasure N p)[| {r | timeSlice r k = q}]) :=
    cond_isProbabilityMeasure hq
  have : IsProbabilityMeasure
      (((ecmMeasure N p)[| {r | timeSlice r k = q}]).map (fun r ↦ timeSlice r k')) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_timeSlice k').aemeasurable).mpr hprob
  apply eq_of_charFun_multinomialToEuclidean
  ext ξ
  rw [charFun_cond_timeSlice_ecmMeasure hk hq ξ, charFun_sumIndepMultinomial]

/-- Random-variable elementary conditional distribution of `fun ω ↦ timeSlice (Q ω) k'` given
`{ω | timeSlice (Q ω) k = q}` for `k ≠ k'` whenever `P {ω | timeSlice (Q ω) k = q} ≠ 0`. -/
theorem cond_timeSlice_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmMeasure N p) P) {q : Fin (m k) → ℕ}
    (hq : P {ω | timeSlice (Q ω) k = q} ≠ 0) :
    (P[| {ω | timeSlice (Q ω) k = q}]).map (fun ω ↦ timeSlice (Q ω) k') =
      sumIndepMultinomial p k k' q := by
  have hA_meas : MeasurableSet {r : ECMIndex m → ℕ | timeSlice r k = q} :=
    measurable_timeSlice k (MeasurableSet.singleton q)
  have hq_ecm : ecmMeasure N p {r | timeSlice r k = q} ≠ 0 := by
    rwa [← hQ.measure_eq hA_meas]
  rw [← cond_timeSlice_ecmMeasure hk hq_ecm]
  have hQ_cond : AEMeasurable Q (P[| {ω | timeSlice (Q ω) k = q}]) :=
    hQ.aemeasurable.mono_ac cond_absolutelyContinuous
  have hf_cond : AEMeasurable (fun ω ↦ timeSlice (Q ω) k')
      (P[| {ω | timeSlice (Q ω) k = q}]) :=
    (measurable_timeSlice k').comp_aemeasurable hQ_cond
  have hnull : NullMeasurableSet {ω | timeSlice (Q ω) k = q} P :=
    hQ.aemeasurable.nullMeasurableSet_preimage hA_meas
  ext t ht
  rw [Measure.map_apply_of_aemeasurable hf_cond ht,
    Measure.map_apply (measurable_timeSlice k') ht]
  have hcondP : (P[| {ω | timeSlice (Q ω) k = q}]) ((fun ω ↦ timeSlice (Q ω) k') ⁻¹' t) =
      (P {ω | timeSlice (Q ω) k = q})⁻¹ *
        P (((fun ω ↦ timeSlice (Q ω) k') ⁻¹' t) ∩ {ω | timeSlice (Q ω) k = q}) := by
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀' hnull]
  rw [hcondP, cond_apply hA_meas]
  have hB_meas : MeasurableSet {r : ECMIndex m → ℕ | timeSlice r k' ∈ t} :=
    measurable_timeSlice k' ht
  rw [hQ.measure_eq hA_meas, Set.inter_comm]
  congr 1
  exact hQ.measure_eq (p := fun r ↦ timeSlice r k = q ∧ timeSlice r k' ∈ t) (hA_meas.inter hB_meas)

/-- Regular conditional distribution of `timeSlice · k'` given `timeSlice · k` under
`ecmMeasure N p` for `k ≠ k'`. -/
theorem condDistrib_timeSlice_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k') :
    condDistrib (fun r ↦ timeSlice r k') (fun r ↦ timeSlice r k) (ecmMeasure N p) =ᵐ[
      (ecmMeasure N p).map (fun r ↦ timeSlice r k)]
      sumIndepMultinomialKernel p k k' := by
  rw [Filter.EventuallyEq, ae_iff_of_countable]
  intro q hq_map
  have hset : MeasurableSet {r : ECMIndex m → ℕ | timeSlice r k = q} :=
    measurable_timeSlice k (MeasurableSet.singleton q)
  have hq : ecmMeasure N p {r | timeSlice r k = q} ≠ 0 := by
    rwa [Measure.map_apply (measurable_timeSlice k) (MeasurableSet.singleton q)] at hq_map
  rw [sumIndepMultinomialKernel_apply, ← cond_timeSlice_ecmMeasure hk hq]
  ext s hs
  rw [condDistrib_apply_of_ne_zero (measurable_timeSlice k) (measurable_timeSlice k') q hq_map s,
    Measure.map_apply (measurable_timeSlice k') hs,
    cond_apply hset,
    Measure.map_apply (measurable_timeSlice k) (MeasurableSet.singleton q),
    Measure.map_apply ((measurable_timeSlice k).prodMk (measurable_timeSlice k'))
      ((MeasurableSet.singleton q).prod hs)]
  rfl

/-- Regular conditional distribution of `fun ω ↦ timeSlice (Q ω) k'` given
`fun ω ↦ timeSlice (Q ω) k` for any random arrangement `Q` with law `ecmMeasure N p` and distinct
times `k ≠ k'`. -/
theorem condDistrib_timeSlice_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P) :
    condDistrib (fun ω ↦ timeSlice (Q ω) k') (fun ω ↦ timeSlice (Q ω) k) P =ᵐ[
      P.map (fun ω ↦ timeSlice (Q ω) k)]
      sumIndepMultinomialKernel p k k' := by
  have hcomp_ecm :=
    (condDistrib_ae_eq_iff_measure_eq_compProd
      (measurable_timeSlice k).aemeasurable (measurable_timeSlice k').aemeasurable
      (sumIndepMultinomialKernel p k k')).mp
      (condDistrib_timeSlice_ecmMeasure N p hk)
  apply condDistrib_ae_eq_of_measure_eq_compProd
    ((measurable_timeSlice k).comp_aemeasurable hQ.aemeasurable)
    ((measurable_timeSlice k').comp_aemeasurable hQ.aemeasurable)
  have hpair : P.map (fun ω ↦ (timeSlice (Q ω) k, timeSlice (Q ω) k')) =
      (ecmMeasure N p).map (fun r ↦ (timeSlice r k, timeSlice r k')) := by
    change P.map ((fun r ↦ (timeSlice r k, timeSlice r k')) ∘ Q) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      ((measurable_timeSlice k).prodMk (measurable_timeSlice k')).aemeasurable
      hQ.aemeasurable, hQ.map_eq]
  have hmarg : P.map (fun ω ↦ timeSlice (Q ω) k) =
      (ecmMeasure N p).map (fun r ↦ timeSlice r k) := by
    change P.map ((fun r ↦ timeSlice r k) ∘ Q) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_timeSlice k).aemeasurable
      hQ.aemeasurable, hQ.map_eq]
  dsimp only [Function.comp_def] at *
  rw [hpair, hmarg, hcomp_ecm]

/-! ### 4. First and Second Moments and Covariance Structure -/

/-- Every real-valued function on `ECMIndex m → ℕ` is integrable under `ecmMeasure N p`. -/
theorem integrable_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (f : (ECMIndex m → ℕ) → E) (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) :
    Integrable f (ecmMeasure N p) := by
  rw [ecmMeasure_eq_map_multinomialMeasure,
    integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
      measurable_pathCountMarginal.aemeasurable]
  exact integrable_multinomialMeasure (f ∘ pathCountMarginal) N p

/-- The Euclidean pushforward of `ecmMeasure N p` has finite second moment. -/
theorem memLp_id_map_multinomialToEuclidean_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) :
    MemLp id 2 ((ecmMeasure N p).map multinomialToEuclidean) := by
  rw [(measurableEmbedding_multinomialToEuclidean (ι := ECMIndex m)).memLp_map_measure_iff]
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
  simpa only [Function.id_comp] using
    integrable_ecmMeasure (fun q ↦ ‖multinomialToEuclidean q‖ ^ 2) N p

/-- Every coordinate `fun q ↦ (q i : ℝ)` belongs to `L²(ecmMeasure N p)`. -/
theorem memLp_eval_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (i : ECMIndex m) :
    MemLp (fun q : ECMIndex m → ℕ ↦ (q i : ℝ)) 2 (ecmMeasure N p) := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).2
  exact integrable_ecmMeasure _ N p

/-- Expectation of component `⟨k, l⟩` under `ecmMeasure N p`. -/
theorem integral_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) (l : Fin (m k)) :
    ∫ q, (q ⟨k, l⟩ : ℝ) ∂ecmMeasure N p = (N : ℝ) * ((oneTimeProb p k).weights l : ℝ) := by
  have h := integral_cast_apply_multinomialMeasure N (oneTimeProb p k) l
  rw [← map_timeSlice_ecmMeasure N p k,
    integral_map (measurable_timeSlice k).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable] at h
  simpa only [timeSlice_apply] using h

/-- Expectation of `Q ω ⟨k, l⟩` for any random arrangement `Q` with law `ecmMeasure N p`. -/
theorem integral_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P) (k : Fin n) (l : Fin (m k)) :
    ∫ ω, (Q ω ⟨k, l⟩ : ℝ) ∂P = (N : ℝ) * ((oneTimeProb p k).weights l : ℝ) := by
  rw [← integral_ecmMeasure N p k l, ← hQ.map_eq,
    integral_map hQ.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

/-- Euclidean mean vector of `(ecmMeasure N p).map multinomialToEuclidean`. -/
theorem integral_id_map_multinomialToEuclidean_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ z, z ∂(ecmMeasure N p).map multinomialToEuclidean =
      (EuclideanSpace.equiv (ECMIndex m) ℝ).symm
        (fun i ↦ (N : ℝ) * ((oneTimeProb p i.1).weights i.2 : ℝ)) := by
  have hmem := memLp_id_map_multinomialToEuclidean_ecmMeasure N p
  have hint : Integrable (fun z : EuclideanSpace ℝ (ECMIndex m) ↦ z)
      ((ecmMeasure N p).map multinomialToEuclidean) :=
    (hmem.integrable one_le_two).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  ext ⟨k, l⟩
  rw [eval_integral_piLp (fun j ↦ hint.eval_piLp j) ⟨k, l⟩,
    integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]
  simp [integral_ecmMeasure]

/-- Coordinate expectation of `sumIndepMultinomial p k k' q` at category `l' : Fin (m k')`. -/
theorem integral_sumIndepMultinomial {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (q : Fin (m k) → ℕ) (l' : Fin (m k')) :
    ∫ r, (r l' : ℝ) ∂sumIndepMultinomial p k k' q =
      ∑ l : Fin (m k), (q l : ℝ) * ((condTransitionSimplex p k k' l).weights l' : ℝ) := by
  let μ : Fin (m k) → Measure (Fin (m k') → ℕ) :=
    fun l ↦ multinomialMeasure (q l) (condTransitionSimplex p k k' l)
  have (l : Fin (m k)) : IsProbabilityMeasure (μ l) := isProbabilityMeasure_multinomialMeasure _ _
  have hsum_meas : Measurable (fun z : Fin (m k) → Fin (m k') → ℕ ↦ ∑ l : Fin (m k), z l) :=
    Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l
  rw [sumIndepMultinomial_def,
    integral_map hsum_meas.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp only [Finset.sum_apply, Nat.cast_sum]
  have hint : ∀ l : Fin (m k), Integrable (fun z : Fin (m k) → Fin (m k') → ℕ ↦ (z l l' : ℝ))
      (Measure.pi μ) := by
    intro l
    have hm1 := memLp_one_iff_integrable.mpr
      (integrable_multinomialMeasure (fun v : Fin (m k') → ℕ ↦ (v l' : ℝ)) (q l)
        (condTransitionSimplex p k k' l))
    exact memLp_one_iff_integrable.mp (hm1.comp_measurePreserving (measurePreserving_eval μ l))
  rw [integral_finsetSum _ fun l _ ↦ hint l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmp : (Measure.pi μ).map (fun z ↦ z l) = μ l := (measurePreserving_eval μ l).map_eq
  rw [← integral_cast_apply_multinomialMeasure (q l) (condTransitionSimplex p k k' l) l']
  change _ = ∫ v, (v l' : ℝ) ∂μ l
  rw [← hmp, integral_map (measurable_pi_apply l).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

/-- Same-time covariance between categories `l` and `l'` at time `k` under `ecmMeasure N p`. -/
theorem covariance_ecmMeasure_same_time {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) (l l' : Fin (m k)) :
    cov[fun q ↦ (q ⟨k, l⟩ : ℝ), fun q ↦ (q ⟨k, l'⟩ : ℝ); ecmMeasure N p] =
      (N : ℝ) * ((if l = l' then ((oneTimeProb p k).weights l : ℝ) else 0) -
        ((oneTimeProb p k).weights l : ℝ) * ((oneTimeProb p k).weights l' : ℝ)) := by
  have h := covariance_cast_apply_multinomialMeasure N (oneTimeProb p k) l l'
  rw [← map_timeSlice_ecmMeasure N p k,
    covariance_map (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable
      (measurable_timeSlice k).aemeasurable] at h
  simp only [Function.comp_def, timeSlice_apply] at h
  convert h

/-- Non-centered same-time second moment `∫ q, q ⟨k, l⟩ * q ⟨k, l'⟩ ∂ecmMeasure N p`. -/
theorem integral_mul_ecmMeasure_same_time {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) (l l' : Fin (m k)) :
    ∫ q, (q ⟨k, l⟩ : ℝ) * (q ⟨k, l'⟩ : ℝ) ∂ecmMeasure N p =
      (if l = l' then (N : ℝ) * ((oneTimeProb p k).weights l : ℝ) else 0) +
        (N : ℝ) * ((N : ℝ) - 1) *
          ((oneTimeProb p k).weights l : ℝ) * ((oneTimeProb p k).weights l' : ℝ) := by
  have hcov := covariance_ecmMeasure_same_time N p k l l'
  rw [covariance_eq_sub (memLp_eval_ecmMeasure N p ⟨k, l⟩)
      (memLp_eval_ecmMeasure N p ⟨k, l'⟩),
    integral_ecmMeasure, integral_ecmMeasure] at hcov
  change (∫ q, (q ⟨k, l⟩ : ℝ) * (q ⟨k, l'⟩ : ℝ) ∂ecmMeasure N p) - _ = _ at hcov
  have heq : ∫ q, (q ⟨k, l⟩ : ℝ) * (q ⟨k, l'⟩ : ℝ) ∂ecmMeasure N p =
      (N : ℝ) * ((if l = l' then ((oneTimeProb p k).weights l : ℝ) else 0) -
        ((oneTimeProb p k).weights l : ℝ) * ((oneTimeProb p k).weights l' : ℝ)) +
      ((N : ℝ) * ((oneTimeProb p k).weights l : ℝ)) *
        ((N : ℝ) * ((oneTimeProb p k).weights l' : ℝ)) :=
    sub_eq_iff_eq_add.mp hcov
  rw [heq]
  split_ifs <;> ring

/-- Random-variable version of the non-centered same-time second moment of an ECM arrangement. -/
theorem integral_mul_of_hasLaw_ecmMeasure_same_time {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P)
    (k : Fin n) (l l' : Fin (m k)) :
    ∫ ω, (Q ω ⟨k, l⟩ : ℝ) * (Q ω ⟨k, l'⟩ : ℝ) ∂P =
      (if l = l' then (N : ℝ) * ((oneTimeProb p k).weights l : ℝ) else 0) +
        (N : ℝ) * ((N : ℝ) - 1) *
          ((oneTimeProb p k).weights l : ℝ) * ((oneTimeProb p k).weights l' : ℝ) := by
  rw [← integral_mul_ecmMeasure_same_time N p k l l', ← hQ.map_eq,
    integral_map hQ.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

private theorem condExp_timeSlice_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k') (l' : Fin (m k')) :
    (ecmMeasure N p)[fun r ↦ (r ⟨k', l'⟩ : ℝ) |
        MeasurableSpace.comap (fun r ↦ timeSlice r k) MeasurableSpace.pi] =ᵐ[ecmMeasure N p]
      fun r ↦ ∑ l'' : Fin (m k),
        (r ⟨k, l''⟩ : ℝ) * ((condTransitionSimplex p k k' l'').weights l' : ℝ) := by
  let μ := ecmMeasure N p
  have hce := condExp_ae_eq_integral_condDistrib (μ := μ)
    (X := fun r ↦ timeSlice r k) (Y := fun r ↦ timeSlice r k')
    (f := fun v : Fin (m k') → ℕ ↦ (v l' : ℝ))
    (measurable_timeSlice k) (measurable_timeSlice k').aemeasurable
    (measurable_of_countable _).stronglyMeasurable
    (integrable_ecmMeasure (fun r ↦ (timeSlice r k' l' : ℝ)) N p)
  have hae_kernel :
      ∀ᵐ r ∂μ, condDistrib (fun r ↦ timeSlice r k') (fun r ↦ timeSlice r k) μ (timeSlice r k) =
        sumIndepMultinomial p k k' (timeSlice r k) := by
    have hcd := condDistrib_timeSlice_ecmMeasure N p hk
    rw [Filter.EventuallyEq,
      ae_map_iff (measurable_timeSlice k).aemeasurable MeasurableSet.of_discrete] at hcd
    simpa only [sumIndepMultinomialKernel_apply] using hcd
  filter_upwards [hce, hae_kernel] with r hr₁ hr₂
  simpa only [timeSlice_apply, hr₂, integral_sumIndepMultinomial] using hr₁

/-- Non-centered cross-time second moment `∫ q, q ⟨k, l⟩ * q ⟨k', l'⟩ ∂ecmMeasure N p` for
distinct times `k ≠ k'`. -/
theorem integral_mul_ecmMeasure_diff_time {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) :
    ∫ q, (q ⟨k, l⟩ : ℝ) * (q ⟨k', l'⟩ : ℝ) ∂ecmMeasure N p =
      (N : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) +
        (N : ℝ) * ((N : ℝ) - 1) *
          ((oneTimeProb p k).weights l : ℝ) * ((oneTimeProb p k').weights l' : ℝ) := by
  let μ := ecmMeasure N p
  let m_k : MeasurableSpace (ECMIndex m → ℕ) :=
    MeasurableSpace.comap (fun r ↦ timeSlice r k) MeasurableSpace.pi
  have hm_le : m_k ≤ MeasurableSpace.pi := (measurable_timeSlice k).comap_le
  have : IsFiniteMeasure (μ.trim hm_le) := isFiniteMeasure_trim hm_le
  let f : (ECMIndex m → ℕ) → ℝ := fun r ↦ (r ⟨k, l⟩ : ℝ)
  let g : (ECMIndex m → ℕ) → ℝ := fun r ↦ (r ⟨k', l'⟩ : ℝ)
  have hf_sm : StronglyMeasurable[m_k] f := by
    have hcomp : f = (fun v : Fin (m k) → ℕ ↦ (v l : ℝ)) ∘ (fun r ↦ timeSlice r k) := by
      funext r
      simp [f]
    rw [hcomp]
    exact (measurable_of_countable _).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := m_k) hf_sm
    (integrable_ecmMeasure (fun r ↦ f r * g r) N p) (integrable_ecmMeasure g N p)
  have hstep1 : ∫ r, f r * g r ∂μ =
      ∫ r, f r * (∑ l'' : Fin (m k),
        (r ⟨k, l''⟩ : ℝ) * ((condTransitionSimplex p k k' l'').weights l' : ℝ)) ∂μ := by
    change ∫ r, (f * g) r ∂μ = _
    rw [← integral_condExp hm_le]
    refine integral_congr_ae ?_
    filter_upwards [hpull, condExp_timeSlice_ecmMeasure N p hk l'] with r hr₁ hr₂
    simp only [Pi.mul_apply] at hr₁ ⊢
    rw [hr₁, hr₂]
  change ∫ r, f r * g r ∂μ = _
  rw [hstep1]
  simp only [f, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun l'' _ ↦ integrable_ecmMeasure _ N p]
  simp_rw [integral_mul_const, integral_mul_ecmMeasure_same_time, add_mul]
  rw [Finset.sum_add_distrib]
  have hsum1 :
      (∑ l'' : Fin (m k),
          (if l = l'' then (N : ℝ) * ((oneTimeProb p k).weights l : ℝ) else 0) *
            ((condTransitionSimplex p k k' l'').weights l' : ℝ)) =
        (N : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) := by
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte]
      have hmul := congr_arg NNReal.toReal
        (condTransitionSimplex_weights_mul_oneTimeProb p k k' l l')
      push_cast at hmul
      calc
        (N : ℝ) * ((oneTimeProb p k).weights l : ℝ) *
            ((condTransitionSimplex p k k' l).weights l' : ℝ)
          = (N : ℝ) * (((condTransitionSimplex p k k' l).weights l' : ℝ) *
              ((oneTimeProb p k).weights l : ℝ)) := by ring
        _ = (N : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) := by rw [hmul]
    · intro l'' _ hl''
      simp [hl''.symm]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  have hsum2 :
      (∑ l'' : Fin (m k),
          (N : ℝ) * ((N : ℝ) - 1) * ((oneTimeProb p k).weights l : ℝ) *
            ((oneTimeProb p k).weights l'' : ℝ) *
            ((condTransitionSimplex p k k' l'').weights l' : ℝ)) =
        (N : ℝ) * ((N : ℝ) - 1) *
          ((oneTimeProb p k).weights l : ℝ) * ((oneTimeProb p k').weights l' : ℝ) := by
    have hterm : ∀ l'' : Fin (m k),
        (N : ℝ) * ((N : ℝ) - 1) * ((oneTimeProb p k).weights l : ℝ) *
            ((oneTimeProb p k).weights l'' : ℝ) *
            ((condTransitionSimplex p k k' l'').weights l' : ℝ) =
          (N : ℝ) * ((N : ℝ) - 1) * ((oneTimeProb p k).weights l : ℝ) *
            ((twoTimeProb p k k').weights (l'', l') : ℝ) := by
      intro l''
      have hmul := congr_arg NNReal.toReal
        (condTransitionSimplex_weights_mul_oneTimeProb p k k' l'' l')
      push_cast at hmul
      calc
        (N : ℝ) * ((N : ℝ) - 1) * ((oneTimeProb p k).weights l : ℝ) *
            ((oneTimeProb p k).weights l'' : ℝ) *
            ((condTransitionSimplex p k k' l'').weights l' : ℝ)
          = (N : ℝ) * ((N : ℝ) - 1) * ((oneTimeProb p k).weights l : ℝ) *
              (((condTransitionSimplex p k k' l'').weights l' : ℝ) *
                ((oneTimeProb p k).weights l'' : ℝ)) := by ring
        _ = (N : ℝ) * ((N : ℝ) - 1) * ((oneTimeProb p k).weights l : ℝ) *
              ((twoTimeProb p k k').weights (l'', l') : ℝ) := by rw [hmul]
    simp_rw [hterm, ← Finset.mul_sum]
    have hmarg := congr_arg NNReal.toReal (sum_fst_twoTimeProb_weights p k k' l')
    push_cast at hmarg
    rw [hmarg]
  rw [hsum1, hsum2]

/-- Random-variable version of the non-centered cross-time second moment for `k ≠ k'`. -/
theorem integral_mul_of_hasLaw_ecmMeasure_diff_time {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmMeasure N p) P) (l : Fin (m k)) (l' : Fin (m k')) :
    ∫ ω, (Q ω ⟨k, l⟩ : ℝ) * (Q ω ⟨k', l'⟩ : ℝ) ∂P =
      (N : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) +
        (N : ℝ) * ((N : ℝ) - 1) *
          ((oneTimeProb p k).weights l : ℝ) * ((oneTimeProb p k').weights l' : ℝ) := by
  rw [← integral_mul_ecmMeasure_diff_time N p hk l l', ← hQ.map_eq,
    integral_map hQ.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

/-- Cross-time covariance between categories `l` at time `k` and `l'` at time `k'` under
`ecmMeasure N p` for `k ≠ k'`. -/
theorem covariance_ecmMeasure_diff_time {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) :
    cov[fun q ↦ (q ⟨k, l⟩ : ℝ), fun q ↦ (q ⟨k', l'⟩ : ℝ); ecmMeasure N p] =
      (N : ℝ) * (((twoTimeProb p k k').weights (l, l') : ℝ) -
        ((oneTimeProb p k).weights l : ℝ) * ((oneTimeProb p k').weights l' : ℝ)) := by
  rw [covariance_eq_sub (memLp_eval_ecmMeasure N p ⟨k, l⟩)
      (memLp_eval_ecmMeasure N p ⟨k', l'⟩),
    integral_ecmMeasure, integral_ecmMeasure]
  change (∫ q, (q ⟨k, l⟩ : ℝ) * (q ⟨k', l'⟩ : ℝ) ∂ecmMeasure N p) - _ = _
  rw [integral_mul_ecmMeasure_diff_time N p hk l l']
  ring

/-- Unified covariance formula between arbitrary indices `i, j : ECMIndex m` under
`ecmMeasure N p`, covering both equal-time (`i.1 = j.1`) and distinct-time (`i.1 ≠ j.1`) pairs. -/
theorem covariance_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (i j : ECMIndex m) :
    cov[fun q ↦ (q i : ℝ), fun q ↦ (q j : ℝ); ecmMeasure N p] =
      if i.1 = j.1 then
        (N : ℝ) * ((if i.2.1 = j.2.1 then ((oneTimeProb p i.1).weights i.2 : ℝ) else 0) -
          ((oneTimeProb p i.1).weights i.2 : ℝ) * ((oneTimeProb p j.1).weights j.2 : ℝ))
      else
        (N : ℝ) * (((twoTimeProb p i.1 j.1).weights (i.2, j.2) : ℝ) -
          ((oneTimeProb p i.1).weights i.2 : ℝ) * ((oneTimeProb p j.1).weights j.2 : ℝ)) := by
  rcases i with ⟨k, l⟩
  rcases j with ⟨k', l'⟩
  by_cases hk : k = k'
  · subst hk
    simp only [↓reduceIte, Fin.val_inj, covariance_ecmMeasure_same_time]
  · simp only [hk, ↓reduceIte, covariance_ecmMeasure_diff_time N p hk l l']

/-- Unified covariance formula for any random arrangement `Q` with law `ecmMeasure N p`. -/
theorem covariance_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    {N : ℕ} {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P) (i j : ECMIndex m) :
    cov[fun ω ↦ (Q ω i : ℝ), fun ω ↦ (Q ω j : ℝ); P] =
      if i.1 = j.1 then
        (N : ℝ) * ((if i.2.1 = j.2.1 then ((oneTimeProb p i.1).weights i.2 : ℝ) else 0) -
          ((oneTimeProb p i.1).weights i.2 : ℝ) * ((oneTimeProb p j.1).weights j.2 : ℝ))
      else
        (N : ℝ) * (((twoTimeProb p i.1 j.1).weights (i.2, j.2) : ℝ) -
          ((oneTimeProb p i.1).weights i.2 : ℝ) * ((oneTimeProb p j.1).weights j.2 : ℝ)) := by
  rw [← covariance_ecmMeasure N p i j, ← hQ.map_eq,
    covariance_map (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable hQ.aemeasurable]
  rfl

/-- Explicit `(i, j)` entry of the covariance matrix of
`(ecmMeasure N p).map multinomialToEuclidean`. -/
theorem covMatrix_map_ecmMeasure_apply {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) (i j : ECMIndex m) :
    TauCeti.covMatrix ((ecmMeasure N p).map multinomialToEuclidean) i j =
      if i.1 = j.1 then
        (N : ℝ) * ((if i.2.1 = j.2.1 then ((oneTimeProb p i.1).weights i.2 : ℝ) else 0) -
          ((oneTimeProb p i.1).weights i.2 : ℝ) * ((oneTimeProb p j.1).weights j.2 : ℝ))
      else
        (N : ℝ) * (((twoTimeProb p i.1 j.1).weights (i.2, j.2) : ℝ) -
          ((oneTimeProb p i.1).weights i.2 : ℝ) * ((oneTimeProb p j.1).weights j.2 : ℝ)) := by
  rw [TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) measurable_multinomialToEuclidean.aemeasurable]
  simpa only [Function.comp_def, multinomialToEuclidean_apply] using covariance_ecmMeasure N p i j

/-- Linear scaling in sample size `N` of the Euclidean covariance matrix of `ecmMeasure N p`. -/
theorem covMatrix_map_ecmMeasure {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) :
    TauCeti.covMatrix ((ecmMeasure N p).map multinomialToEuclidean) =
      (N : ℝ) • TauCeti.covMatrix ((ecmMeasure 1 p).map multinomialToEuclidean) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, covMatrix_map_ecmMeasure_apply, Nat.cast_one, one_mul]
  split_ifs <;> ring

end Papers.arxiv_2505_20151

end

end
