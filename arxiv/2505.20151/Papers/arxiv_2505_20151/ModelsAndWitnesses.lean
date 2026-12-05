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

public import PaperLib.Probability.Distributions.BivariateBinomial
public import PaperLib.Probability.Distributions.BivariatePoisson
public import Papers.arxiv_2505_20151.ECMPoisson
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Model Comparisons, Perspectives, and Intended-Domain Non-Vacuity Witnesses

This module formalizes Sections 6 and 7 of `arXiv:2505.20151v1`: product-path independence and
space-time Poisson point process comparison (`Sec:PointProcesses`, `Eq:FullPathIndependent`),
inhomogeneous finite-state Markov path factorization (`Sec:MarkovCounts`, `Eq:PathProbMarkov`),
Bayes posterior population size given observed ECM counts (`Sec:Perspectives`, `Eq:NConditionalQ`),
and a three-step intended-domain non-vacuity witness.

## Main declarations

* `Papers.arxiv_2505_20151.IsProductPathProb`,
  `Papers.arxiv_2505_20151.map_timeSlice_pi_ecmMeasure_of_isProductPathProb`,
  `Papers.arxiv_2505_20151.iIndepFun_timeSlice_of_isProductPathProb`,
  `Papers.arxiv_2505_20151.ecmPoissonMeasure_eq_pi_of_one`,
  `Papers.arxiv_2505_20151.iIndepFun_ecmPoissonMeasure_of_one`,
  `Papers.arxiv_2505_20151.pUnifTwoByTwo`,
  `Papers.arxiv_2505_20151.isProductPathProb_pUnifTwoByTwo`,
  `Papers.arxiv_2505_20151.covariance_ecmPoisson_pUnifTwoByTwo_ne_zero`,
  `Papers.arxiv_2505_20151.not_indepFun_ecmPoisson_pUnifTwoByTwo`.
* `Papers.arxiv_2505_20151.markovPathSimplex`,
  `Papers.arxiv_2505_20151.oneTimeProb_markovPathSimplex_zero`,
  `Papers.arxiv_2505_20151.twoTimeProb_markovPathSimplex_succ`,
  `Papers.arxiv_2505_20151.condTransitionSimplex_markovPathSimplex`.
* `Papers.arxiv_2505_20151.ecmPoissonJointMeasure`,
  `Papers.arxiv_2505_20151.posteriorPopulationSize`,
  `Papers.arxiv_2505_20151.cond_fst_ecmPoissonJointMeasure`,
  `Papers.arxiv_2505_20151.ecmPoissonJointMeasure_cond_snd_real`.
* `Papers.arxiv_2505_20151.witnessPathSimplex`,
  `Papers.arxiv_2505_20151.ecmIntendedDomainWitness`.

## Source correspondence

* `arXiv:2505.20151v1`, Sections 6–7 (`Sec:PointProcesses`, `Eq:FullPathIndependent`,
  `Sec:MarkovCounts`, `Eq:PathProbMarkov`, `Sec:Perspectives`, `Eq:NConditionalQ`).

## Formalization Notes

* Section 6.1 (`Sec:PointProcesses`, `Eq:FullPathIndependent`, `arXiv:2505.20151v1` lines 888–894)
  states that independent Poisson counts across all time-category indices arise under
  `ecmPoissonMeasure` when `p_w = ∏_k p_{w_k}^{(k)}`. For `n ≥ 2` and `lam > 0`, all time slices
  share the same random total size `N ~ Poisson(lam)`, giving cross-time covariance
  `lam * p_l^{(k)} * p_{l'}^{(k')} > 0` on positive marginals (`pUnifTwoByTwo`,
  `covariance_ecmPoisson_pUnifTwoByTwo_ne_zero`, `not_indepFun_ecmPoisson_pUnifTwoByTwo`). Full
  component independence holds at `n = 1` (`iIndepFun_ecmPoissonMeasure_of_one`), while for fixed
  `N` product path probabilities yield cross-time independence of the multinomial time slices
  (`map_timeSlice_pi_ecmMeasure_of_isProductPathProb`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_20151

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Product-Path Independence and Space-Time Poisson Comparison (Section 6.1) -/

/-- A full-path probability simplex `p` has product path probabilities if every path weight factors
as the product of its one-time marginal weights. -/
def IsProductPathProb {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) : Prop :=
  ∀ w : FullPath m, p.weights w = ∏ k : Fin n, (oneTimeProb p k).weights (w k)

@[simp]
theorem isProductPathProb_iff {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    IsProductPathProb p ↔
      ∀ w : FullPath m, p.weights w = ∏ k : Fin n, (oneTimeProb p k).weights (w k) := Iff.rfl

/-- Under `IsProductPathProb p`, the `n` one-time count vectors `(fun k ↦ timeSlice q k)` of
`ecmMeasure N p` are mutually independent multinomial vectors. -/
theorem map_timeSlice_pi_ecmMeasure_of_isProductPathProb {n : ℕ} {m : Fin n → ℕ}
    (N : ℕ) {p : StdSimplex ℝ≥0 (FullPath m)} (hp : IsProductPathProb p) :
    (ecmMeasure N p).map (fun q k ↦ timeSlice q k) =
      Measure.pi (fun k : Fin n ↦ multinomialMeasure N (oneTimeProb p k)) := by
  let ν : Measure ((k : Fin n) → Fin (m k) → ℕ) :=
    Measure.pi (fun k : Fin n ↦ multinomialMeasure N (oneTimeProb p k))
  have (k : Fin n) : IsProbabilityMeasure (multinomialMeasure N (oneTimeProb p k)) :=
    isProbabilityMeasure_multinomialMeasure _ _
  let uncurrySlice : ((k : Fin n) → Fin (m k) → ℕ) → (ECMIndex m → ℕ) := fun z i ↦ z i.1 i.2
  have hmeas_uncurry : Measurable uncurrySlice := measurable_of_countable _
  have hmeas_curry : Measurable (fun q : ECMIndex m → ℕ ↦ fun k ↦ timeSlice q k) :=
    Measurable.of_eval fun k ↦ measurable_timeSlice k
  have : IsProbabilityMeasure (ν.map uncurrySlice) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_uncurry.aemeasurable).mpr inferInstance
  suffices hecm : ecmMeasure N p = ν.map uncurrySlice by
    rw [hecm, Measure.map_map hmeas_curry hmeas_uncurry]
    have hid : ((fun q : ECMIndex m → ℕ ↦ fun k ↦ timeSlice q k) ∘ uncurrySlice) = id := by
      funext z k l; simp [uncurrySlice]
    rw [hid, Measure.map_id]
  apply eq_of_charFun_multinomialToEuclidean; ext ξ
  rw [charFun_ecmMeasure, Measure.map_map measurable_multinomialToEuclidean hmeas_uncurry,
    charFun_apply,
    integral_map (measurable_multinomialToEuclidean.comp hmeas_uncurry).aemeasurable (by fun_prop)]
  let g : (k : Fin n) → (Fin (m k) → ℕ) → ℂ := fun k v ↦
    Complex.exp ((⟪multinomialToEuclidean v,
      WithLp.toLp 2 (fun l : Fin (m k) ↦ ξ ⟨k, l⟩)⟫ : ℂ) * Complex.I)
  have hpoint : ∀ z : (k : Fin n) → Fin (m k) → ℕ,
      Complex.exp ((⟪multinomialToEuclidean (uncurrySlice z), ξ⟫ : ℂ) * Complex.I) =
        ∏ k : Fin n, g k (z k) := fun z ↦ by
    simp only [g, uncurrySlice]; rw [real_inner_comm, inner_multinomialToEuclidean]
    simp only [Fintype.sum_sigma]; push_cast; rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm, inner_multinomialToEuclidean]; push_cast; rfl
  simp_rw [Function.comp_apply, hpoint]
  rw [integral_fintype_prod_eq_prod g]
  have hfactor : ∀ k : Fin n, ∫ v, g k v ∂multinomialMeasure N (oneTimeProb p k) =
      (∑ l : Fin (m k),
        ((oneTimeProb p k).weights l : ℂ) * Complex.exp (Complex.I * (ξ ⟨k, l⟩ : ℂ))) ^ N := by
    intro k
    have hcf := charFun_map_multinomialToEuclidean_multinomialMeasure N (oneTimeProb p k)
      (WithLp.toLp 2 (fun l : Fin (m k) ↦ ξ ⟨k, l⟩))
    rwa [charFun_apply, integral_map measurable_multinomialToEuclidean.aemeasurable
      (by fun_prop)] at hcf
  simp_rw [hfactor]; rw [Finset.prod_pow]; congr 1; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hp w]; push_cast; rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.mul_sum]

/-- Cross-time independence of `timeSlice (Q ω) k` across `k : Fin n` for any fixed-size ECM random
arrangement `Q` under `IsProductPathProb p`. -/
theorem iIndepFun_timeSlice_of_isProductPathProb {n N : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} (hp : IsProductPathProb p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmMeasure N p) P) :
    iIndepFun (fun k ω ↦ timeSlice (Q ω) k) P := by
  have : IsProbabilityMeasure P := hQ.isProbabilityMeasure
  have hmarg : ∀ k : Fin n,
      HasLaw (fun ω ↦ timeSlice (Q ω) k) (multinomialMeasure N (oneTimeProb p k)) P :=
    fun _ ↦ hasLaw_timeSlice_of_hasLaw_ecmMeasure hQ
  have hmeas : Measurable (fun q : ECMIndex m → ℕ ↦ fun k ↦ timeSlice q k) :=
    Measurable.of_eval fun k ↦ measurable_timeSlice k
  exact (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr
    ((HasLaw.mk hmeas.aemeasurable (map_timeSlice_pi_ecmMeasure_of_isProductPathProb N hp)).fun_comp
      hQ)

/-- For `n = 1`, `ecmPoissonMeasure lam p` is the product of independent Poisson laws over
`ECMIndex m`. -/
theorem ecmPoissonMeasure_eq_pi_of_one {m : Fin 1 → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonMeasure lam p =
      Measure.pi (fun i : ECMIndex m ↦ poissonMeasure (lam * (oneTimeProb p i.1).weights i.2)) := by
  apply eq_of_charFun_multinomialToEuclidean; ext ξ
  rw [charFun_ecmPoissonMeasure, charFun_map_multinomialToEuclidean_pi_poissonMeasure]; congr 1
  have hsum_sigma : ∑ i : ECMIndex m,
      ((lam * (oneTimeProb p i.1).weights i.2 : ℝ≥0) : ℂ) *
        (Complex.exp (Complex.I * (ξ i : ℂ)) - 1) =
      ∑ l : Fin (m 0), ((lam * (oneTimeProb p 0).weights l : ℝ≥0) : ℂ) *
        (Complex.exp (Complex.I * (ξ ⟨0, l⟩ : ℂ)) - 1) := by
    rw [Fintype.sum_sigma, Fin.sum_univ_one]
  have hpath : ∑ w : FullPath m,
      (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin 1, (ξ ⟨k, w k⟩ : ℂ)) =
      ∑ l : Fin (m 0),
        ((oneTimeProb p 0).weights l : ℂ) * Complex.exp (Complex.I * (ξ ⟨0, l⟩ : ℂ)) := by
    simp_rw [Fin.sum_univ_one]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : FullPath m ↦ w 0)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [oneTimeProb_weights]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  have htot : ∑ l : Fin (m 0), ((oneTimeProb p 0).weights l : ℂ) = 1 := by
    exact_mod_cast (oneTimeProb p 0).sum_coe_weights
  rw [hsum_sigma, hpath]; push_cast; simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htot, mul_one, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For `n = 1`, all component evaluations `fun q ↦ q i` under `ecmPoissonMeasure lam p` are
mutually independent. -/
theorem iIndepFun_ecmPoissonMeasure_of_one {m : Fin 1 → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    iIndepFun (fun (i : ECMIndex m) (q : ECMIndex m → ℕ) ↦ q i) (ecmPoissonMeasure lam p) := by
  have hmarg : ∀ i : ECMIndex m,
      HasLaw (fun q : ECMIndex m → ℕ ↦ q i)
        (poissonMeasure (lam * (oneTimeProb p i.1).weights i.2)) (ecmPoissonMeasure lam p) :=
    fun ⟨_, l⟩ ↦ hasLaw_component_of_hasLaw_ecmPoissonMeasure l
      (HasLaw.id (μ := ecmPoissonMeasure lam p))
  have hpi : HasLaw (id : (ECMIndex m → ℕ) → ECMIndex m → ℕ)
      (Measure.pi fun i : ECMIndex m ↦ poissonMeasure (lam * (oneTimeProb p i.1).weights i.2))
      (ecmPoissonMeasure lam p) :=
    HasLaw.mk measurable_id.aemeasurable
      (by rw [Measure.map_id, ecmPoissonMeasure_eq_pi_of_one lam p])
  exact (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hpi

private def equivFullPathTwoByTwo : FullPath ![2, 2] ≃ Fin 2 × Fin 2 where
  toFun w := (w 0, w 1)
  invFun x := fun | 0 => x.1 | 1 => x.2
  left_inv w := by ext k; fin_cases k <;> rfl
  right_inv _ := rfl

/-- Uniform full-path probability simplex on `n = 2`, `m = ![2, 2]` with weight `1 / 4` on each of
the four trajectories. -/
def pUnifTwoByTwo : StdSimplex ℝ≥0 (FullPath ![2, 2]) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 4 : ℝ≥0)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), ← equivFullPathTwoByTwo.symm.sum_comp]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [← NNReal.coe_inj]; push_cast; norm_num

@[simp]
theorem pUnifTwoByTwo_weights (w : FullPath ![2, 2]) : pUnifTwoByTwo.weights w = 1 / 4 := (rfl)

private theorem oneTimeProb_pUnifTwoByTwo_weights (k : Fin 2) (l : Fin (![2, 2] k)) :
    (oneTimeProb pUnifTwoByTwo k).weights l = 1 / 2 := by
  rw [oneTimeProb_weights, Finset.sum_filter, ← equivFullPathTwoByTwo.symm.sum_comp]
  fin_cases k <;> fin_cases l <;>
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pUnifTwoByTwo_weights]
      dsimp only [equivFullPathTwoByTwo, Equiv.coe_fn_symm_mk]
      rw [← NNReal.coe_inj]; push_cast; norm_num

private theorem twoTimeProb_pUnifTwoByTwo_zero_one :
    (twoTimeProb pUnifTwoByTwo 0 1).weights (⟨0, by decide⟩, ⟨0, by decide⟩) = 1 / 4 := by
  rw [twoTimeProb_weights, Finset.sum_filter, ← equivFullPathTwoByTwo.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pUnifTwoByTwo_weights]
  dsimp only [equivFullPathTwoByTwo, Equiv.coe_fn_symm_mk]
  rw [← NNReal.coe_inj]; push_cast; norm_num

/-- The uniform `2 × 2` full-path simplex satisfies `IsProductPathProb`. -/
theorem isProductPathProb_pUnifTwoByTwo : IsProductPathProb pUnifTwoByTwo := fun w ↦ by
  rw [pUnifTwoByTwo_weights, Fin.prod_univ_two, oneTimeProb_pUnifTwoByTwo_weights,
    oneTimeProb_pUnifTwoByTwo_weights, ← NNReal.coe_inj]; push_cast; norm_num

/-- Under `ecmPoissonMeasure 1 pUnifTwoByTwo`, the cross-time covariance between
`q ⟨0, ⟨0, by decide⟩⟩` and `q ⟨1, ⟨0, by decide⟩⟩` equals `1 / 4`. -/
theorem covariance_ecmPoisson_pUnifTwoByTwo :
    cov[fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩ : ℝ), fun q ↦ (q ⟨1, ⟨0, by decide⟩⟩ : ℝ);
      ecmPoissonMeasure 1 pUnifTwoByTwo] = 1 / 4 := by
  rw [covariance_ecmPoissonMeasure_diff_time 1 pUnifTwoByTwo (by decide : (0 : Fin 2) ≠ 1)
    ⟨0, by decide⟩ ⟨0, by decide⟩, twoTimeProb_pUnifTwoByTwo_zero_one]
  push_cast; norm_num

/-- Under `ecmPoissonMeasure 1 pUnifTwoByTwo`, the cross-time covariance between
`q ⟨0, ⟨0, by decide⟩⟩` and `q ⟨1, ⟨0, by decide⟩⟩` is nonzero (`1 / 4 ≠ 0`). -/
theorem covariance_ecmPoisson_pUnifTwoByTwo_ne_zero :
    cov[fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩ : ℝ), fun q ↦ (q ⟨1, ⟨0, by decide⟩⟩ : ℝ);
      ecmPoissonMeasure 1 pUnifTwoByTwo] ≠ 0 := by
  rw [covariance_ecmPoisson_pUnifTwoByTwo]; norm_num

/-- Despite `IsProductPathProb pUnifTwoByTwo`, `q ⟨0, ⟨0, by decide⟩⟩` and `q ⟨1, ⟨0, by decide⟩⟩`
are not independent under `ecmPoissonMeasure 1 pUnifTwoByTwo`. -/
theorem not_indepFun_ecmPoisson_pUnifTwoByTwo :
    ¬ IndepFun (fun q ↦ q ⟨0, ⟨0, by decide⟩⟩) (fun q ↦ q ⟨1, ⟨0, by decide⟩⟩)
        (ecmPoissonMeasure 1 pUnifTwoByTwo) := fun hind ↦
  covariance_ecmPoisson_pUnifTwoByTwo_ne_zero
    ((hind.comp (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurable_of_countable (Nat.cast : ℕ → ℝ))).covariance_eq_zero
      (memLp_eval_ecmPoissonMeasure 1 pUnifTwoByTwo ⟨0, ⟨0, by decide⟩⟩)
      (memLp_eval_ecmPoissonMeasure 1 pUnifTwoByTwo ⟨1, ⟨0, by decide⟩⟩))

/-! ### 2. Markov Path Factorization (Section 6.2) -/

section Markov

private def markovPrefixWeight {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (p₀ : StdSimplex ℝ≥0 (Fin (m ⟨0, hn⟩)))
    (K : (k : Fin (n - 1)) → Fin (m ⟨k.1, by omega⟩) →
      StdSimplex ℝ≥0 (Fin (m ⟨k.1 + 1, by omega⟩)))
    (d : ℕ) (hd : d < n) (u : (j : Fin (d + 1)) → Fin (m ⟨j.1, by omega⟩)) : ℝ≥0 :=
  p₀.weights (u ⟨0, by omega⟩) *
    ∏ j : Fin d, (K ⟨j.1, by omega⟩ (u ⟨j.1, by omega⟩)).weights (u ⟨j.1 + 1, by omega⟩)

private theorem sum_markovPrefixWeight_step {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (p₀ : StdSimplex ℝ≥0 (Fin (m ⟨0, hn⟩)))
    (K : (k : Fin (n - 1)) → Fin (m ⟨k.1, by omega⟩) →
      StdSimplex ℝ≥0 (Fin (m ⟨k.1 + 1, by omega⟩)))
    (d : ℕ) (hd1 : d + 1 < n) (u : (j : Fin (d + 1)) → Fin (m ⟨j.1, by omega⟩)) :
    (∑ v : (j : Fin (d + 2)) → Fin (m ⟨j.1, by omega⟩) with
        ∀ j : Fin (d + 1), v ⟨j.1, by omega⟩ = u j,
      markovPrefixWeight hn p₀ K (d + 1) hd1 v) =
      markovPrefixWeight hn p₀ K d (by omega) u := by
  let extPath : Fin (m ⟨d + 1, hd1⟩) → ((j : Fin (d + 2)) → Fin (m ⟨j.1, by omega⟩)) :=
    fun l j ↦ if hj : j.1 < d + 1 then u ⟨j.1, hj⟩ else Fin.cast (by congr 2; omega) l
  have hext_init : ∀ l (j : Fin (d + 1)), extPath l ⟨j.1, by omega⟩ = u j := fun _ j ↦
    dite_eq_left j.isLt
  have hext_last : ∀ l, extPath l ⟨d + 1, by omega⟩ = l := fun l ↦ by simp [extPath]
  symm
  calc markovPrefixWeight hn p₀ K d (by omega) u
      = markovPrefixWeight hn p₀ K d (by omega) u *
          ∑ l : Fin (m ⟨d + 1, hd1⟩), (K ⟨d, by omega⟩ (u ⟨d, by omega⟩)).weights l := by
          rw [(K ⟨d, by omega⟩ (u ⟨d, by omega⟩)).total_of_fintype, mul_one]
    _ = ∑ l : Fin (m ⟨d + 1, hd1⟩), markovPrefixWeight hn p₀ K (d + 1) hd1 (extPath l) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [markovPrefixWeight, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
          rw [hext_init l ⟨0, by omega⟩, hext_init l ⟨d, by omega⟩, hext_last l, mul_assoc]
          congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hext_init l ⟨j.1, by omega⟩, hext_init l ⟨j.1 + 1, by omega⟩]
    _ = _ := Finset.sum_bij (fun l _ ↦ extPath l)
          (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_init l⟩)
          (fun _ _ _ _ hEq ↦ by simpa [hext_last] using congr_fun hEq ⟨d + 1, by omega⟩)
          (fun v hv ↦ ⟨v ⟨d + 1, by omega⟩, Finset.mem_univ _, funext fun j ↦ by
            by_cases hj : j.1 < d + 1
            · exact (hext_init _ ⟨j.1, hj⟩).trans ((Finset.mem_filter.mp hv).2 ⟨j.1, hj⟩).symm
            · rw [show j = ⟨d + 1, by omega⟩ by ext; simp only; omega, hext_last]⟩)
          (fun _ _ ↦ rfl)

private theorem sum_fullPath_eq_markovPrefixWeight {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (p₀ : StdSimplex ℝ≥0 (Fin (m ⟨0, hn⟩)))
    (K : (k : Fin (n - 1)) → Fin (m ⟨k.1, by omega⟩) →
      StdSimplex ℝ≥0 (Fin (m ⟨k.1 + 1, by omega⟩))) :
    ∀ s d (hd : d < n) (_hs : d + s = n - 1)
      (u : (j : Fin (d + 1)) → Fin (m ⟨j.1, by omega⟩)),
      (∑ w : FullPath m with ∀ j : Fin (d + 1), w ⟨j.1, by omega⟩ = u j,
        p₀.weights (w ⟨0, hn⟩) *
          ∏ k : Fin (n - 1), (K k (w ⟨k.1, by omega⟩)).weights (w ⟨k.1 + 1, by omega⟩)) =
        markovPrefixWeight hn p₀ K d hd u
  | 0, d, hd, hs, u => by
      let w₀ : FullPath m := fun k ↦ u ⟨k.1, by omega⟩
      have hfilter : (Finset.univ.filter fun w : FullPath m ↦
          ∀ j : Fin (d + 1), w ⟨j.1, by omega⟩ = u j) = {w₀} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw ↦ funext fun k ↦ hw ⟨k.1, by omega⟩, fun h j ↦ h ▸ rfl⟩
      rw [hfilter, Finset.sum_singleton]; simp only [markovPrefixWeight, w₀]; congr 1
      have hd_eq : d = n - 1 := by omega
      subst hd_eq; rfl
  | s + 1, d, hd, hs, u => by
      classical
      have hd1 : d + 1 < n := by omega
      let proj : FullPath m → ((j : Fin (d + 2)) → Fin (m ⟨j.1, by omega⟩)) :=
        fun w j ↦ w ⟨j.1, by omega⟩
      let S_u : Finset ((j : Fin (d + 2)) → Fin (m ⟨j.1, by omega⟩)) :=
        Finset.univ.filter fun v ↦ ∀ j : Fin (d + 1), v ⟨j.1, by omega⟩ = u j
      rw [← Finset.sum_fiberwise_of_maps_to (t := S_u) (g := proj)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)]
      have hinner : ∀ v ∈ S_u,
          (∑ w ∈ (Finset.univ.filter fun w : FullPath m ↦
              ∀ j : Fin (d + 1), w ⟨j.1, by omega⟩ = u j) with proj w = v,
            p₀.weights (w ⟨0, hn⟩) *
              ∏ k : Fin (n - 1), (K k (w ⟨k.1, by omega⟩)).weights (w ⟨k.1 + 1, by omega⟩)) =
            markovPrefixWeight hn p₀ K (d + 1) hd1 v := fun v hv ↦ by
        have hset : ((Finset.univ.filter fun w : FullPath m ↦
              ∀ j : Fin (d + 1), w ⟨j.1, by omega⟩ = u j).filter fun w ↦ proj w = v) =
            Finset.univ.filter fun w : FullPath m ↦
              ∀ j : Fin (d + 2), w ⟨j.1, by omega⟩ = v j := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, proj]
          exact ⟨fun ⟨_, hwv⟩ ↦ hwv,
            fun hwv ↦ ⟨fun j ↦ (hwv ⟨j.1, by omega⟩).trans ((Finset.mem_filter.mp hv).2 j), hwv⟩⟩
        rw [hset]; exact sum_fullPath_eq_markovPrefixWeight hn p₀ K s (d + 1) hd1 (by omega) v
      rw [Finset.sum_congr rfl hinner, sum_markovPrefixWeight_step hn p₀ K d hd1 u]

/-- Full-path probability simplex of an inhomogeneous finite-state Markov chain with initial
distribution `p₀` at `⟨0, hn⟩` and step transition simplices `K`. -/
def markovPathSimplex {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (p₀ : StdSimplex ℝ≥0 (Fin (m ⟨0, hn⟩)))
    (K : (k : Fin (n - 1)) → Fin (m ⟨k.1, by omega⟩) →
      StdSimplex ℝ≥0 (Fin (m ⟨k.1 + 1, by omega⟩))) :
    StdSimplex ℝ≥0 (FullPath m) where
  weights := Finsupp.equivFunOnFinite.symm fun w ↦
    p₀.weights (w ⟨0, hn⟩) *
      ∏ k : Fin (n - 1), (K k (w ⟨k.1, by omega⟩)).weights (w ⟨k.1 + 1, by omega⟩)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : FullPath m ↦ w ⟨0, hn⟩)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfiber : ∀ l : Fin (m ⟨0, hn⟩),
        (∑ w : FullPath m with w ⟨0, hn⟩ = l,
          p₀.weights (w ⟨0, hn⟩) *
            ∏ k : Fin (n - 1), (K k (w ⟨k.1, by omega⟩)).weights (w ⟨k.1 + 1, by omega⟩)) =
          p₀.weights l := fun l ↦ by
      let u : (j : Fin 1) → Fin (m ⟨j.1, by omega⟩) := fun j ↦ Fin.cast (by congr 2; omega) l
      have hset : (Finset.univ.filter fun w : FullPath m ↦ w ⟨0, hn⟩ = l) =
          Finset.univ.filter fun w : FullPath m ↦ ∀ j : Fin 1, w ⟨j.1, by omega⟩ = u j := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one, u]; rfl
      rw [hset, sum_fullPath_eq_markovPrefixWeight hn p₀ K (n - 1) 0 hn (by omega) u]
      simp [markovPrefixWeight, u]
    simp_rw [hfiber]; exact p₀.total_of_fintype

@[simp]
theorem markovPathSimplex_weights {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (p₀ : StdSimplex ℝ≥0 (Fin (m ⟨0, hn⟩)))
    (K : (k : Fin (n - 1)) → Fin (m ⟨k.1, by omega⟩) →
      StdSimplex ℝ≥0 (Fin (m ⟨k.1 + 1, by omega⟩))) (w : FullPath m) :
    (markovPathSimplex hn p₀ K).weights w =
      p₀.weights (w ⟨0, hn⟩) *
        ∏ k : Fin (n - 1), (K k (w ⟨k.1, by omega⟩)).weights (w ⟨k.1 + 1, by omega⟩) := (rfl)

/-- The initial one-time marginal of `markovPathSimplex hn p₀ K` at `⟨0, hn⟩` equals `p₀`. -/
@[simp]
theorem oneTimeProb_markovPathSimplex_zero {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (p₀ : StdSimplex ℝ≥0 (Fin (m ⟨0, hn⟩)))
    (K : (k : Fin (n - 1)) → Fin (m ⟨k.1, by omega⟩) →
      StdSimplex ℝ≥0 (Fin (m ⟨k.1 + 1, by omega⟩))) :
    oneTimeProb (markovPathSimplex hn p₀ K) ⟨0, hn⟩ = p₀ := by
  ext l; rw [oneTimeProb_weights]; simp_rw [markovPathSimplex_weights]
  let u : (j : Fin 1) → Fin (m ⟨j.1, by omega⟩) := fun j ↦ Fin.cast (by congr 2; omega) l
  have hset : (Finset.univ.filter fun w : FullPath m ↦ w ⟨0, hn⟩ = l) =
      Finset.univ.filter fun w : FullPath m ↦ ∀ j : Fin 1, w ⟨j.1, by omega⟩ = u j := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one, u]; rfl
  rw [hset, sum_fullPath_eq_markovPrefixWeight hn p₀ K (n - 1) 0 hn (by omega) u]
  simp [markovPrefixWeight, u]

/-- Consecutive two-time marginal probabilities of `markovPathSimplex` factor as one-time marginal
times transition weight `(K k l).weights l'`. -/
theorem twoTimeProb_markovPathSimplex_succ {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (p₀ : StdSimplex ℝ≥0 (Fin (m ⟨0, hn⟩)))
    (K : (k : Fin (n - 1)) → Fin (m ⟨k.1, by omega⟩) →
      StdSimplex ℝ≥0 (Fin (m ⟨k.1 + 1, by omega⟩)))
    (k : Fin (n - 1)) (l : Fin (m ⟨k.1, by omega⟩)) (l' : Fin (m ⟨k.1 + 1, by omega⟩)) :
    (twoTimeProb (markovPathSimplex hn p₀ K) ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩).weights (l, l') =
      (oneTimeProb (markovPathSimplex hn p₀ K) ⟨k.1, by omega⟩).weights l *
        (K k l).weights l' := by
  classical
  let proj_k : FullPath m → ((j : Fin (k.1 + 1)) → Fin (m ⟨j.1, by omega⟩)) :=
    fun w j ↦ w ⟨j.1, by omega⟩
  let S_l : Finset ((j : Fin (k.1 + 1)) → Fin (m ⟨j.1, by omega⟩)) :=
    Finset.univ.filter fun u ↦ u ⟨k.1, by omega⟩ = l
  have hone : (oneTimeProb (markovPathSimplex hn p₀ K) ⟨k.1, by omega⟩).weights l =
      ∑ u ∈ S_l, markovPrefixWeight hn p₀ K k.1 (by omega) u := by
    rw [oneTimeProb_weights]; simp_rw [markovPathSimplex_weights]
    have hmaps1 : ∀ w ∈ (Finset.univ.filter fun w : FullPath m ↦ w ⟨k.1, by omega⟩ = l),
        proj_k w ∈ S_l := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hset : ((Finset.univ.filter fun w : FullPath m ↦ w ⟨k.1, by omega⟩ = l).filter
        fun w ↦ proj_k w = u) =
        Finset.univ.filter fun w : FullPath m ↦ ∀ j : Fin (k.1 + 1), w ⟨j.1, by omega⟩ = u j := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, proj_k]
      exact ⟨fun ⟨_, hwu⟩ ↦ hwu,
        fun hwu ↦ ⟨(hwu ⟨k.1, by omega⟩).trans (Finset.mem_filter.mp hu).2, hwu⟩⟩
    rw [hset]
    exact sum_fullPath_eq_markovPrefixWeight hn p₀ K ((n - 1) - k.1) k.1 (by omega) (by omega) u
  rw [hone, Finset.sum_mul, twoTimeProb_weights]; simp_rw [markovPathSimplex_weights]
  have hmaps2 : ∀ w ∈ (Finset.univ.filter fun w : FullPath m ↦
      w ⟨k.1, by omega⟩ = l ∧ w ⟨k.1 + 1, by omega⟩ = l'), proj_k w ∈ S_l := fun w hw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  let v : (j : Fin (k.1 + 2)) → Fin (m ⟨j.1, by omega⟩) :=
    fun j ↦ if hj : j.1 < k.1 + 1 then u ⟨j.1, hj⟩ else Fin.cast (by congr 2; omega) l'
  have hv_init : ∀ j : Fin (k.1 + 1), v ⟨j.1, by omega⟩ = u j := fun j ↦ dite_eq_left j.isLt
  have hv_last : v ⟨k.1 + 1, by omega⟩ = l' := by simp [v]
  have hset2 : ((Finset.univ.filter fun w : FullPath m ↦
        w ⟨k.1, by omega⟩ = l ∧ w ⟨k.1 + 1, by omega⟩ = l').filter
        fun w ↦ proj_k w = u) =
      Finset.univ.filter fun w : FullPath m ↦ ∀ j : Fin (k.1 + 2), w ⟨j.1, by omega⟩ = v j := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    refine ⟨fun ⟨⟨_, hwl'⟩, hwu⟩ j ↦ ?_, fun hwv ↦ ⟨⟨(hwv ⟨k.1, by omega⟩).trans
      ((hv_init ⟨k.1, by omega⟩).trans (Finset.mem_filter.mp hu).2),
      (hwv ⟨k.1 + 1, by omega⟩).trans hv_last⟩, fun j ↦ (hwv ⟨j.1, by omega⟩).trans (hv_init j)⟩⟩
    by_cases hj : j.1 < k.1 + 1
    · exact (hwu ⟨j.1, hj⟩).trans (hv_init ⟨j.1, hj⟩).symm
    · rw [show j = ⟨k.1 + 1, by omega⟩ by ext; simp only; omega, hv_last]; exact hwl'
  rw [hset2, sum_fullPath_eq_markovPrefixWeight hn p₀ K
    ((n - 1) - (k.1 + 1)) (k.1 + 1) (by omega) (by omega) v]
  simp only [markovPrefixWeight, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  rw [hv_init ⟨0, by omega⟩, (hv_init ⟨k.1, by omega⟩).trans (Finset.mem_filter.mp hu).2, hv_last,
    mul_assoc]
  congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hv_init ⟨j.1, by omega⟩, hv_init ⟨j.1 + 1, by omega⟩]

/-- Whenever category `l` at step `k` has nonzero marginal probability under
`markovPathSimplex hn p₀ K`, the consecutive conditional transition simplex recovers `K k l`. -/
theorem condTransitionSimplex_markovPathSimplex {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (p₀ : StdSimplex ℝ≥0 (Fin (m ⟨0, hn⟩)))
    (K : (k : Fin (n - 1)) → Fin (m ⟨k.1, by omega⟩) →
      StdSimplex ℝ≥0 (Fin (m ⟨k.1 + 1, by omega⟩)))
    (k : Fin (n - 1)) {l : Fin (m ⟨k.1, by omega⟩)}
    (hl : (oneTimeProb (markovPathSimplex hn p₀ K) ⟨k.1, by omega⟩).weights l ≠ 0) :
    condTransitionSimplex (markovPathSimplex hn p₀ K) ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ l =
      K k l := by
  ext l'
  rw [condTransitionSimplex_weights_of_ne_zero hl, condPathProb_def,
    twoTimeProb_markovPathSimplex_succ, mul_div_cancel_left₀ _ hl]

end Markov

/-! ### 3. Posterior Distribution of Population Size `N` Given `Q` (Section 7) -/

/-- Canonical joint measure on `ℕ × (ECMIndex m → ℕ)` coupling `N ~ poissonMeasure lam` with
conditional arrangement counts `Q | N = x ~ ecmMeasure x p`. -/
def ecmPoissonJointMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) : Measure (ℕ × (ECMIndex m → ℕ)) :=
  (poissonMeasure lam).compProd (Kernel.ofFunOfCountable fun x ↦ ecmMeasure x p)

/-- Defining equation for `ecmPoissonJointMeasure`. -/
theorem ecmPoissonJointMeasure_def {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonJointMeasure lam p =
      (poissonMeasure lam).compProd (Kernel.ofFunOfCountable fun x ↦ ecmMeasure x p) := (rfl)

/-- `ecmPoissonJointMeasure lam p` is a probability measure. -/
instance isProbabilityMeasure_ecmPoissonJointMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    IsProbabilityMeasure (ecmPoissonJointMeasure lam p) := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun x ↦ ecmMeasure x p) :=
    ⟨fun x ↦ isProbabilityMeasure_ecmMeasure x p⟩
  rw [ecmPoissonJointMeasure_def]; infer_instance

/-- The first marginal of `ecmPoissonJointMeasure lam p` is `poissonMeasure lam`. -/
@[simp]
theorem fst_ecmPoissonJointMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    (ecmPoissonJointMeasure lam p).fst = poissonMeasure lam := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun x ↦ ecmMeasure x p) :=
    ⟨fun x ↦ isProbabilityMeasure_ecmMeasure x p⟩
  rw [ecmPoissonJointMeasure_def, Measure.fst_compProd]

/-- The second marginal of `ecmPoissonJointMeasure lam p` is `ecmPoissonMeasure lam p`. -/
@[simp]
theorem snd_ecmPoissonJointMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    (ecmPoissonJointMeasure lam p).snd = ecmPoissonMeasure lam p := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun x ↦ ecmMeasure x p) :=
    ⟨fun x ↦ isProbabilityMeasure_ecmMeasure x p⟩
  rw [ecmPoissonJointMeasure_def, Measure.snd_compProd, ecmPoissonMeasure_def]; rfl

/-- Conditioning `ecmPoissonJointMeasure lam p` on `{z | z.1 = x}` yields `ecmMeasure x p`. -/
theorem cond_fst_ecmPoissonJointMeasure {n : ℕ} {m : Fin n → ℕ} {lam : ℝ≥0}
    (p : StdSimplex ℝ≥0 (FullPath m)) {x : ℕ} (hx : poissonMeasure lam {x} ≠ 0) :
    ((ecmPoissonJointMeasure lam p)[| {z | z.1 = x}]).map Prod.snd = ecmMeasure x p := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun c ↦ ecmMeasure c p) :=
    ⟨fun c ↦ isProbabilityMeasure_ecmMeasure c p⟩
  ext E hE
  have hmeas_fst : MeasurableSet {z : ℕ × (ECMIndex m → ℕ) | z.1 = x} :=
    measurable_fst (MeasurableSet.singleton x)
  rw [Measure.map_apply measurable_snd hE, cond_apply hmeas_fst,
    show {z : ℕ × (ECMIndex m → ℕ) | z.1 = x} ∩ Prod.snd ⁻¹' E = {x} ×ˢ E by ext ⟨a, b⟩; simp,
    show {z : ℕ × (ECMIndex m → ℕ) | z.1 = x} = {x} ×ˢ Set.univ by ext ⟨a, b⟩; simp,
    ecmPoissonJointMeasure_def, Measure.compProd_apply_prod (.singleton x) .univ,
    Measure.compProd_apply_prod (.singleton x) hE, lintegral_singleton, lintegral_singleton]
  change (ecmMeasure x p Set.univ * poissonMeasure lam {x})⁻¹ *
      (ecmMeasure x p E * poissonMeasure lam {x}) = ecmMeasure x p E
  rw [measure_univ, one_mul, mul_comm (ecmMeasure x p E), ← mul_assoc,
    ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]

/-- Bayes posterior probability mass of population size `N = x` given count arrangement `Q = q`. -/
def posteriorPopulationSize {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) (x : ℕ) : ℝ :=
  (ecmMeasure x p).real {q} * (poissonMeasure lam).real {x} / (ecmPoissonMeasure lam p).real {q}

/-- Defining equation for `posteriorPopulationSize`. -/
theorem posteriorPopulationSize_def {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) (x : ℕ) :
    posteriorPopulationSize lam p q x =
      (ecmMeasure x p).real {q} * (poissonMeasure lam).real {x} /
        (ecmPoissonMeasure lam p).real {q} := (rfl)

/-- Bayes' rule for `P(N = x | Q = q)` on `ecmPoissonJointMeasure lam p` whenever
`(ecmPoissonMeasure lam p).real {q} ≠ 0`, plus normalization of `posteriorPopulationSize`. -/
theorem ecmPoissonJointMeasure_cond_snd_real {n : ℕ} {m : Fin n → ℕ} {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {q : ECMIndex m → ℕ}
    (hq : (ecmPoissonMeasure lam p).real {q} ≠ 0) (x : ℕ) :
    ((ecmPoissonJointMeasure lam p)[| {z | z.2 = q}]).real {z | z.1 = x} =
        (ecmMeasure x p).real {q} * (poissonMeasure lam).real {x} /
          (ecmPoissonMeasure lam p).real {q} ∧
      ∑' c : ℕ, posteriorPopulationSize lam p q c = 1 := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun c ↦ ecmMeasure c p) :=
    ⟨fun c ↦ isProbabilityMeasure_ecmMeasure c p⟩
  let B : Set (ℕ × (ECMIndex m → ℕ)) := {z | z.2 = q}
  have hB_meas : MeasurableSet B := measurable_snd (MeasurableSet.singleton q)
  have hB_mass : ecmPoissonJointMeasure lam p B = ecmPoissonMeasure lam p {q} := by
    rw [← snd_ecmPoissonJointMeasure lam p, Measure.snd_apply (.singleton q)]; rfl
  have hB_real : (ecmPoissonJointMeasure lam p).real B = (ecmPoissonMeasure lam p).real {q} := by
    simp only [measureReal_def, hB_mass]
  have hformula : ∀ c : ℕ, ((ecmPoissonJointMeasure lam p)[| B]).real {z | z.1 = c} =
      (ecmMeasure c p).real {q} * (poissonMeasure lam).real {c} /
        (ecmPoissonMeasure lam p).real {q} := fun c ↦ by
    apply (eq_div_iff hq).mpr
    have hmul := congr_arg ENNReal.toReal (cond_mul_eq_inter hB_meas
      (μ := ecmPoissonJointMeasure lam p) (t := {z | z.1 = c}))
    rw [ENNReal.toReal_mul] at hmul; simp only [← measureReal_def] at hmul
    rw [← hB_real, hmul, show B ∩ {z | z.1 = c} = {c} ×ˢ {q} by ext ⟨a, b⟩; simp [B, and_comm],
      measureReal_def, ecmPoissonJointMeasure_def,
      Measure.compProd_apply_prod (.singleton c) (.singleton q), lintegral_singleton]
    change (ecmMeasure c p {q} * poissonMeasure lam {c}).toReal = _
    rw [ENNReal.toReal_mul]; rfl
  refine ⟨hformula x, ?_⟩
  have hB_ne : ecmPoissonJointMeasure lam p B ≠ 0 := fun h0 ↦
    hq (by rw [← hB_real, measureReal_def, h0, ENNReal.toReal_zero])
  have hprob_cond : IsProbabilityMeasure ((ecmPoissonJointMeasure lam p)[| B]) :=
    cond_isProbabilityMeasure hB_ne
  let ν : Measure ℕ := ((ecmPoissonJointMeasure lam p)[| B]).map Prod.fst
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hprob_cond
  have hterm : ∀ c : ℕ, posteriorPopulationSize lam p q c = ν.real {c} := fun c ↦ by
    rw [posteriorPopulationSize_def, ← hformula c, measureReal_def, measureReal_def,
      Measure.map_apply measurable_fst (.singleton c)]; rfl
  simp_rw [hterm]
  have hs := hasSum_integral_iUnion (μ := ν) (f := fun _ : ℕ ↦ (1 : ℝ))
    (fun c ↦ MeasurableSet.singleton c) (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne) (by simp)
  rw [show (∑' c : ℕ, ν.real {c}) = ν.real (⋃ c : ℕ, ({c} : Set ℕ)) by
      simpa [Measure.real] using hs.tsum_eq,
    show (⋃ c : ℕ, ({c} : Set ℕ)) = Set.univ by ext c; simp, probReal_univ]

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

private def equivFullPathTwoThreeTwo : FullPath ![2, 3, 2] ≃ Fin 2 × Fin 3 × Fin 2 where
  toFun w := (w 0, w 1, w 2)
  invFun x := fun | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2
  left_inv w := by ext k; fin_cases k <;> rfl
  right_inv _ := rfl

private def witnessWeightFun (w : FullPath ![2, 3, 2]) : ℝ≥0 :=
  match (w 0).1, (w 1).1 with
  | 0, 0 => 3 / 24 | 0, 1 => 1 / 24 | 0, _ => 2 / 24
  | _, 0 => 1 / 24 | _, 1 => 3 / 24 | _, _ => 2 / 24

/-- Concrete non-product full-path probability simplex on `n = 3` evolving categories
`m = ![2, 3, 2]` with strictly positive rational weights on all 12 trajectories. -/
def witnessPathSimplex : StdSimplex ℝ≥0 (FullPath ![2, 3, 2]) where
  weights := Finsupp.equivFunOnFinite.symm witnessWeightFun
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), ← equivFullPathTwoThreeTwo.symm.sum_comp]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three]
    dsimp only [equivFullPathTwoThreeTwo, Equiv.coe_fn_symm_mk, witnessWeightFun]
    rw [← NNReal.coe_inj]; push_cast; norm_num

private theorem sum_witnessPathSimplex_filter (P : FullPath ![2, 3, 2] → Prop) [DecidablePred P] :
    (∑ w : FullPath ![2, 3, 2] with P w, witnessPathSimplex.weights w) =
      ∑ x : Fin 2 × Fin 3 × Fin 2,
        if P (equivFullPathTwoThreeTwo.symm x) then
          witnessWeightFun (equivFullPathTwoThreeTwo.symm x)
        else 0 := by
  rw [Finset.sum_filter, ← equivFullPathTwoThreeTwo.symm.sum_comp]; rfl

private theorem witness_marginals :
    (oneTimeProb witnessPathSimplex 0).weights ⟨0, by decide⟩ = 1 / 2 ∧
      (oneTimeProb witnessPathSimplex 1).weights ⟨0, by decide⟩ = 1 / 3 ∧
      (oneTimeProb witnessPathSimplex 2).weights ⟨0, by decide⟩ = 1 / 2 ∧
      (twoTimeProb witnessPathSimplex 0 1).weights (⟨0, by decide⟩, ⟨0, by decide⟩) = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · first | rw [oneTimeProb_weights] | rw [twoTimeProb_weights]
      rw [sum_witnessPathSimplex_filter]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      dsimp only [equivFullPathTwoThreeTwo, Equiv.coe_fn_symm_mk, witnessWeightFun]
      rw [← NNReal.coe_inj]; push_cast; norm_num

private theorem charFun_map_pair_eq {n : ℕ} {m : Fin n → ℕ}
    (μ : Measure (ECMIndex m → ℕ))
    {k k' : Fin n} (hk : k ≠ k') (l : Fin (m k)) (l' : Fin (m k'))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun ((μ.map (fun q ↦ (q ⟨k, l⟩, q ⟨k', l'⟩))).map
      (fun z ↦ multinomialToEuclidean ![z.1, z.2])) ξ =
      charFun (μ.map multinomialToEuclidean)
        (WithLp.toLp 2 fun i ↦
          if i = ⟨k, l⟩ then ξ 0 else if i = ⟨k', l'⟩ then ξ 1 else 0) := by
  classical
  let ζ : EuclideanSpace ℝ (ECMIndex m) := WithLp.toLp 2 fun i ↦
    if i = ⟨k, l⟩ then ξ 0 else if i = ⟨k', l'⟩ then ξ 1 else 0
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    charFun_apply, charFun_apply,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [real_inner_comm, inner_multinomialToEuclidean,
    real_inner_comm ζ, inner_multinomialToEuclidean, Fin.sum_univ_two]
  have hne : (⟨k, l⟩ : ECMIndex m) ≠ ⟨k', l'⟩ := fun h ↦ hk (congr_arg Sigma.fst h)
  have hsum : ∑ i : ECMIndex m, ζ i * (q i : ℝ) =
      ξ 0 * (q ⟨k, l⟩ : ℝ) + ξ 1 * (q ⟨k', l'⟩ : ℝ) := by
    rw [← Finset.sum_subset (s₁ := {⟨k, l⟩, ⟨k', l'⟩}) (Finset.subset_univ _)]
    · simp [Finset.sum_pair hne, ζ, hne.symm]
    · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      push Not at hi; simp [ζ, hi.1, hi.2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsum]

private theorem sum_path_phase_pair {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) (ξ : EuclideanSpace ℝ (Fin 2)) :
    let ζ : EuclideanSpace ℝ (ECMIndex m) := WithLp.toLp 2 fun i ↦
      if i = ⟨k, l⟩ then ξ 0 else if i = ⟨k', l'⟩ then ξ 1 else 0
    (∑ w : FullPath m,
        (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ j : Fin n, (ζ ⟨j, w j⟩ : ℂ))) =
      (((twoTimeProb p k k').weights (l, l') : ℂ) *
          Complex.exp (Complex.I * ((ξ 0 : ℂ) + (ξ 1 : ℂ))) +
        (((oneTimeProb p k).weights l : ℂ) - ((twoTimeProb p k k').weights (l, l') : ℂ)) *
          Complex.exp (Complex.I * (ξ 0 : ℂ)) +
        (((oneTimeProb p k').weights l' : ℂ) - ((twoTimeProb p k k').weights (l, l') : ℂ)) *
          Complex.exp (Complex.I * (ξ 1 : ℂ)) +
        (1 - ((oneTimeProb p k).weights l : ℂ) - ((oneTimeProb p k').weights l' : ℂ) +
          ((twoTimeProb p k k').weights (l, l') : ℂ))) := by
  classical
  intro ζ
  have hphase : ∀ w : FullPath m, ∑ j : Fin n, (ζ ⟨j, w j⟩ : ℂ) =
      (if w k = l then (ξ 0 : ℂ) else 0) + (if w k' = l' then (ξ 1 : ℂ) else 0) := fun w ↦ by
    rw [← Finset.sum_subset (s₁ := {k, k'}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hk]
      by_cases hwk : w k = l <;> by_cases hwk' : w k' = l' <;> simp [ζ, hk, hk.symm, hwk, hwk']
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; push Not at hj
      have hne1 : (⟨j, w j⟩ : ECMIndex m) ≠ ⟨k, l⟩ := fun h ↦ hj.1 (congr_arg Sigma.fst h)
      have hne2 : (⟨j, w j⟩ : ECMIndex m) ≠ ⟨k', l'⟩ := fun h ↦ hj.2 (congr_arg Sigma.fst h)
      simp [ζ, hne1, hne2]
  simp_rw [hphase]
  have hterm : ∀ w : FullPath m, (p.weights w : ℂ) * Complex.exp (Complex.I *
      ((if w k = l then (ξ 0 : ℂ) else 0) + (if w k' = l' then (ξ 1 : ℂ) else 0))) =
      (if w k = l ∧ w k' = l' then (p.weights w : ℂ) else 0) *
        (Complex.exp (Complex.I * ((ξ 0 : ℂ) + (ξ 1 : ℂ))) -
          Complex.exp (Complex.I * (ξ 0 : ℂ)) - Complex.exp (Complex.I * (ξ 1 : ℂ)) + 1) +
      (if w k = l then (p.weights w : ℂ) else 0) * (Complex.exp (Complex.I * (ξ 0 : ℂ)) - 1) +
      (if w k' = l' then (p.weights w : ℂ) else 0) * (Complex.exp (Complex.I * (ξ 1 : ℂ)) - 1) +
      (p.weights w : ℂ) := fun w ↦ by
    by_cases hwk : w k = l <;> by_cases hwk' : w k' = l' <;> simp [hwk, hwk'] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have hp1 : ∑ w : FullPath m, (p.weights w : ℂ) = 1 := by exact_mod_cast p.sum_coe_weights
  have hpX : ∑ w : FullPath m, (if w k = l then (p.weights w : ℂ) else 0) =
      ((oneTimeProb p k).weights l : ℂ) := by
    rw [oneTimeProb_weights, ← Finset.sum_filter]; norm_cast
  have hpY : ∑ w : FullPath m, (if w k' = l' then (p.weights w : ℂ) else 0) =
      ((oneTimeProb p k').weights l' : ℂ) := by
    rw [oneTimeProb_weights, ← Finset.sum_filter]; norm_cast
  have hpXY : ∑ w : FullPath m, (if w k = l ∧ w k' = l' then (p.weights w : ℂ) else 0) =
      ((twoTimeProb p k k').weights (l, l') : ℂ) := by
    rw [twoTimeProb_weights, ← Finset.sum_filter]; norm_cast
  rw [hp1, hpX, hpY, hpXY]; ring

/-- Joint intended-domain non-vacuity theorem on `n = 3`, `m = ![2, 3, 2]`, `N = 4`, `lam = 3`:
`witnessPathSimplex` has strictly positive weights on all 12 trajectories, evolving category
cardinalities `m 0 ≠ m 1`, is not a product path distribution, exhibits strictly positive
cross-time covariances `1 / 3` under `ecmMeasure 4 witnessPathSimplex` and `3 / 4` under
`ecmPoissonMeasure 3 witnessPathSimplex`, and realizes non-trivial bivariate binomial and bivariate
Poisson pair marginals at `(⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩)`. -/
theorem ecmIntendedDomainWitness :
    (∀ w : FullPath ![2, 3, 2], 0 < witnessPathSimplex.weights w) ∧
    (![2, 3, 2] 0 ≠ ![2, 3, 2] 1) ∧
    ¬ IsProductPathProb witnessPathSimplex ∧
    cov[fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩ : ℝ), fun q ↦ (q ⟨1, ⟨0, by decide⟩⟩ : ℝ);
        ecmMeasure 4 witnessPathSimplex] = 1 / 3 ∧
    cov[fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩ : ℝ), fun q ↦ (q ⟨1, ⟨0, by decide⟩⟩ : ℝ);
        ecmPoissonMeasure 3 witnessPathSimplex] = 3 / 4 ∧
    ∃ (hB : IsBivariateBernoulliParam (1 / 4) (1 / 2) (1 / 3))
      (hP : IsBivariatePoissonParam (3 / 4) (3 / 2) 1),
      (ecmMeasure 4 witnessPathSimplex).map
          (fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩, q ⟨1, ⟨0, by decide⟩⟩)) =
          bivariateBinomialMeasure 4 hB ∧
        (ecmPoissonMeasure 3 witnessPathSimplex).map
            (fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩, q ⟨1, ⟨0, by decide⟩⟩)) =
          bivariatePoissonMeasure hP := by
  rcases witness_marginals with ⟨hmarg0, hmarg1, hmarg2, hmarg01⟩
  have hpos : ∀ w : FullPath ![2, 3, 2], 0 < witnessPathSimplex.weights w := fun w ↦ by
    change 0 < witnessWeightFun w
    rcases hx0 : w 0 with ⟨i0, hi0⟩; rcases hx1 : w 1 with ⟨i1, hi1⟩
    change i0 < 2 at hi0; change i1 < 3 at hi1
    dsimp only [witnessWeightFun]; rw [hx0, hx1]
    interval_cases i0 <;> interval_cases i1 <;> norm_num
  have hnot_prod : ¬ IsProductPathProb witnessPathSimplex := fun hprod ↦ by
    have h0 := hprod (equivFullPathTwoThreeTwo.symm (0, 0, 0))
    rw [Fin.prod_univ_three] at h0
    have hw0 : witnessPathSimplex.weights (equivFullPathTwoThreeTwo.symm (0, 0, 0)) = 3 / 24 := rfl
    have he0 : (equivFullPathTwoThreeTwo.symm (0, 0, 0)) 0 = ⟨0, by decide⟩ := rfl
    have he1 : (equivFullPathTwoThreeTwo.symm (0, 0, 0)) 1 = ⟨0, by decide⟩ := rfl
    have he2 : (equivFullPathTwoThreeTwo.symm (0, 0, 0)) 2 = ⟨0, by decide⟩ := rfl
    rw [hw0, he0, he1, he2, hmarg0, hmarg1, hmarg2, ← NNReal.coe_inj] at h0
    push_cast at h0; norm_num at h0
  have hcov_ecm : cov[fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩ : ℝ), fun q ↦ (q ⟨1, ⟨0, by decide⟩⟩ : ℝ);
      ecmMeasure 4 witnessPathSimplex] = 1 / 3 := by
    rw [covariance_ecmMeasure_diff_time 4 witnessPathSimplex (by decide : (0 : Fin 3) ≠ 1)
      ⟨0, by decide⟩ ⟨0, by decide⟩, hmarg01, hmarg0, hmarg1]; push_cast; norm_num
  have hcov_pois : cov[fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩ : ℝ), fun q ↦ (q ⟨1, ⟨0, by decide⟩⟩ : ℝ);
      ecmPoissonMeasure 3 witnessPathSimplex] = 3 / 4 := by
    rw [covariance_ecmPoissonMeasure_diff_time 3 witnessPathSimplex
      (by decide : (0 : Fin 3) ≠ 1) ⟨0, by decide⟩ ⟨0, by decide⟩, hmarg01]; push_cast; norm_num
  have hB : IsBivariateBernoulliParam (1 / 4) (1 / 2) (1 / 3) := by
    rw [isBivariateBernoulliParam_iff]; refine ⟨?_, ?_, ?_⟩ <;>
      (rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  have hP : IsBivariatePoissonParam (3 / 4) (3 / 2) 1 := by
    rw [isBivariatePoissonParam_iff]; refine ⟨?_, ?_⟩ <;>
      (rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  refine ⟨hpos, by decide, hnot_prod, hcov_ecm, hcov_pois, hB, hP, ?_, ?_⟩
  · have : IsProbabilityMeasure ((ecmMeasure 4 witnessPathSimplex).map
        (fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩, q ⟨1, ⟨0, by decide⟩⟩))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
        inferInstance
    apply eq_bivariateBinomialMeasure_of_charFun 4 hB; intro ξ
    rw [charFun_map_pair_eq _ (by decide : (0 : Fin 3) ≠ 1), charFun_ecmMeasure,
      sum_path_phase_pair _ (by decide : (0 : Fin 3) ≠ 1), hmarg01, hmarg0, hmarg1]
  · have : IsProbabilityMeasure ((ecmPoissonMeasure 3 witnessPathSimplex).map
        (fun q ↦ (q ⟨0, ⟨0, by decide⟩⟩, q ⟨1, ⟨0, by decide⟩⟩))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
        inferInstance
    apply eq_bivariatePoissonMeasure_of_charFun hP; intro ξ
    rw [charFun_map_pair_eq _ (by decide : (0 : Fin 3) ≠ 1), charFun_ecmPoissonMeasure,
      sum_path_phase_pair _ (by decide : (0 : Fin 3) ≠ 1), hmarg01, hmarg0, hmarg1]
    congr 1; push_cast; ring

end Papers.arxiv_2505_20151

end

end
