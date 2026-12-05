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

public import Papers.arxiv_2505_20151.ECMDistribution
public import TauCeti.Probability.Distributions.Multinomial.Poisson
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.CharFun

/-!
# Distribution Properties of the ECM-Poisson Distribution

This module establishes the characteristic function, independent-Poisson one-time marginal
distributions, full-vector and reduced-vector two-time conditional distributions, and first- and
second-moment and covariance structures of the ECM-Poisson distribution.

## Main declarations

* `Papers.arxiv_2505_20151.charFun_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.charFun_of_hasLaw_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.integral_exp_of_hasLaw_ecmPoissonMeasure`: characteristic function of
  the ECM-Poisson distribution and of ECM-Poisson random arrangements.
* `Papers.arxiv_2505_20151.map_timeSlice_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.hasLaw_timeSlice_of_hasLaw_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.iIndepFun_timeSlice_of_hasLaw_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.hasLaw_component_of_hasLaw_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.map_reducedTimeSlice_ecmPoissonMeasure`: independent-Poisson one-time
  and reduced one-time marginal laws.
* `Papers.arxiv_2505_20151.condDistrib_timeSlice_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.ecmPoissonReducedCondMeasure`,
  `Papers.arxiv_2505_20151.ecmPoissonReducedCondKernel`,
  `Papers.arxiv_2505_20151.charFun_cond_reducedTimeSlice_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.cond_reducedTimeSlice_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.condDistrib_reducedTimeSlice_of_hasLaw_ecmPoissonMeasure`: two-time
  conditional distributions given full and reduced one-time count vectors for `k ≠ k'`.
* `Papers.arxiv_2505_20151.integral_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.integral_mul_ecmPoissonMeasure_diff_time`,
  `Papers.arxiv_2505_20151.covariance_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.covariance_of_hasLaw_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.covMatrix_map_ecmPoissonMeasure`: mean, cross-time second moment,
  entrywise covariance, and covariance matrix scaling of the ECM-Poisson distribution.

## Source correspondence

* `arXiv:2505.20151v1`, Section 3 and Appendix A.5–A.8 (`Sec:ECMPoisson`,
  `Prop:CharFunctionQPoisson`, `Eq:CharFunctionQPoisson`, `Proof:CharFunctionQPoisson`,
  `Prop:OneTimeDistQPoisson`, `Eq:QkECMPoissonIndep`, `Proof:OneTimeDistQPoisson`,
  `Prop:TwoTimesDistQPoisson`, `Proof:TwoTimesDistQPoisson`, `Eq:VarphiQkQk'Poisson`,
  `Eq:CondVarphiQk'Qkalmost`, `Eq:CharQk'CondQk`, `Prop:MeanCovQPoisson`, `Eq:MeanECMPoisson`,
  `Eq:CovECMPoisson`, `Proof:MeanCovQPoisson`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_20151

open Convexity Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

private theorem cexp_eq_tsum_div (w : ℂ) :
    Complex.exp w = ∑' c : ℕ, w ^ c / (c.factorial : ℂ) :=
  (congr_fun Complex.exp_eq_exp_ℂ w).trans (congr_fun NormedSpace.exp_eq_tsum_div w)

private theorem integral_pow_poissonMeasure (lam : ℝ≥0) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∫ N : ℕ, z ^ N ∂poissonMeasure lam = Complex.exp ((lam : ℂ) * (z - 1)) := by
  have hint : Integrable (fun N : ℕ ↦ z ^ N) (poissonMeasure lam) := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun N ↦ by
      simpa only [norm_pow] using pow_le_one₀ (by positivity) hz
  rw [integral_countable hint]
  have hterm : ∀ N : ℕ, (poissonMeasure lam).real {N} • z ^ N =
      Complex.exp (-(lam : ℂ)) * (((lam : ℂ) * z) ^ N / (N.factorial : ℂ)) := by
    intro N
    rw [measureReal_def, poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul]
    push_cast
    rw [mul_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← cexp_eq_tsum_div, ← Complex.exp_add]
  congr 1
  ring

private theorem cond_map_of_hasLaw {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure α} {Q : Ω → α}
    (hQ : HasLaw Q μ P) {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) (q : β) :
    (P[|{ω | f (Q ω) = q}]).map (fun ω ↦ g (Q ω)) = (μ[|{r | f r = q}]).map g := by
  have hA : MeasurableSet {r : α | f r = q} := hf (MeasurableSet.singleton q)
  have hf_cond : AEMeasurable (fun ω ↦ g (Q ω)) (P[|{ω | f (Q ω) = q}]) :=
    hg.comp_aemeasurable (hQ.aemeasurable.mono_ac cond_absolutelyContinuous)
  have hnull : NullMeasurableSet {ω | f (Q ω) = q} P :=
    hQ.aemeasurable.nullMeasurableSet_preimage hA
  ext t ht
  rw [Measure.map_apply_of_aemeasurable hf_cond ht, Measure.map_apply hg ht,
    ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀' hnull,
    cond_apply hA, hQ.measure_eq hA, Set.inter_comm]
  congr 1
  exact hQ.measure_eq (p := fun r ↦ f r = q ∧ g r ∈ t) (hA.inter (hg ht))

private theorem condDistrib_of_cond_discrete {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} {g : α → γ}
    (hf : Measurable f) (hg : Measurable g) (K : β → Measure γ)
    (hcond : ∀ q, μ {r | f r = q} ≠ 0 → (μ[|{r | f r = q}]).map g = K q) :
    condDistrib g f μ =ᵐ[μ.map f] Kernel.ofFunOfCountable K := by
  rw [Filter.EventuallyEq, ae_iff_of_countable]
  intro q hq_map
  have hA : MeasurableSet {r : α | f r = q} := hf (MeasurableSet.singleton q)
  have hq : μ {r | f r = q} ≠ 0 := by
    rwa [Measure.map_apply hf (MeasurableSet.singleton q)] at hq_map
  change condDistrib g f μ q = K q
  rw [← hcond q hq]
  ext s hs
  rw [condDistrib_apply_of_ne_zero hf hg q hq_map s, Measure.map_apply hg hs, cond_apply hA,
    Measure.map_apply hf (MeasurableSet.singleton q),
    Measure.map_apply (hf.prodMk hg) ((MeasurableSet.singleton q).prod hs)]
  rfl

private theorem condDistrib_of_hasLaw_eq {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure α} [IsFiniteMeasure μ] {Q : Ω → α} (hQ : HasLaw Q μ P)
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g)
    {κ : Kernel β γ} [IsFiniteKernel κ]
    (hcd : condDistrib g f μ =ᵐ[μ.map f] κ) :
    condDistrib (fun ω ↦ g (Q ω)) (fun ω ↦ f (Q ω)) P =ᵐ[P.map (fun ω ↦ f (Q ω))] κ := by
  have hcomp := (condDistrib_ae_eq_iff_measure_eq_compProd hf.aemeasurable hg.aemeasurable κ).mp hcd
  apply condDistrib_ae_eq_of_measure_eq_compProd
    (hf.comp_aemeasurable hQ.aemeasurable) (hg.comp_aemeasurable hQ.aemeasurable)
  have hpair : P.map (fun ω ↦ (f (Q ω), g (Q ω))) = μ.map (fun r ↦ (f r, g r)) := by
    change P.map ((fun r ↦ (f r, g r)) ∘ Q) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hQ.aemeasurable,
      hQ.map_eq]
  have hmarg : P.map (fun ω ↦ f (Q ω)) = μ.map f := by
    change P.map (f ∘ Q) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hQ.aemeasurable, hQ.map_eq]
  dsimp only [Function.comp_def] at *
  rw [hpair, hmarg, hcomp]

section ECMPoisson

variable {n : ℕ} {m : Fin n → ℕ}

/-! ### 1. Characteristic Function of the ECM-Poisson Distribution -/

/-- The characteristic function of the Euclidean pushforward of `ecmPoissonMeasure lam p` at
frequency arrangement `ξ` equals `exp (lam * (∑_w p_w * exp (i ∑_k ξ_{k, w_k}) - 1))`. -/
theorem charFun_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (ξ : EuclideanSpace ℝ (ECMIndex m)) :
    charFun ((ecmPoissonMeasure lam p).map multinomialToEuclidean) ξ =
      Complex.exp ((lam : ℂ) *
        ((∑ w : FullPath m,
          (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))) - 1)) := by
  let z : ℂ := ∑ w : FullPath m,
    (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))
  have hz : ‖z‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [← p.sum_coe_weights]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hphase : Complex.I * (∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ)) =
        ((∑ k : Fin n, ξ ⟨k, w k⟩ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, hphase, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hmap : (ecmPoissonMeasure lam p).map multinomialToEuclidean =
      (poissonMeasure lam).bind (fun N ↦ (ecmMeasure N p).map multinomialToEuclidean) := by
    rw [ecmPoissonMeasure_def, Measure.map_bind (measurable_of_countable _).aemeasurable
      measurable_multinomialToEuclidean.aemeasurable]
  have hint : Integrable (fun x : EuclideanSpace ℝ (ECMIndex m) ↦
      Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I))
      ((poissonMeasure lam).bind (fun N ↦ (ecmMeasure N p).map multinomialToEuclidean)) := by
    rw [← hmap]
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [hmap, charFun_apply, Measure.integral_bind (measurable_of_countable _).aemeasurable hint]
  simp_rw [← charFun_apply, charFun_ecmMeasure]
  exact integral_pow_poissonMeasure lam z hz

/-- If `Q` has law `ecmPoissonMeasure lam p` under `P`, the characteristic function of its
Euclidean cast `multinomialToEuclidean ∘ Q` is given by the ECM-Poisson formula. -/
theorem charFun_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) (ξ : EuclideanSpace ℝ (ECMIndex m)) :
    charFun (P.map (multinomialToEuclidean ∘ Q)) ξ =
      Complex.exp ((lam : ℂ) *
        ((∑ w : FullPath m,
          (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))) - 1)) := by
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_multinomialToEuclidean.aemeasurable
    hQ.aemeasurable, hQ.map_eq, charFun_ecmPoissonMeasure]

/-- Expectation form of the characteristic function of an ECM-Poisson random arrangement `Q`
evaluated at any real frequency family `ξ : ECMIndex m → ℝ`. -/
theorem integral_exp_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) (ξ : ECMIndex m → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
        ∑ k : Fin n, ∑ l : Fin (m k), (Q ω ⟨k, l⟩ : ℂ) * (ξ ⟨k, l⟩ : ℂ)) ∂P =
      Complex.exp ((lam : ℂ) *
        ((∑ w : FullPath m,
          (p.weights w : ℂ) * Complex.exp (Complex.I * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))) - 1)) := by
  let ξE : EuclideanSpace ℝ (ECMIndex m) := WithLp.toLp 2 ξ
  have hcomp : HasLaw (multinomialToEuclidean ∘ Q)
      ((ecmPoissonMeasure lam p).map multinomialToEuclidean) P :=
    (HasLaw.mk measurable_multinomialToEuclidean.aemeasurable rfl).comp hQ
  rw [← charFun_of_hasLaw_ecmPoissonMeasure hQ ξE, charFun_apply,
    integral_map hcomp.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [real_inner_comm, inner_multinomialToEuclidean]
  simp only [Fintype.sum_sigma, ξE]
  push_cast
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-! ### 2. One-Time Marginal Distributions -/

/-- At any fixed time step `k`, the one-time slice `timeSlice · k` under `ecmPoissonMeasure lam p`
has independent Poisson components with rates `lam * (oneTimeProb p k).weights l`. -/
theorem map_timeSlice_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k : Fin n) :
    (ecmPoissonMeasure lam p).map (fun q ↦ timeSlice q k) =
      Measure.pi (fun l : Fin (m k) ↦ poissonMeasure (lam * (oneTimeProb p k).weights l)) := by
  rw [ecmPoissonMeasure_def, Measure.map_bind (measurable_of_countable _).aemeasurable
    (measurable_timeSlice k).aemeasurable]
  simp_rw [map_timeSlice_ecmMeasure]
  exact bind_poissonMeasure_multinomialMeasure lam (oneTimeProb p k)

/-- Characteristic function of the one-time slice `timeSlice · k` under `ecmPoissonMeasure lam p`.
-/
theorem charFun_timeSlice_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k : Fin n) (ξ : EuclideanSpace ℝ (Fin (m k))) :
    charFun (((ecmPoissonMeasure lam p).map (fun q ↦ timeSlice q k)).map
        multinomialToEuclidean) ξ =
      Complex.exp (∑ l : Fin (m k),
        ((lam * (oneTimeProb p k).weights l : ℝ≥0) : ℂ) *
          (Complex.exp (Complex.I * (ξ l : ℂ)) - 1)) := by
  rw [map_timeSlice_ecmPoissonMeasure, charFun_map_multinomialToEuclidean_pi_poissonMeasure]

/-- If `Q` has law `ecmPoissonMeasure lam p` under `P`, then for every time `k` the one-time count
vector `fun ω ↦ timeSlice (Q ω) k` has independent-Poisson product law. -/
theorem hasLaw_timeSlice_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {k : Fin n} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) :
    HasLaw (fun ω ↦ timeSlice (Q ω) k)
      (Measure.pi (fun l : Fin (m k) ↦ poissonMeasure (lam * (oneTimeProb p k).weights l))) P :=
  (HasLaw.mk (measurable_timeSlice k).aemeasurable
    (map_timeSlice_ecmPoissonMeasure lam p k)).fun_comp hQ

/-- Under `HasLaw Q (ecmPoissonMeasure lam p) P`, the category counts `fun ω ↦ Q ω ⟨k, l⟩` at any
fixed time `k` are mutually independent across `l : Fin (m k)`. -/
theorem iIndepFun_timeSlice_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) :
    iIndepFun (fun l ω ↦ Q ω ⟨k, l⟩) P := by
  have hslice := hasLaw_timeSlice_of_hasLaw_ecmPoissonMeasure (k := k) hQ
  rw [← bind_poissonMeasure_multinomialMeasure] at hslice
  simpa only [timeSlice_apply] using hslice.iIndepFun_of_poisson_multinomial

/-- Each component `fun ω ↦ Q ω ⟨k, l⟩` of an ECM-Poisson random arrangement has law
`poissonMeasure (lam * (oneTimeProb p k).weights l)`. -/
theorem hasLaw_component_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {k : Fin n} (l : Fin (m k)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) :
    HasLaw (fun ω ↦ Q ω ⟨k, l⟩) (poissonMeasure (lam * (oneTimeProb p k).weights l)) P := by
  simpa only [Function.eval, timeSlice_apply] using
    (measurePreserving_eval
      (fun j : Fin (m k) ↦ poissonMeasure (lam * (oneTimeProb p k).weights j)) l).hasLaw.fun_comp
      (hasLaw_timeSlice_of_hasLaw_ecmPoissonMeasure hQ)

/-- The reduced one-time count vector `reducedTimeSlice · k` under `ecmPoissonMeasure lam p` has
independent Poisson components over the first `m k - 1` categories. -/
theorem map_reducedTimeSlice_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k : Fin n) :
    (ecmPoissonMeasure lam p).map (fun q ↦ reducedTimeSlice q k) =
      Measure.pi (fun l : Fin (m k - 1) ↦
        poissonMeasure (lam * (oneTimeProb p k).weights (initCategory l))) := by
  have hfactor : (fun q : ECMIndex m → ℕ ↦ reducedTimeSlice q k) =
      (fun v : Fin (m k) → ℕ ↦ fun l : Fin (m k - 1) ↦ v (initCategory l)) ∘
        (fun q ↦ timeSlice q k) := by
    funext q
    ext l
    simp
  rw [hfactor, ← Measure.map_map (measurable_of_countable _) (measurable_timeSlice k),
    map_timeSlice_ecmPoissonMeasure]
  exact (TauCeti.measurePreserving_pi_comp_embedding
    (fun l : Fin (m k) ↦ poissonMeasure (lam * (oneTimeProb p k).weights l))
    ⟨initCategory, initCategory_injective⟩).map_eq

/-- Random-variable version of the independent-Poisson law of `reducedTimeSlice (Q ω) k`. -/
theorem hasLaw_reducedTimeSlice_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) :
    HasLaw (fun ω ↦ reducedTimeSlice (Q ω) k)
      (Measure.pi (fun l : Fin (m k - 1) ↦
        poissonMeasure (lam * (oneTimeProb p k).weights (initCategory l)))) P :=
  (HasLaw.mk (measurable_reducedTimeSlice k).aemeasurable
    (map_reducedTimeSlice_ecmPoissonMeasure lam p k)).fun_comp hQ

/-! ### 3. Two-Time Conditional Distributions (Full and Reduced Conditioning Vectors) -/

private theorem ecmPoissonMeasure_timeSlice_inter_eq (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k : Fin n) (q : Fin (m k) → ℕ) {E : Set (ECMIndex m → ℕ)} (hE : MeasurableSet E) :
    ecmPoissonMeasure lam p ({r | timeSlice r k = q} ∩ E) =
      poissonMeasure lam {∑ l : Fin (m k), q l} *
        ecmMeasure (∑ l : Fin (m k), q l) p ({r | timeSlice r k = q} ∩ E) := by
  have hA : MeasurableSet {r : ECMIndex m → ℕ | timeSlice r k = q} :=
    measurable_timeSlice k (MeasurableSet.singleton q)
  rw [ecmPoissonMeasure_def,
    Measure.bind_apply (hA.inter hE) (measurable_of_countable _).aemeasurable,
    lintegral_countable', tsum_eq_single (∑ l : Fin (m k), q l)]
  · rw [mul_comm]
  · intro N hN
    have hzero : ecmMeasure N p {r | timeSlice r k = q} = 0 := by
      rw [ecmMeasure_timeSlice_eq_multinomialMeasure_singleton, multinomialMeasure_singleton]
      simp [Ne.symm hN]
    rw [measure_mono_null Set.inter_subset_left hzero, zero_mul]

/-- Conditioning on the full one-time vector `timeSlice · k` at `q` determines the total count
`N = ∑ l, q l`, so for `k ≠ k'` the conditional law of `timeSlice · k'` under
`ecmPoissonMeasure lam p` coincides with `sumIndepMultinomial p k k' q`. -/
theorem cond_timeSlice_ecmPoissonMeasure {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {k k' : Fin n} (hk : k ≠ k') {q : Fin (m k) → ℕ}
    (hq : ecmPoissonMeasure lam p {r | timeSlice r k = q} ≠ 0) :
    ((ecmPoissonMeasure lam p)[|{r | timeSlice r k = q}]).map (fun r ↦ timeSlice r k') =
      sumIndepMultinomial p k k' q := by
  let N₀ := ∑ l : Fin (m k), q l
  have hA : MeasurableSet {r : ECMIndex m → ℕ | timeSlice r k = q} :=
    measurable_timeSlice k (MeasurableSet.singleton q)
  have hmass : ecmPoissonMeasure lam p {r | timeSlice r k = q} =
      poissonMeasure lam {N₀} * ecmMeasure N₀ p {r | timeSlice r k = q} := by
    simpa only [Set.inter_univ] using
      ecmPoissonMeasure_timeSlice_inter_eq lam p k q MeasurableSet.univ
  have hp_ne : poissonMeasure lam {N₀} ≠ 0 := left_ne_zero_of_mul (hmass ▸ hq)
  have hecm_ne : ecmMeasure N₀ p {r | timeSlice r k = q} ≠ 0 := right_ne_zero_of_mul (hmass ▸ hq)
  have hcond_eq : (ecmPoissonMeasure lam p)[|{r | timeSlice r k = q}] =
      (ecmMeasure N₀ p)[|{r | timeSlice r k = q}] := by
    ext E hE
    rw [cond_apply hA, cond_apply hA, hmass, ecmPoissonMeasure_timeSlice_inter_eq lam p k q hE,
      ENNReal.mul_inv (Or.inl hp_ne) (Or.inl (measure_ne_top _ _))]
    calc
      (poissonMeasure lam {N₀})⁻¹ * (ecmMeasure N₀ p {r | timeSlice r k = q})⁻¹ *
          (poissonMeasure lam {N₀} * ecmMeasure N₀ p ({r | timeSlice r k = q} ∩ E))
        = ((poissonMeasure lam {N₀})⁻¹ * poissonMeasure lam {N₀}) *
            ((ecmMeasure N₀ p {r | timeSlice r k = q})⁻¹ *
              ecmMeasure N₀ p ({r | timeSlice r k = q} ∩ E)) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hp_ne (measure_ne_top _ _), one_mul]
  rw [hcond_eq, cond_timeSlice_ecmMeasure hk hecm_ne]

/-- Regular conditional distribution of `timeSlice · k'` given the full vector `timeSlice · k`
under `ecmPoissonMeasure lam p` for distinct times `k ≠ k'`. -/
theorem condDistrib_timeSlice_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    {k k' : Fin n} (hk : k ≠ k') :
    condDistrib (fun r ↦ timeSlice r k') (fun r ↦ timeSlice r k) (ecmPoissonMeasure lam p) =ᵐ[
      (ecmPoissonMeasure lam p).map (fun r ↦ timeSlice r k)]
      sumIndepMultinomialKernel p k k' := by
  rw [sumIndepMultinomialKernel_def]
  exact condDistrib_of_cond_discrete (measurable_timeSlice k) (measurable_timeSlice k') _
    fun _ hq ↦ cond_timeSlice_ecmPoissonMeasure hk hq

/-- Random-variable version of the full-vector two-time regular conditional distribution under
`ecmPoissonMeasure lam p` for `k ≠ k'`. -/
theorem condDistrib_timeSlice_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) :
    condDistrib (fun ω ↦ timeSlice (Q ω) k') (fun ω ↦ timeSlice (Q ω) k) P =ᵐ[
      P.map (fun ω ↦ timeSlice (Q ω) k)]
      sumIndepMultinomialKernel p k k' :=
  condDistrib_of_hasLaw_eq hQ (measurable_timeSlice k) (measurable_timeSlice k')
    (condDistrib_timeSlice_ecmPoissonMeasure lam p hk)

/-- Conditional distribution of `timeSlice · k'` given the reduced count vector
`reducedTimeSlice · k = q` on the first `m k - 1` categories (covering `2 ≤ m k` where
`Fin (m k - 1)` is nonempty as well as `m k = 1`), defined as the convolution of an independent
Poisson vector with rates `lam * p_{m_k, l'}^{(k, k')}` and the sum of `m k - 1` independent
multinomial vectors with sizes `q l` and transition simplices
`condTransitionSimplex p k k' (initCategory l)`. -/
def ecmPoissonReducedCondMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (q : Fin (m k - 1) → ℕ) : Measure (Fin (m k') → ℕ) :=
  (Measure.pi fun l' : Fin (m k') ↦
      poissonMeasure (lam * (twoTimeProb p k k').weights (lastCategory p k, l'))) ∗
    (Measure.pi fun l : Fin (m k - 1) ↦
      multinomialMeasure (q l) (condTransitionSimplex p k k' (initCategory l))).map
      (fun z ↦ ∑ l : Fin (m k - 1), z l)

/-- Defining equation for `ecmPoissonReducedCondMeasure`. -/
theorem ecmPoissonReducedCondMeasure_def (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (q : Fin (m k - 1) → ℕ) :
    ecmPoissonReducedCondMeasure lam p k k' q =
      (Measure.pi fun l' : Fin (m k') ↦
          poissonMeasure (lam * (twoTimeProb p k k').weights (lastCategory p k, l'))) ∗
        (Measure.pi fun l : Fin (m k - 1) ↦
          multinomialMeasure (q l) (condTransitionSimplex p k k' (initCategory l))).map
          (fun z ↦ ∑ l : Fin (m k - 1), z l) :=
  (rfl)

/-- Every `ecmPoissonReducedCondMeasure` is a probability measure. -/
instance isProbabilityMeasure_ecmPoissonReducedCondMeasure (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (q : Fin (m k - 1) → ℕ) :
    IsProbabilityMeasure (ecmPoissonReducedCondMeasure lam p k k' q) := by
  have (l : Fin (m k - 1)) : IsProbabilityMeasure
      (multinomialMeasure (q l) (condTransitionSimplex p k k' (initCategory l))) :=
    isProbabilityMeasure_multinomialMeasure _ _
  have : IsProbabilityMeasure
      ((Measure.pi fun l : Fin (m k - 1) ↦
        multinomialMeasure (q l) (condTransitionSimplex p k k' (initCategory l))).map
        (fun z ↦ ∑ l : Fin (m k - 1), z l)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  rw [ecmPoissonReducedCondMeasure_def]
  infer_instance

/-- Markov kernel from `Fin (m k - 1) → ℕ` to `Fin (m k') → ℕ` sending a reduced conditioning
count vector `q` to `ecmPoissonReducedCondMeasure lam p k k' q`. -/
def ecmPoissonReducedCondKernel (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) :
    Kernel (Fin (m k - 1) → ℕ) (Fin (m k') → ℕ) :=
  Kernel.ofFunOfCountable (ecmPoissonReducedCondMeasure lam p k k')

/-- Evaluation of `ecmPoissonReducedCondKernel` at `q`. -/
@[simp]
theorem ecmPoissonReducedCondKernel_apply (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (q : Fin (m k - 1) → ℕ) :
    ecmPoissonReducedCondKernel lam p k k' q = ecmPoissonReducedCondMeasure lam p k k' q :=
  (rfl)

/-- Defining equation for `ecmPoissonReducedCondKernel`. -/
theorem ecmPoissonReducedCondKernel_def (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) :
    ecmPoissonReducedCondKernel lam p k k' =
      Kernel.ofFunOfCountable (ecmPoissonReducedCondMeasure lam p k k') :=
  (rfl)

/-- `ecmPoissonReducedCondKernel` is a Markov kernel. -/
instance isMarkovKernel_ecmPoissonReducedCondKernel (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) : IsMarkovKernel (ecmPoissonReducedCondKernel lam p k k') :=
  ⟨fun q ↦ by rw [ecmPoissonReducedCondKernel_apply]; infer_instance⟩

/-- Joint characteristic function in expectation form of `(timeSlice · k', reducedTimeSlice · k)`
under `ecmPoissonMeasure lam p` for distinct times `k ≠ k'`. -/
theorem integral_exp_reducedTwoTime_ecmPoissonMeasure (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k')
    (ξ : Fin (m k') → ℝ) (η : Fin (m k - 1) → ℝ) :
    ∫ r, Complex.exp (Complex.I *
        ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
          ∑ l : Fin (m k - 1), (η l : ℂ) * (reducedTimeSlice r k l : ℂ)))
        ∂ecmPoissonMeasure lam p =
      Complex.exp ((lam : ℂ) *
          ((∑ l' : Fin (m k'),
            ((twoTimeProb p k k').weights (lastCategory p k, l') : ℂ) *
              Complex.exp (Complex.I * (ξ l' : ℂ))) - 1)) *
        ∏ l : Fin (m k - 1), Complex.exp (Complex.exp (Complex.I * (η l : ℂ)) *
          ((lam : ℂ) * ∑ l' : Fin (m k'),
            ((twoTimeProb p k k').weights (initCategory l, l') : ℂ) *
              Complex.exp (Complex.I * (ξ l' : ℂ)))) := by
  let ηF : Fin (m k) → ℝ := fun l ↦ if hl : l.1 < m k - 1 then η ⟨l.1, hl⟩ else 0
  have hη_init : ∀ l : Fin (m k - 1), ηF (initCategory l) = η l :=
    fun l ↦ by simp [ηF, l.isLt]
  have hη_last : ηF (lastCategory p k) = 0 := by simp [ηF]
  have hslice_eq : ∀ r : ECMIndex m → ℕ,
      ∑ l : Fin (m k - 1), (η l : ℂ) * (reducedTimeSlice r k l : ℂ) =
        ∑ l : Fin (m k), (ηF l : ℂ) * (timeSlice r k l : ℂ) := by
    intro r
    rw [sum_univ_eq_sum_initCategory_add_lastCategory p k]
    simp [hη_init, hη_last]
  let z : ℂ := ∑ l' : Fin (m k'), ∑ l : Fin (m k),
    ((twoTimeProb p k k').weights (l, l') : ℂ) *
      Complex.exp (Complex.I * ((ξ l' : ℂ) + (ηF l : ℂ)))
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = ∑ x : Fin (m k) × Fin (m k'),
        ((twoTimeProb p k k').weights x : ℂ) *
          Complex.exp (Complex.I * ((ξ x.2 : ℂ) + (ηF x.1 : ℂ))) by
      dsimp only [z]; rw [Finset.sum_comm, Fintype.sum_prod_type]]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [← (twoTimeProb p k k').sum_coe_weights]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hphase : Complex.I * ((ξ x.2 : ℂ) + (ηF x.1 : ℂ)) =
        ((ξ x.2 + ηF x.1 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, hphase, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  simp_rw [hslice_eq]
  have hint : Integrable (fun r : ECMIndex m → ℕ ↦ Complex.exp (Complex.I *
      ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
        ∑ l : Fin (m k), (ηF l : ℂ) * (timeSlice r k l : ℂ)))) (ecmPoissonMeasure lam p) := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ ?_)
    have hreal : Complex.I *
        ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
          ∑ l : Fin (m k), (ηF l : ℂ) * (timeSlice r k l : ℂ)) =
        (((∑ l' : Fin (m k'), ξ l' * (timeSlice r k' l' : ℝ)) +
          ∑ l : Fin (m k), ηF l * (timeSlice r k l : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hreal, Complex.norm_exp_ofReal_mul_I]
  rw [ecmPoissonMeasure_def] at hint ⊢
  rw [Measure.integral_bind (measurable_of_countable _).aemeasurable hint]
  simp_rw [integral_exp_twoTime_ecmMeasure _ p hk ξ ηF]
  rw [integral_pow_poissonMeasure lam z hz, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hz_split : z =
      (∑ l : Fin (m k - 1), ∑ l' : Fin (m k'),
        ((twoTimeProb p k k').weights (initCategory l, l') : ℂ) *
          Complex.exp (Complex.I * ((ξ l' : ℂ) + (η l : ℂ)))) +
        ∑ l' : Fin (m k'),
          ((twoTimeProb p k k').weights (lastCategory p k, l') : ℂ) *
            Complex.exp (Complex.I * (ξ l' : ℂ)) := by
    dsimp only [z]
    rw [Finset.sum_comm, sum_univ_eq_sum_initCategory_add_lastCategory p k]
    simp [hη_init, hη_last]
  have hsum_init :
      (∑ l : Fin (m k - 1), Complex.exp (Complex.I * (η l : ℂ)) *
        ((lam : ℂ) * ∑ l' : Fin (m k'),
          ((twoTimeProb p k k').weights (initCategory l, l') : ℂ) *
            Complex.exp (Complex.I * (ξ l' : ℂ)))) =
        (lam : ℂ) * ∑ l : Fin (m k - 1), ∑ l' : Fin (m k'),
          ((twoTimeProb p k k').weights (initCategory l, l') : ℂ) *
            Complex.exp (Complex.I * ((ξ l' : ℂ) + (η l : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_assoc, mul_comm (Complex.exp _) (lam : ℂ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [mul_add, Complex.exp_add]
    ring
  rw [hz_split, hsum_init]
  ring

/-- Euclidean joint characteristic function of `(timeSlice · k', reducedTimeSlice · k)` under
`ecmPoissonMeasure lam p` for distinct times `k ≠ k'`. -/
theorem charFun_reducedTwoTime_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    {k k' : Fin n} (hk : k ≠ k') (ξ : EuclideanSpace ℝ (Fin (m k')))
    (η : EuclideanSpace ℝ (Fin (m k - 1))) :
    charFun ((ecmPoissonMeasure lam p).map (fun r ↦
        WithLp.toLp 2 (multinomialToEuclidean (timeSlice r k'),
          multinomialToEuclidean (reducedTimeSlice r k))))
      (WithLp.toLp 2 (ξ, η)) =
      Complex.exp ((lam : ℂ) *
          ((∑ l' : Fin (m k'),
            ((twoTimeProb p k k').weights (lastCategory p k, l') : ℂ) *
              Complex.exp (Complex.I * (ξ l' : ℂ))) - 1)) *
        ∏ l : Fin (m k - 1), Complex.exp (Complex.exp (Complex.I * (η l : ℂ)) *
          ((lam : ℂ) * ∑ l' : Fin (m k'),
            ((twoTimeProb p k k').weights (initCategory l, l') : ℂ) *
              Complex.exp (Complex.I * (ξ l' : ℂ)))) := by
  rw [charFun_apply, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    ← integral_exp_reducedTwoTime_ecmPoissonMeasure lam p hk ξ η]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [WithLp.prod_inner_apply]
  dsimp only [WithLp.ofLp_toLp]
  rw [real_inner_comm ξ, real_inner_comm η,
    inner_multinomialToEuclidean, inner_multinomialToEuclidean]
  push_cast
  congr 1
  ring

private theorem joint_reducedTwoTime_tsum_cond (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (ξ : EuclideanSpace ℝ (Fin (m k'))) (η : Fin (m k - 1) → ℝ) :
    ∫ r, Complex.exp (Complex.I *
        ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
          ∑ l : Fin (m k - 1), (η l : ℂ) * (reducedTimeSlice r k l : ℂ)))
        ∂ecmPoissonMeasure lam p =
      ∑' q : Fin (m k - 1) → ℕ,
        (((ecmPoissonMeasure lam p {r | reducedTimeSlice r k = q}).toReal : ℂ) *
          charFun ((((ecmPoissonMeasure lam p)[|{r | reducedTimeSlice r k = q}]).map
            (fun r ↦ timeSlice r k')).map multinomialToEuclidean) ξ) *
          Complex.exp (Complex.I * ∑ l : Fin (m k - 1), (η l : ℂ) * (q l : ℂ)) := by
  let μ := ecmPoissonMeasure lam p
  let s : (Fin (m k - 1) → ℕ) → Set (ECMIndex m → ℕ) := fun q ↦ {r | reducedTimeSlice r k = q}
  let F : (ECMIndex m → ℕ) → ℂ := fun r ↦ Complex.exp (Complex.I *
    ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
      ∑ l : Fin (m k - 1), (η l : ℂ) * (reducedTimeSlice r k l : ℂ)))
  have hs_meas : ∀ q, MeasurableSet (s q) :=
    fun q ↦ measurable_reducedTimeSlice k (MeasurableSet.singleton q)
  have hs_disj : Pairwise (Disjoint on s) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hr₁ hr₂ ↦ hne (hr₁.symm.trans hr₂)
  have hs_union : (⋃ q, s q) = Set.univ := by ext r; simp [s]
  have hF_int : Integrable F μ := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable F).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ ?_)
    have hreal : Complex.I *
        ((∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) +
          ∑ l : Fin (m k - 1), (η l : ℂ) * (reducedTimeSlice r k l : ℂ)) =
        (((∑ l' : Fin (m k'), ξ l' * (timeSlice r k' l' : ℝ)) +
          ∑ l : Fin (m k - 1), η l * (reducedTimeSlice r k l : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [F, hreal, Complex.norm_exp_ofReal_mul_I, le_refl]
  rw [← setIntegral_univ, ← hs_union,
    integral_iUnion hs_meas hs_disj (hs_union ▸ hF_int.integrableOn)]
  congr 1
  funext q
  by_cases hq : μ (s q) = 0
  · have hrest : (ecmPoissonMeasure lam p).restrict {r | reducedTimeSlice r k = q} = 0 :=
      Measure.restrict_eq_zero.mpr hq
    change ∫ r, F r ∂(ecmPoissonMeasure lam p).restrict {r | reducedTimeSlice r k = q} = _
    have hq' : ecmPoissonMeasure lam p {r | reducedTimeSlice r k = q} = 0 := hq
    rw [hrest, integral_zero_measure, hq', ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul,
      zero_mul]
  · have hrest : μ.restrict (s q) = μ (s q) • μ[|s q] := by
      rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hq (measure_ne_top _ _),
        one_smul]
    rw [hrest, integral_smul_measure, Complex.real_smul]
    have hAe : ∀ᵐ r ∂μ[|s q],
        F r = Complex.exp (Complex.I * ∑ l' : Fin (m k'), (ξ l' : ℂ) * (timeSlice r k' l' : ℂ)) *
          Complex.exp (Complex.I * ∑ l : Fin (m k - 1), (η l : ℂ) * (q l : ℂ)) := by
      filter_upwards [ae_cond_mem (hs_meas q)] with r hr
      change reducedTimeSlice r k = q at hr
      simp only [F, hr, mul_add, Complex.exp_add]
    rw [integral_congr_ae hAe, integral_mul_const, ← mul_assoc]
    congr 2
    rw [Measure.map_map measurable_multinomialToEuclidean (measurable_timeSlice k'), charFun_apply,
      integral_map (measurable_multinomialToEuclidean.comp (measurable_timeSlice k')).aemeasurable
        (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [real_inner_comm, inner_multinomialToEuclidean]
    push_cast
    congr 1
    ring

private theorem prod_cexp_exp_mul_eq_tsum {d : ℕ} (c₀ : ℂ) (α : Fin d → ℂ) (η : Fin d → ℝ) :
    c₀ * (∏ l : Fin d, Complex.exp (Complex.exp (Complex.I * (η l : ℂ)) * α l)) =
      ∑' r₀ : Fin d → ℕ,
        (c₀ * ∏ l : Fin d, α l ^ r₀ l / ((r₀ l).factorial : ℂ)) *
          Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (r₀ l : ℂ)) := by
  let g : Fin d → ℕ → ℂ := fun l c ↦
    (Complex.exp (Complex.I * (η l : ℂ)) * α l) ^ c / (c.factorial : ℂ)
  have hg_sum : ∀ l : Fin d, Summable fun c : ℕ ↦ ‖g l c‖ := fun l ↦
    (Real.summable_pow_div_factorial ‖α l‖).congr fun c ↦ by
      simp only [g, mul_pow, mul_div_assoc, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
        mul_comm Complex.I (η l : ℂ), Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  have hexp_prod : (∏ l : Fin d, Complex.exp (Complex.exp (Complex.I * (η l : ℂ)) * α l)) =
      ∑' r₀ : Fin d → ℕ, ∏ l : Fin d, g l (r₀ l) := by
    simp_rw [cexp_eq_tsum_div (Complex.exp _ * _)]
    exact TauCeti.prod_tsum_of_summable_norm hg_sum
  rw [hexp_prod, ← tsum_mul_left]
  congr 1
  funext r₀
  simp only [g, mul_assoc]
  congr 1
  rw [show (∏ l : Fin d,
        (Complex.exp (Complex.I * (η l : ℂ)) * α l) ^ r₀ l / ((r₀ l).factorial : ℂ)) =
      (∏ l : Fin d, α l ^ r₀ l / ((r₀ l).factorial : ℂ)) *
        ∏ l : Fin d, Complex.exp (Complex.I * (η l : ℂ)) ^ r₀ l by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [mul_pow]; ring]
  congr 1
  simp_rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conditional characteristic function of `timeSlice · k'` given `{r | reducedTimeSlice r k = q}`
under `ecmPoissonMeasure lam p` for distinct times `k ≠ k'` whenever the conditioning fiber has
nonzero probability. -/
theorem charFun_cond_reducedTimeSlice_ecmPoissonMeasure {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k') {q : Fin (m k - 1) → ℕ}
    (hq : ecmPoissonMeasure lam p {r | reducedTimeSlice r k = q} ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (m k'))) :
    charFun ((((ecmPoissonMeasure lam p)[|{r | reducedTimeSlice r k = q}]).map
        (fun r ↦ timeSlice r k')).map multinomialToEuclidean) ξ =
      Complex.exp (∑ l' : Fin (m k'),
          ((lam * (twoTimeProb p k k').weights (lastCategory p k, l') : ℝ≥0) : ℂ) *
            (Complex.exp (Complex.I * (ξ l' : ℂ)) - 1)) *
        ∏ l : Fin (m k - 1),
          (∑ l' : Fin (m k'),
            ((condTransitionSimplex p k k' (initCategory l)).weights l' : ℂ) *
              Complex.exp (Complex.I * (ξ l' : ℂ))) ^ q l := by
  let μ := ecmPoissonMeasure lam p
  let c₀ : ℂ := Complex.exp ((lam : ℂ) * ((∑ l' : Fin (m k'),
    ((twoTimeProb p k k').weights (lastCategory p k, l') : ℂ) *
      Complex.exp (Complex.I * (ξ l' : ℂ))) - 1))
  let α : Fin (m k - 1) → ℂ := fun l ↦ (lam : ℂ) * ∑ l' : Fin (m k'),
    ((twoTimeProb p k k').weights (initCategory l, l') : ℂ) * Complex.exp (Complex.I * (ξ l' : ℂ))
  let a : (Fin (m k - 1) → ℕ) → ℂ := fun r₀ ↦
    ((μ {r | reducedTimeSlice r k = r₀}).toReal : ℂ) *
      charFun ((((μ[|{r | reducedTimeSlice r k = r₀}]).map
        (fun r ↦ timeSlice r k')).map multinomialToEuclidean)) ξ
  let b : (Fin (m k - 1) → ℕ) → ℂ := fun r₀ ↦
    c₀ * ∏ l : Fin (m k - 1), α l ^ r₀ l / ((r₀ l).factorial : ℂ)
  have ha_sum : Summable fun r₀ ↦ ‖a r₀‖ := by
    have hs_meas : ∀ r₀ : Fin (m k - 1) → ℕ,
        MeasurableSet {r : ECMIndex m → ℕ | reducedTimeSlice r k = r₀} :=
      fun r₀ ↦ measurable_reducedTimeSlice k (MeasurableSet.singleton r₀)
    have hs_disj : Pairwise (Disjoint on
        fun r₀ : Fin (m k - 1) → ℕ ↦ {r : ECMIndex m → ℕ | reducedTimeSlice r k = r₀}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hr₁ hr₂ ↦ hne (hr₁.symm.trans hr₂)
    have hdom : Summable fun r₀ : Fin (m k - 1) → ℕ ↦
        (μ {r | reducedTimeSlice r k = r₀}).toReal := by
      refine (hasSum_integral_iUnion hs_meas hs_disj (f := fun _ ↦ (1 : ℝ)) (μ := μ)
        (by simp)).summable.congr fun r₀ ↦ ?_
      simp [Measure.real]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r₀ ↦ ?_) hdom
    by_cases hr₀ : μ {r | reducedTimeSlice r k = r₀} = 0
    · simp [a, hr₀]
    · have : IsProbabilityMeasure (μ[|{r | reducedTimeSlice r k = r₀}]) :=
        cond_isProbabilityMeasure hr₀
      have : IsProbabilityMeasure
          ((μ[|{r | reducedTimeSlice r k = r₀}]).map (fun r ↦ timeSlice r k')) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_timeSlice k').aemeasurable).mpr
          inferInstance
      have : IsProbabilityMeasure
          (((μ[|{r | reducedTimeSlice r k = r₀}]).map
            (fun r ↦ timeSlice r k')).map multinomialToEuclidean) :=
        (Measure.isProbabilityMeasure_map_iff measurable_multinomialToEuclidean.aemeasurable).mpr
          inferInstance
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (norm_charFun_le_one _)
  have hb_sum : Summable fun r₀ ↦ ‖b r₀‖ := by
    have hb_factor : ∀ l : Fin (m k - 1), Summable fun c : ℕ ↦ ‖α l ^ c / (c.factorial : ℂ)‖ :=
      fun l ↦ (Real.summable_pow_div_factorial ‖α l‖).congr fun c ↦ by
        rw [norm_div, norm_pow, Complex.norm_natCast]
    exact ((TauCeti.summable_norm_prod_of_summable_norm hb_factor).mul_left ‖c₀‖).congr
      fun r₀ ↦ by simp [b]
  have hcoeff := congr_fun (eq_of_tsum_exp_mul_eq ha_sum hb_sum fun η ↦ by
    rw [← joint_reducedTwoTime_tsum_cond lam p k k' ξ η,
      integral_exp_reducedTwoTime_ecmPoissonMeasure lam p hk ξ η,
      prod_cexp_exp_mul_eq_tsum c₀ α η]) q
  let φ : Fin (m k - 1) → ℂ := fun l ↦ ∑ l' : Fin (m k'),
    ((condTransitionSimplex p k k' (initCategory l)).weights l' : ℂ) *
      Complex.exp (Complex.I * (ξ l' : ℂ))
  let r_rate : Fin (m k - 1) → ℝ≥0 := fun l ↦ lam * (oneTimeProb p k).weights (initCategory l)
  have hα : ∀ l : Fin (m k - 1), α l = (r_rate l : ℂ) * φ l := fun l ↦ by
    simp only [α, r_rate, φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [← condTransitionSimplex_weights_mul_oneTimeProb p k k' (initCategory l) l']
    push_cast
    ring
  have hmass_toReal : ((μ {r | reducedTimeSlice r k = q}).toReal : ℂ) =
      ∏ l : Fin (m k - 1),
        Complex.exp (-(r_rate l : ℂ)) * ((r_rate l : ℂ) ^ q l / ((q l).factorial : ℂ)) := by
    have hmap := congr_arg (fun ν ↦ ν {q}) (map_reducedTimeSlice_ecmPoissonMeasure lam p k)
    rw [Measure.map_apply (measurable_reducedTimeSlice k) (MeasurableSet.singleton q),
      Measure.pi_singleton] at hmap
    change ((μ ((fun r ↦ reducedTimeSlice r k) ⁻¹' {q})).toReal : ℂ) = _
    rw [hmap, ENNReal.toReal_prod]
    push_cast
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
    dsimp only [r_rate]
    push_cast
    rw [mul_pow]
    ring
  have hprod_α : (∏ l : Fin (m k - 1), α l ^ q l / ((q l).factorial : ℂ)) =
      ((μ {r | reducedTimeSlice r k = q}).toReal : ℂ) *
        Complex.exp (∑ l : Fin (m k - 1), (r_rate l : ℂ)) * ∏ l : Fin (m k - 1), φ l ^ q l := by
    rw [hmass_toReal, Complex.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [hα l, mul_pow]
    have hcancel : Complex.exp (-(r_rate l : ℂ)) * Complex.exp (r_rate l : ℂ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc
      ((r_rate l : ℂ) ^ q l * φ l ^ q l) / ((q l).factorial : ℂ)
        = (Complex.exp (-(r_rate l : ℂ)) * Complex.exp (r_rate l : ℂ)) *
            (((r_rate l : ℂ) ^ q l / ((q l).factorial : ℂ)) * φ l ^ q l) := by
          rw [hcancel, one_mul, mul_div_right_comm]
      _ = _ := by ring
  have hexp_combine : c₀ * Complex.exp (∑ l : Fin (m k - 1), (r_rate l : ℂ)) =
      Complex.exp (∑ l' : Fin (m k'),
        ((lam * (twoTimeProb p k k').weights (lastCategory p k, l') : ℝ≥0) : ℂ) *
          (Complex.exp (Complex.I * (ξ l' : ℂ)) - 1)) := by
    simp only [c₀, r_rate, ← Complex.exp_add]
    congr 1
    have h1 : (∑ l : Fin (m k - 1), ((oneTimeProb p k).weights (initCategory l) : ℂ)) +
        ∑ l' : Fin (m k'), ((twoTimeProb p k k').weights (lastCategory p k, l') : ℂ) = 1 := by
      have hlast : ∑ l' : Fin (m k'),
          ((twoTimeProb p k k').weights (lastCategory p k, l') : ℂ) =
          ((oneTimeProb p k).weights (lastCategory p k) : ℂ) := by
        exact_mod_cast sum_snd_twoTimeProb_weights p k k' (lastCategory p k)
      have hsplit := sum_univ_eq_sum_initCategory_add_lastCategory p k
        (fun l ↦ ((oneTimeProb p k).weights l : ℂ))
      rw [hlast, ← hsplit]
      exact_mod_cast (oneTimeProb p k).sum_coe_weights
    push_cast
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, eq_sub_of_add_eq h1]
    ring
  have hb_eq : b q = ((μ {r | reducedTimeSlice r k = q}).toReal : ℂ) *
      (Complex.exp (∑ l' : Fin (m k'),
          ((lam * (twoTimeProb p k k').weights (lastCategory p k, l') : ℝ≥0) : ℂ) *
            (Complex.exp (Complex.I * (ξ l' : ℂ)) - 1)) *
        ∏ l : Fin (m k - 1), φ l ^ q l) := by
    simp only [b, hprod_α]
    rw [show c₀ * (((μ {r | reducedTimeSlice r k = q}).toReal : ℂ) *
        Complex.exp (∑ l : Fin (m k - 1), (r_rate l : ℂ)) * ∏ l : Fin (m k - 1), φ l ^ q l) =
      ((μ {r | reducedTimeSlice r k = q}).toReal : ℂ) *
        ((c₀ * Complex.exp (∑ l : Fin (m k - 1), (r_rate l : ℂ))) *
          ∏ l : Fin (m k - 1), φ l ^ q l) by ring, hexp_combine]
  rw [hb_eq] at hcoeff
  exact mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hq, measure_ne_top _ _⟩)) hcoeff

/-- Characteristic function of `ecmPoissonReducedCondMeasure lam p k k' q`. -/
theorem charFun_ecmPoissonReducedCondMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (q : Fin (m k - 1) → ℕ) (ξ : EuclideanSpace ℝ (Fin (m k'))) :
    charFun ((ecmPoissonReducedCondMeasure lam p k k' q).map multinomialToEuclidean) ξ =
      Complex.exp (∑ l' : Fin (m k'),
          ((lam * (twoTimeProb p k k').weights (lastCategory p k, l') : ℝ≥0) : ℂ) *
            (Complex.exp (Complex.I * (ξ l' : ℂ)) - 1)) *
        ∏ l : Fin (m k - 1),
          (∑ l' : Fin (m k'),
            ((condTransitionSimplex p k k' (initCategory l)).weights l' : ℂ) *
              Complex.exp (Complex.I * (ξ l' : ℂ))) ^ q l := by
  let μ₁ : Measure (Fin (m k') → ℕ) := Measure.pi fun l' : Fin (m k') ↦
    poissonMeasure (lam * (twoTimeProb p k k').weights (lastCategory p k, l'))
  let ν : Fin (m k - 1) → Measure (Fin (m k') → ℕ) :=
    fun l ↦ multinomialMeasure (q l) (condTransitionSimplex p k k' (initCategory l))
  have (l : Fin (m k - 1)) : IsProbabilityMeasure (ν l) :=
    isProbabilityMeasure_multinomialMeasure _ _
  let μ₂ : Measure (Fin (m k') → ℕ) := (Measure.pi ν).map (fun z ↦ ∑ l : Fin (m k - 1), z l)
  have : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure (μ₁.map multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff measurable_multinomialToEuclidean.aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure (μ₂.map multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff measurable_multinomialToEuclidean.aemeasurable).mpr
      inferInstance
  have hmap_conv : (μ₁ ∗ μ₂).map multinomialToEuclidean =
      (μ₁.map multinomialToEuclidean) ∗ (μ₂.map multinomialToEuclidean) := by
    rw [Measure.conv, Measure.conv,
      Measure.map_prod_map μ₁ μ₂ measurable_multinomialToEuclidean
        measurable_multinomialToEuclidean,
      Measure.map_map measurable_multinomialToEuclidean (measurable_of_countable _),
      Measure.map_map (by fun_prop) (measurable_of_countable _)]
    congr 1
    funext x
    ext l'
    simp [multinomialToEuclidean_apply]
  rw [ecmPoissonReducedCondMeasure_def, hmap_conv, charFun_conv,
    charFun_map_multinomialToEuclidean_pi_poissonMeasure]
  congr 1
  have hsum_meas : Measurable (fun z : Fin (m k - 1) → Fin (m k') → ℕ ↦
      ∑ l : Fin (m k - 1), z l) := Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l
  rw [Measure.map_map measurable_multinomialToEuclidean hsum_meas, charFun_apply,
    integral_map (measurable_multinomialToEuclidean.comp hsum_meas).aemeasurable (by fun_prop)]
  let g : Fin (m k - 1) → (Fin (m k') → ℕ) → ℂ :=
    fun l v ↦ Complex.exp ((⟪multinomialToEuclidean v, ξ⟫ : ℂ) * Complex.I)
  have hpoint : ∀ z : Fin (m k - 1) → Fin (m k') → ℕ,
      Complex.exp ((⟪multinomialToEuclidean (∑ l : Fin (m k - 1), z l), ξ⟫ : ℂ) * Complex.I) =
        ∏ l : Fin (m k - 1), g l (z l) := by
    intro z
    simp only [g]
    rw [real_inner_comm, inner_multinomialToEuclidean]
    simp_rw [Finset.sum_apply, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun l _ ↦ by
      rw [real_inner_comm, inner_multinomialToEuclidean]
      push_cast
      rfl
  simp_rw [Function.comp_apply, hpoint]
  rw [integral_fintype_prod_eq_prod g]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← charFun_map_multinomialToEuclidean_multinomialMeasure (q l)
      (condTransitionSimplex p k k' (initCategory l)) ξ,
    charFun_apply, integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]

/-- Elementary conditional distribution of `timeSlice · k'` given `{r | reducedTimeSlice r k = q}`
under `ecmPoissonMeasure lam p` for `k ≠ k'` (valid for general `m`, including `2 ≤ m k`): whenever
the conditioning fiber has nonzero probability, the conditional law equals
`ecmPoissonReducedCondMeasure lam p k k' q`. -/
theorem cond_reducedTimeSlice_ecmPoissonMeasure {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {k k' : Fin n} (hk : k ≠ k') {q : Fin (m k - 1) → ℕ}
    (hq : ecmPoissonMeasure lam p {r | reducedTimeSlice r k = q} ≠ 0) :
    ((ecmPoissonMeasure lam p)[|{r | reducedTimeSlice r k = q}]).map (fun r ↦ timeSlice r k') =
      ecmPoissonReducedCondMeasure lam p k k' q := by
  have hprob : IsProbabilityMeasure ((ecmPoissonMeasure lam p)[|{r | reducedTimeSlice r k = q}]) :=
    cond_isProbabilityMeasure hq
  have : IsProbabilityMeasure
      (((ecmPoissonMeasure lam p)[|{r | reducedTimeSlice r k = q}]).map
        (fun r ↦ timeSlice r k')) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_timeSlice k').aemeasurable).mpr hprob
  apply eq_of_charFun_multinomialToEuclidean
  ext ξ
  rw [charFun_cond_reducedTimeSlice_ecmPoissonMeasure hk hq ξ,
    charFun_ecmPoissonReducedCondMeasure]

/-- Random-variable elementary conditional distribution of `fun ω ↦ timeSlice (Q ω) k'` given
`{ω | reducedTimeSlice (Q ω) k = q}` for `k ≠ k'` whenever
`P {ω | reducedTimeSlice (Q ω) k = q} ≠ 0`. -/
theorem cond_reducedTimeSlice_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) {q : Fin (m k - 1) → ℕ}
    (hq : P {ω | reducedTimeSlice (Q ω) k = q} ≠ 0) :
    (P[|{ω | reducedTimeSlice (Q ω) k = q}]).map (fun ω ↦ timeSlice (Q ω) k') =
      ecmPoissonReducedCondMeasure lam p k k' q := by
  have hA : MeasurableSet {r : ECMIndex m → ℕ | reducedTimeSlice r k = q} :=
    measurable_reducedTimeSlice k (MeasurableSet.singleton q)
  have hq_ecm : ecmPoissonMeasure lam p {r | reducedTimeSlice r k = q} ≠ 0 := by
    rwa [← hQ.measure_eq hA]
  rw [cond_map_of_hasLaw hQ (measurable_reducedTimeSlice k) (measurable_timeSlice k') q,
    cond_reducedTimeSlice_ecmPoissonMeasure hk hq_ecm]

/-- Regular conditional distribution of `timeSlice · k'` given `reducedTimeSlice · k` under
`ecmPoissonMeasure lam p` for distinct times `k ≠ k'` (valid for general `m`, including `2 ≤ m k`).
-/
theorem condDistrib_reducedTimeSlice_ecmPoissonMeasure (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k') :
    condDistrib (fun r ↦ timeSlice r k') (fun r ↦ reducedTimeSlice r k)
        (ecmPoissonMeasure lam p) =ᵐ[
      (ecmPoissonMeasure lam p).map (fun r ↦ reducedTimeSlice r k)]
      ecmPoissonReducedCondKernel lam p k k' :=
  condDistrib_of_cond_discrete (measurable_reducedTimeSlice k) (measurable_timeSlice k') _
    fun _ hq ↦ cond_reducedTimeSlice_ecmPoissonMeasure hk hq

/-- Regular conditional distribution of `fun ω ↦ timeSlice (Q ω) k'` given
`fun ω ↦ reducedTimeSlice (Q ω) k` for any random arrangement `Q` with law
`ecmPoissonMeasure lam p` and distinct times `k ≠ k'` (valid for general `m`, including `2 ≤ m k`).
-/
theorem condDistrib_reducedTimeSlice_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) :
    condDistrib (fun ω ↦ timeSlice (Q ω) k') (fun ω ↦ reducedTimeSlice (Q ω) k) P =ᵐ[
      P.map (fun ω ↦ reducedTimeSlice (Q ω) k)]
      ecmPoissonReducedCondKernel lam p k k' :=
  condDistrib_of_hasLaw_eq hQ (measurable_reducedTimeSlice k) (measurable_timeSlice k')
    (condDistrib_reducedTimeSlice_ecmPoissonMeasure lam p hk)

/-! ### 4. First and Second Moments and Covariance Structure -/

/-- Every coordinate `fun q ↦ (q i : ℝ)` belongs to `L²(ecmPoissonMeasure lam p)`. -/
theorem memLp_eval_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (i : ECMIndex m) :
    MemLp (fun q : ECMIndex m → ℕ ↦ (q i : ℝ)) 2 (ecmPoissonMeasure lam p) := by
  rcases i with ⟨k, l⟩
  have hmp : MeasurePreserving (fun q : ECMIndex m → ℕ ↦ (q ⟨k, l⟩ : ℝ))
      (ecmPoissonMeasure lam p) Po(ℝ, lam * (oneTimeProb p k).weights l) := by
    refine ⟨measurable_of_countable _, ?_⟩
    have hlaw := hasLaw_component_of_hasLaw_ecmPoissonMeasure l
      (HasLaw.id (μ := ecmPoissonMeasure lam p))
    dsimp only [id_eq] at hlaw
    change (ecmPoissonMeasure lam p).map ((Nat.cast : ℕ → ℝ) ∘ fun q ↦ q ⟨k, l⟩) = _
    rw [← Measure.map_map (by fun_prop) (measurable_of_countable _), hlaw.map_eq]
  exact (memLp_id_map_cast_poissonMeasure
    (lam * (oneTimeProb p k).weights l) 2).comp_measurePreserving hmp

/-- The Euclidean pushforward of `ecmPoissonMeasure lam p` has finite second moment. -/
theorem memLp_id_map_multinomialToEuclidean_ecmPoissonMeasure (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    MemLp id 2 ((ecmPoissonMeasure lam p).map multinomialToEuclidean) := by
  rw [(measurableEmbedding_multinomialToEuclidean (ι := ECMIndex m)).memLp_map_measure_iff]
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
  have hnorm : ∀ q : ECMIndex m → ℕ,
      ‖(id ∘ multinomialToEuclidean) q‖ ^ 2 = ∑ i : ECMIndex m, ((q i : ℝ)) ^ 2 :=
    fun q ↦ by simp [EuclideanSpace.norm_sq_eq, multinomialToEuclidean_apply]
  simp_rw [hnorm]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (memLp_eval_ecmPoissonMeasure lam p i).integrable_sq

/-- Expectation of component `⟨k, l⟩` under `ecmPoissonMeasure lam p`. -/
theorem integral_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k : Fin n) (l : Fin (m k)) :
    ∫ q, (q ⟨k, l⟩ : ℝ) ∂ecmPoissonMeasure lam p =
      (lam : ℝ) * ((oneTimeProb p k).weights l : ℝ) := by
  have hlaw := hasLaw_component_of_hasLaw_ecmPoissonMeasure l
    (HasLaw.id (μ := ecmPoissonMeasure lam p))
  dsimp only [id_eq] at hlaw
  have h := integral_natCast_poissonMeasure (lam * (oneTimeProb p k).weights l)
  rw [← hlaw.map_eq, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)] at h
  simpa only [NNReal.coe_mul] using h

/-- Expectation of `Q ω ⟨k, l⟩` for any random arrangement `Q` with law `ecmPoissonMeasure lam p`.
-/
theorem integral_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) (k : Fin n) (l : Fin (m k)) :
    ∫ ω, (Q ω ⟨k, l⟩ : ℝ) ∂P = (lam : ℝ) * ((oneTimeProb p k).weights l : ℝ) := by
  rw [← integral_ecmPoissonMeasure lam p k l, ← hQ.map_eq,
    integral_map hQ.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

/-- Euclidean mean vector of `(ecmPoissonMeasure lam p).map multinomialToEuclidean`. -/
theorem integral_id_map_multinomialToEuclidean_ecmPoissonMeasure (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ z, z ∂(ecmPoissonMeasure lam p).map multinomialToEuclidean =
      (EuclideanSpace.equiv (ECMIndex m) ℝ).symm
        (fun i ↦ (lam : ℝ) * ((oneTimeProb p i.1).weights i.2 : ℝ)) := by
  have hmem := memLp_id_map_multinomialToEuclidean_ecmPoissonMeasure lam p
  have hint : Integrable (fun z : EuclideanSpace ℝ (ECMIndex m) ↦ z)
      ((ecmPoissonMeasure lam p).map multinomialToEuclidean) :=
    (hmem.integrable one_le_two).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  ext ⟨k, l⟩
  rw [eval_integral_piLp (fun j ↦ hint.eval_piLp j) ⟨k, l⟩,
    integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]
  simp [integral_ecmPoissonMeasure]

/-- Non-centered cross-time second moment `∫ q, q ⟨k, l⟩ * q ⟨k', l'⟩ ∂ecmPoissonMeasure lam p` for
distinct times `k ≠ k'`, proved by conditioning on `N ~ poissonMeasure lam`. -/
theorem integral_mul_ecmPoissonMeasure_diff_time (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    {k k' : Fin n} (hk : k ≠ k') (l : Fin (m k)) (l' : Fin (m k')) :
    ∫ q, (q ⟨k, l⟩ : ℝ) * (q ⟨k', l'⟩ : ℝ) ∂ecmPoissonMeasure lam p =
      (lam : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) +
        (lam : ℝ) ^ 2 * ((oneTimeProb p k).weights l : ℝ) *
          ((oneTimeProb p k').weights l' : ℝ) := by
  have hint : Integrable (fun q : ECMIndex m → ℕ ↦ (q ⟨k, l⟩ : ℝ) * (q ⟨k', l'⟩ : ℝ))
      (ecmPoissonMeasure lam p) :=
    (memLp_eval_ecmPoissonMeasure lam p ⟨k, l⟩).integrable_mul
      (memLp_eval_ecmPoissonMeasure lam p ⟨k', l'⟩)
  rw [ecmPoissonMeasure_def] at hint ⊢
  rw [Measure.integral_bind (measurable_of_countable _).aemeasurable hint]
  simp_rw [integral_mul_ecmMeasure_diff_time _ p hk l l']
  have hint1 : Integrable (fun N : ℕ ↦ (N : ℝ)) (poissonMeasure lam) := by
    simpa using integrable_natCast_rpow_poissonMeasure lam (p := 1) zero_le_one
  have hint2 : Integrable (fun N : ℕ ↦ (N : ℝ) ^ 2) (poissonMeasure lam) := by
    simpa using integrable_natCast_rpow_poissonMeasure lam (p := 2) zero_le_two
  have hint_sub : Integrable (fun N : ℕ ↦ (N : ℝ) ^ 2 - (N : ℝ)) (poissonMeasure lam) :=
    Integrable.sub hint2 hint1
  have hsq : ∫ N : ℕ, (N : ℝ) ^ 2 ∂poissonMeasure lam = (lam : ℝ) ^ 2 + (lam : ℝ) := by
    have h := integral_sq_map_cast_poissonMeasure lam
    rwa [integral_map (by fun_prop) (by fun_prop)] at h
  have hrewrite : (fun N : ℕ ↦
      (N : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) +
        (N : ℝ) * ((N : ℝ) - 1) * ((oneTimeProb p k).weights l : ℝ) *
          ((oneTimeProb p k').weights l' : ℝ)) =
      fun N : ℕ ↦
        (N : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) +
          ((N : ℝ) ^ 2 - (N : ℝ)) * (((oneTimeProb p k).weights l : ℝ) *
            ((oneTimeProb p k').weights l' : ℝ)) := by
    funext N
    ring
  rw [hrewrite, integral_add (hint1.mul_const _) (hint_sub.mul_const _),
    integral_mul_const, integral_mul_const, integral_sub hint2 hint1,
    integral_natCast_poissonMeasure, hsq]
  ring

/-- Random-variable version of the non-centered cross-time second moment under
`ecmPoissonMeasure lam p` for `k ≠ k'`. -/
theorem integral_mul_of_hasLaw_ecmPoissonMeasure_diff_time {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) (l : Fin (m k)) (l' : Fin (m k')) :
    ∫ ω, (Q ω ⟨k, l⟩ : ℝ) * (Q ω ⟨k', l'⟩ : ℝ) ∂P =
      (lam : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) +
        (lam : ℝ) ^ 2 * ((oneTimeProb p k).weights l : ℝ) *
          ((oneTimeProb p k').weights l' : ℝ) := by
  rw [← integral_mul_ecmPoissonMeasure_diff_time lam p hk l l', ← hQ.map_eq,
    integral_map hQ.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

/-- Same-time covariance between categories `l` and `l'` at time `k` under
`ecmPoissonMeasure lam p`. -/
theorem covariance_ecmPoissonMeasure_same_time (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (k : Fin n) (l l' : Fin (m k)) :
    cov[fun q ↦ (q ⟨k, l⟩ : ℝ), fun q ↦ (q ⟨k, l'⟩ : ℝ); ecmPoissonMeasure lam p] =
      if l = l' then (lam : ℝ) * ((oneTimeProb p k).weights l : ℝ) else 0 := by
  by_cases hll : l = l'
  · subst hll
    simp only [↓reduceIte, covariance_self (measurable_of_countable _).aemeasurable]
    have hlaw := hasLaw_component_of_hasLaw_ecmPoissonMeasure l
      (HasLaw.id (μ := ecmPoissonMeasure lam p))
    dsimp only [id_eq] at hlaw
    have h := variance_natCast_poissonMeasure (lam * (oneTimeProb p k).weights l)
    rw [← hlaw.map_eq, variance_map (by fun_prop) (measurable_of_countable _).aemeasurable] at h
    simpa only [Function.comp_def, NNReal.coe_mul] using h
  · simp only [hll, ↓reduceIte]
    have hind := (iIndepFun_timeSlice_of_hasLaw_ecmPoissonMeasure (k := k)
      (HasLaw.id (μ := ecmPoissonMeasure lam p))).indepFun hll
    dsimp only [id_eq] at hind
    exact (hind.comp (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurable_of_countable (Nat.cast : ℕ → ℝ))).covariance_eq_zero
      (memLp_eval_ecmPoissonMeasure lam p ⟨k, l⟩)
      (memLp_eval_ecmPoissonMeasure lam p ⟨k, l'⟩)

/-- Cross-time covariance between categories `l` at time `k` and `l'` at time `k'` under
`ecmPoissonMeasure lam p` for distinct times `k ≠ k'`. -/
theorem covariance_ecmPoissonMeasure_diff_time (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    {k k' : Fin n} (hk : k ≠ k') (l : Fin (m k)) (l' : Fin (m k')) :
    cov[fun q ↦ (q ⟨k, l⟩ : ℝ), fun q ↦ (q ⟨k', l'⟩ : ℝ); ecmPoissonMeasure lam p] =
      (lam : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ) := by
  rw [covariance_eq_sub (memLp_eval_ecmPoissonMeasure lam p ⟨k, l⟩)
      (memLp_eval_ecmPoissonMeasure lam p ⟨k', l'⟩),
    integral_ecmPoissonMeasure, integral_ecmPoissonMeasure]
  change (∫ q, (q ⟨k, l⟩ : ℝ) * (q ⟨k', l'⟩ : ℝ) ∂ecmPoissonMeasure lam p) - _ = _
  rw [integral_mul_ecmPoissonMeasure_diff_time lam p hk l l']
  ring

/-- Unified covariance formula between arbitrary indices `i, j : ECMIndex m` under
`ecmPoissonMeasure lam p`. -/
theorem covariance_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (i j : ECMIndex m) :
    cov[fun q ↦ (q i : ℝ), fun q ↦ (q j : ℝ); ecmPoissonMeasure lam p] =
      if i.1 = j.1 then
        if i.2.1 = j.2.1 then (lam : ℝ) * ((oneTimeProb p i.1).weights i.2 : ℝ) else 0
      else
        (lam : ℝ) * ((twoTimeProb p i.1 j.1).weights (i.2, j.2) : ℝ) := by
  rcases i with ⟨k, l⟩
  rcases j with ⟨k', l'⟩
  by_cases hk : k = k'
  · subst hk
    simp only [↓reduceIte, Fin.val_inj, covariance_ecmPoissonMeasure_same_time]
  · simp only [hk, ↓reduceIte, covariance_ecmPoissonMeasure_diff_time lam p hk l l']

/-- Unified covariance formula for any random arrangement `Q` with law `ecmPoissonMeasure lam p`. -/
theorem covariance_of_hasLaw_ecmPoissonMeasure {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → ECMIndex m → ℕ}
    (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) (i j : ECMIndex m) :
    cov[fun ω ↦ (Q ω i : ℝ), fun ω ↦ (Q ω j : ℝ); P] =
      if i.1 = j.1 then
        if i.2.1 = j.2.1 then (lam : ℝ) * ((oneTimeProb p i.1).weights i.2 : ℝ) else 0
      else
        (lam : ℝ) * ((twoTimeProb p i.1 j.1).weights (i.2, j.2) : ℝ) := by
  rw [← covariance_ecmPoissonMeasure lam p i j, ← hQ.map_eq,
    covariance_map (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable hQ.aemeasurable]
  rfl

/-- Explicit `(i, j)` entry of the covariance matrix of
`(ecmPoissonMeasure lam p).map multinomialToEuclidean`. -/
theorem covMatrix_map_ecmPoissonMeasure_apply (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m))
    (i j : ECMIndex m) :
    TauCeti.covMatrix ((ecmPoissonMeasure lam p).map multinomialToEuclidean) i j =
      if i.1 = j.1 then
        if i.2.1 = j.2.1 then (lam : ℝ) * ((oneTimeProb p i.1).weights i.2 : ℝ) else 0
      else
        (lam : ℝ) * ((twoTimeProb p i.1 j.1).weights (i.2, j.2) : ℝ) := by
  rw [TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) measurable_multinomialToEuclidean.aemeasurable]
  simpa only [Function.comp_def, multinomialToEuclidean_apply] using
    covariance_ecmPoissonMeasure lam p i j

/-- Linear scaling in Poisson size rate `lam` of the Euclidean covariance matrix of
`ecmPoissonMeasure lam p`. -/
theorem covMatrix_map_ecmPoissonMeasure (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) :
    TauCeti.covMatrix ((ecmPoissonMeasure lam p).map multinomialToEuclidean) =
      (lam : ℝ) • TauCeti.covMatrix ((ecmPoissonMeasure 1 p).map multinomialToEuclidean) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, covMatrix_map_ecmPoissonMeasure_apply, NNReal.coe_one,
    one_mul]
  split_ifs <;> ring

end ECMPoisson

end Papers.arxiv_2505_20151

end

end
