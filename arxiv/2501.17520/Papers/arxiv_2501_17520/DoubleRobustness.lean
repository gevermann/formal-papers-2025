module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.ConditionalSampling
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Nonparametric Double Robustness and Finite-Training Quadratic Bias (`arXiv:2501.17520`)
Asymptotic relevance, CPI double robustness under `H_0`, CPI/LOCO quadratic bias,
counterexamples, and a bivariate Gaussian witness (`arXiv:2501.17520`).
- Sec. 3.2 & App. D.1, D.3, D.4 (`aistat_sobol-CPI.tex`): lines 359–417, 847–864, 954–1025.
- `README.md#formalization-notes`: joint `(Xtilde', Y) →^L (Xtilde, Y)` (855 vs. 369); bounded
  `mHat_n(x_i)` or uniform continuity (857); `+ ψ_TSI(j, P_0)` in LOCO bias (414 vs. 1023).
-/

@[expose] public section
namespace Papers.arxiv_2501_17520
open MeasureTheory Filter ProbabilityTheory BoundedContinuousFunction
open scoped ENNReal Function NNReal RealInnerProductSpace Topology
local instance instIsProbabilityMeasureBivariateGaussian : IsProbabilityMeasure
  bivariateGaussianMeasure := hasLaw_fst_bivariateGaussianMeasure.isProbabilityMeasure

/-! ### 1. Asymptotic relevance and general CPI empirical estimator -/
section AsymptoticRelevance
variable {ι Ω : Type*}
/-- Asymptotic relevance of a predictor sequence `mHat` with respect to coordinate `j`. -/
def IsAsymptoticallyRelevant [MeasurableSpace Ω] (P : Measure Ω) (j : ι) (mHat : ℕ → Ω →
  EuclideanSpace ℝ ι → ℝ) : Prop := ∀ (ε : ℝ), 0 < ε → ∀ (x : EuclideanSpace ℝ ι) (s : ℝ), ∀ᵐ ω
  ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, |mHat n ω x - mHat n ω (updateCoord j x s)| ≤ ε

/-- Definitional equality for `IsAsymptoticallyRelevant`. -/
theorem isAsymptoticallyRelevant_def [MeasurableSpace Ω] (P : Measure Ω) (j : ι) (mHat : ℕ → Ω →
    EuclideanSpace ℝ ι → ℝ) : IsAsymptoticallyRelevant P j mHat = (∀ (ε : ℝ), 0 < ε → ∀ (x :
    EuclideanSpace ℝ ι) (s : ℝ), ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, |mHat n ω x - mHat n ω (updateCoord
    j x s)| ≤ ε) := rfl

/-- Characterization of `IsAsymptoticallyRelevant`. -/
@[simp, grind =] theorem isAsymptoticallyRelevant_iff [MeasurableSpace Ω] (P : Measure Ω) (j : ι)
    (mHat : ℕ → Ω → EuclideanSpace ℝ ι → ℝ) : IsAsymptoticallyRelevant P j mHat ↔ ∀ (ε : ℝ), 0 < ε
    → ∀ (x : EuclideanSpace ℝ ι) (s : ℝ), ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, |mHat n ω x - mHat n ω
    (updateCoord j x s)| ≤ ε := Iff.rfl

/-- Equivalence of `IsAsymptoticallyRelevant` with almost-sure convergence to zero at `(x, s)`. -/
theorem isAsymptoticallyRelevant_iff_ae_tendsto [MeasurableSpace Ω] (P : Measure Ω) (j : ι)
    (mHat : ℕ → Ω → EuclideanSpace ℝ ι → ℝ) : IsAsymptoticallyRelevant P j mHat ↔
    ∀ (x : EuclideanSpace ℝ ι) (s : ℝ), ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ mHat n ω x - mHat n ω (updateCoord j x s)) atTop (𝓝 0) := by
  refine ⟨fun hAR x s ↦ ?_, fun hT ε hε x s ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ hAR (1 / ((k : ℝ) + 1)) (by positivity) x s] with
      ω hω
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    obtain ⟨n₀, hn₀⟩ := hω k; refine ⟨n₀, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
    exact (hn₀ n hn).trans_lt ((div_lt_iff₀ (by positivity)).mpr
      (by linarith [(div_lt_iff₀ hε).mp hk]))
  · filter_upwards [hT x s] with ω hω; obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hω ε hε
    exact ⟨n₀, fun n hn ↦ by simpa [Real.dist_eq] using (hn₀ n hn).le⟩

/-- Empirical CPI estimator for a general conditional-sampler test array `xTildePrime`. -/
noncomputable def generalCpiEstimator {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ) (x
  xTildePrime : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (ℓ
  (mHat (xTildePrime i)) (y i) - ℓ (mHat (x i)) (y i))

/-- Definitional equality for `generalCpiEstimator`. -/
theorem generalCpiEstimator_def {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ) (x
    xTildePrime : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) : generalCpiEstimator ℓ mHat x
    xTildePrime y = (1 / (n : ℝ)) * ∑ i : Fin n, (ℓ (mHat (xTildePrime i)) (y i) - ℓ (mHat (x i))
    (y i)) := rfl

/-- `cpiEstimator` is `generalCpiEstimator` at `xTildePrime i = cpiSample j νHat (x i) (x' i)`. -/
theorem cpiEstimator_eq_generalCpiEstimator {n : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace
  ℝ ι → ℝ) (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) (x x' : Fin n → EuclideanSpace ℝ ι) (y :
  Fin n → ℝ) : cpiEstimator j ℓ mHat νHat x x' y = generalCpiEstimator ℓ mHat x (fun i ↦ cpiSample
  j νHat (x i) (x' i)) y := cpiEstimator_def j ℓ mHat νHat x x' y
end AsymptoticRelevance
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E2Sub := EuclideanSpace ℝ {l : Fin 2 // l ≠ 0}
private lemma comap_dropCoord_le {ι Ω : Type*} (j : ι) (X : Ω → EuclideanSpace ℝ ι) :
    MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ≤
    MeasurableSpace.comap X inferInstance := by
  change MeasurableSpace.comap (dropCoord j ∘ X) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_dropCoord j).comap_le
private lemma memLp_coord_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → E2} (hV :
  MemLp V 2 P) (i : Fin 2) : MemLp (fun ω ↦ V ω i) 2 P := ((EuclideanSpace.proj i : E2 →L[ℝ]
  ℝ).comp_memLp' hV).ae_eq (.of_forall fun _ ↦ rfl)
private lemma bivariateGaussian_nu_eq (z : E2Sub) : gaussianCoordRegMean 0 0 bivariateGaussianCov
    z = gaussianCoordRegSlope 0 bivariateGaussianCov ⟨1, by decide⟩ * z ⟨1, by decide⟩ := by
  rw [gaussianCoordRegMean_zero_eq_dotProduct]
  have huniv : (Finset.univ : Finset {l : Fin 2 // l ≠ 0}) = {⟨1, by decide⟩} := by
    ext a; fin_cases a; simp
  simp [dotProduct, huniv, mul_comm]

/-! ### 2. Double robustness — Branch 1 (valid conditional sampler) -/
section ValidSamplerBranch
variable {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
/-- Vanishing CPI expected loss difference under `(Xp_r, Y) →^L (Xt, Y)` and `(Xt, Y) ~ (X, Y)`. -/
theorem tendsto_integral_cpi_zero_of_tendstoInDistribution {X Xt : Ω → EuclideanSpace ℝ ι} {Xp : ℕ
    → Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {ℓ : ℝ → ℝ → ℝ} {mHat : EuclideanSpace ℝ ι → ℝ} (hX :
    Measurable X) (hY : Measurable Y) (hIdNull : IdentDistrib (fun ω ↦ (Xt ω, Y ω)) (fun ω ↦ (X ω,
    Y ω)) P P) (hmHat : Continuous mHat) (hℓCont : Continuous fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (hℓBound
    : ∃ B : ℝ, ∀ a b : ℝ, |ℓ a b| ≤ B) (hDist : TendstoInDistribution (fun r ω ↦ (Xp r ω, Y ω))
    atTop (fun ω ↦ (Xt ω, Y ω)) (fun _ ↦ P) P) : Tendsto (fun r ↦ ∫ ω, (ℓ (mHat (Xp r ω)) (Y ω) -
    ℓ (mHat (X ω)) (Y ω)) ∂P) atTop (𝓝 0) := by
  let _ := Fintype.ofFinite ι; obtain ⟨B, hB⟩ := hℓBound
  let g : EuclideanSpace ℝ ι × ℝ → ℝ := fun p ↦ ℓ (mHat p.1) p.2
  have hgCont : Continuous g := hℓCont.comp (hmHat.prodMap continuous_id)
  have hgB : ∀ p, |g p| ≤ |B| := fun _ ↦ (hB _ _).trans (le_abs_self B)
  let G : (EuclideanSpace ℝ ι × ℝ) →ᵇ ℝ := mkOfBound ⟨g, hgCont⟩ (2 * |B|) fun p q ↦ by
    dsimp; rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hgB p, hgB q])
  have hPort := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hDist.forall_aemeasurable hDist.aemeasurable_limit).mp hDist G
  have hNullEq : (∫ ω, g (Xt ω, Y ω) ∂P) = ∫ ω, g (X ω, Y ω) ∂P :=
    (hIdNull.comp hgCont.measurable).integral_eq
  change Tendsto (fun r ↦ ∫ ω, g (Xp r ω, Y ω) ∂P) atTop (𝓝 (∫ ω, g (Xt ω, Y ω) ∂P)) at hPort
  rw [hNullEq] at hPort; have hSub := hPort.sub_const (∫ ω, g (X ω, Y ω) ∂P); rw [sub_self] at hSub
  have hInt : ∀ {f : Ω → EuclideanSpace ℝ ι × ℝ}, AEMeasurable f P → Integrable (fun ω ↦ g (f ω))
    P := fun hf ↦ Integrable.of_bound (hgCont.measurable.comp_aemeasurable hf).aestronglyMeasurable
    |B| (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hgB _))
  exact hSub.congr fun r ↦ (integral_sub (hInt (hDist.forall_aemeasurable r)) (hInt (hX.prodMk
    hY).aemeasurable)).symm

/-- Strong-law test convergence and vanishing population limit for `generalCpiEstimator`. -/
theorem ae_tendsto_generalCpiEstimator_of_sampler {X Xt : ℕ → Ω → EuclideanSpace ℝ ι} {Xp : ℕ → ℕ
    → Ω → EuclideanSpace ℝ ι} {Y : ℕ → Ω → ℝ} {ℓ : ℝ → ℝ → ℝ} {mHat : EuclideanSpace ℝ ι → ℝ} (hX
    : ∀ i, Measurable (X i)) (hXp : ∀ r i, Measurable (Xp r i)) (hY : ∀ i, Measurable (Y i))
    (hIdNull : IdentDistrib (fun ω ↦ (Xt 0 ω, Y 0 ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) (hmHat :
    Continuous mHat) (hℓCont : Continuous fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (hℓBound : ∃ B : ℝ, ∀ a b :
    ℝ, |ℓ a b| ≤ B) (hIndepTest : ∀ r, Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, Xp r i ω, Y i
    ω))) (hIdTest : ∀ r i, IdentDistrib (fun ω ↦ (X i ω, Xp r i ω, Y i ω)) (fun ω ↦ (X 0 ω, Xp r 0
    ω, Y 0 ω)) P P) (hDist : TendstoInDistribution (fun r ω ↦ (Xp r 0 ω, Y 0 ω)) atTop (fun ω ↦
    (Xt 0 ω, Y 0 ω)) (fun _ ↦ P) P) :
    let μ := fun r ↦ ∫ ω, (ℓ (mHat (Xp r 0 ω)) (Y 0 ω) - ℓ (mHat (X 0 ω)) (Y 0 ω)) ∂P
    (∀ᵐ ω ∂P, ∀ r : ℕ, Tendsto (fun nTest : ℕ ↦ generalCpiEstimator ℓ mHat (fun i : Fin nTest ↦ X
      i ω) (fun i ↦ Xp r i ω) (fun i ↦ Y i ω)) atTop (𝓝 (μ r))) ∧ Tendsto μ atTop (𝓝 0) := by
  intro μ; obtain ⟨B, hB⟩ := hℓBound; refine ⟨ae_all_iff.mpr fun r ↦ ?_,
    tendsto_integral_cpi_zero_of_tendstoInDistribution (hX 0) (hY 0) hIdNull hmHat hℓCont ⟨B, hB⟩
    hDist⟩
  let φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ → ℝ := fun q ↦ ℓ (mHat q.2.1) q.2.2 - ℓ
    (mHat q.1) q.2.2
  have hφCont : Continuous φ := (hℓCont.comp ((hmHat.comp (continuous_fst.comp
    continuous_snd)).prodMk (continuous_snd.comp continuous_snd))).sub (hℓCont.comp ((hmHat.comp
    continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  let Z : ℕ → Ω → ℝ := fun i ω ↦ φ (X i ω, Xp r i ω, Y i ω)
  have hZ0Int : Integrable (Z 0) P := Integrable.of_bound (hφCont.measurable.comp ((hX 0).prodMk
    ((hXp r 0).prodMk (hY 0)))).aestronglyMeasurable (2 * |B|) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by
        linarith [(hB (mHat (Xp r 0 ω)) (Y 0 ω)).trans (le_abs_self B),
          (hB (mHat (X 0 ω)) (Y 0 ω)).trans (le_abs_self B)]))
  filter_upwards [ProbabilityTheory.strong_law_ae Z hZ0Int (fun i₁ i₂ hne ↦ (hIndepTest r
    hne).comp hφCont.measurable hφCont.measurable) (fun i ↦ (hIdTest r i).comp hφCont.measurable)]
    with ω hω
  exact hω.congr fun nTest ↦ by
    rw [generalCpiEstimator_def, smul_eq_mul, one_div (nTest : ℝ),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) nTest]

/-- `L²` consistency of `νHat_r` yields joint law convergence of `cpiSample` and zero CPI limit. -/
theorem tendsto_integral_cpiSample_zero_of_consistent_nu [StandardBorelSpace Ω] {X X' : Ω →
    EuclideanSpace ℝ ι} {Y : Ω → ℝ} {j : ι} {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {νHat : ℕ
    → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {ℓ : ℝ → ℝ → ℝ} {mHat : EuclideanSpace ℝ ι → ℝ} (hInn
    : HasAdditiveInnovation P X j ν) (hId : IdentDistrib X X' P P) (hIndep : IndepFun (fun ω ↦ (X
    ω, Y ω)) X' P) (hX : Measurable X) (hX' : Measurable X') (hY : Measurable Y) (hCI : (fun ω ↦ X
    ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω), (measurable_dropCoord j).comp hX; P] Y) (hmHat : Continuous
    mHat) (hℓCont : Continuous fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (hℓBound : ∃ B : ℝ, ∀ a b : ℝ, |ℓ a b| ≤
    B) (hνHat : ∀ r, Measurable (νHat r)) (hνMem : ∀ r, MemLp (fun ω ↦ νHat r (dropCoord j (X ω))
    - ν (dropCoord j (X ω))) 2 P) (hνTendsto : Tendsto (fun r ↦ ∫ ω, (νHat r (dropCoord j (X ω)) -
    ν (dropCoord j (X ω))) ^ 2 ∂P) atTop (𝓝 0)) : TendstoInDistribution (fun r ω ↦ (cpiSample j
    (νHat r) (X ω) (X' ω), Y ω)) atTop (fun ω ↦ (cpiSample j ν (X ω) (X' ω), Y ω)) (fun _ ↦ P) P ∧
    Tendsto (fun r ↦ ∫ ω, (ℓ (mHat (cpiSample j (νHat r) (X ω) (X' ω))) (Y ω) - ℓ (mHat (X ω)) (Y
    ω)) ∂P) atTop (𝓝 0) := by
  let _ := Fintype.ofFinite ι
  let d := fun r ω ↦ νHat r (dropCoord j (X ω)) - ν (dropCoord j (X ω))
  let d' := fun r ω ↦ νHat r (dropCoord j (X' ω)) - ν (dropCoord j (X' ω))
  have hdId : ∀ r, IdentDistrib (d r) (d' r) P P := fun r ↦ hId.comp (((hνHat r).comp
    (measurable_dropCoord j)).sub (hInn.1.comp (measurable_dropCoord j)))
  have hd'Mem : ∀ r, MemLp (d' r) 2 P := fun r ↦ (hdId r).memLp_snd (hνMem r)
  have hInMeas : TendstoInMeasure P (fun r ω ↦ (cpiSample j (νHat r) (X ω) (X' ω), Y ω)) atTop
      (fun ω ↦ (cpiSample j ν (X ω) (X' ω), Y ω)) := by
    rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε; have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hνTendsto.const_mul (4 / ε ^ 2)) (fun _ ↦ measureReal_nonneg) fun r ↦ ?_
    let diffSq : Ω → ℝ := fun ω ↦ (d r ω - d' r ω) ^ 2
    have hDiffInt : Integrable diffSq P := ((hνMem r).sub (hd'Mem r)).integrable_sq
    have hSetSub : {ω | ε ≤ dist (cpiSample j (νHat r) (X ω) (X' ω), Y ω) (cpiSample j ν (X ω) (X'
        ω), Y ω)} ⊆ {ω | ε ^ 2 ≤ diffSq ω} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
        dist_cpiSample_cpiSample] at hω
      exact pow_le_pow_left₀ hε.le hω 2 |>.trans_eq (sq_abs _)
    have hd'Sq : ∫ ω, (d' r ω) ^ 2 ∂P = ∫ ω, (d r ω) ^ 2 ∂P :=
      ((hdId r).comp (measurable_id'.pow_const 2)).integral_eq.symm
    have hIntLe : ∫ ω, diffSq ω ∂P ≤ 4 * ∫ ω, (d r ω) ^ 2 ∂P :=
      (integral_mono (g := fun ω ↦ 2 * (d r ω) ^ 2 + 2 * (d' r ω) ^ 2) hDiffInt
        (((hνMem r).integrable_sq.const_mul 2).add ((hd'Mem r).integrable_sq.const_mul 2))
        fun ω ↦ by dsimp [diffSq]; nlinarith [sq_nonneg (d r ω + d' r ω)]).trans
        (by rw [integral_add ((hνMem r).integrable_sq.const_mul 2)
          ((hd'Mem r).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul, hd'Sq]
            linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ hε2, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hSetSub (measure_ne_top P _)) hε2.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ sq_nonneg (d r ω - d' r ω)) hDiffInt
      (ε ^ 2)).trans hIntLe)
  have hDist := hInMeas.tendstoInDistribution fun r ↦ (((measurable_cpiSample j (hνHat r)).comp
    (hX.prodMk hX')).prodMk hY).aemeasurable
  exact ⟨hDist, tendsto_integral_cpi_zero_of_tendstoInDistribution hX hY
    (identDistrib_cpiSample_prod_of_condIndepFun hInn hId hIndep hX hX' hY hCI) hmHat hℓCont
    hℓBound hDist⟩

/-- Marginal convergence `Xp_r →^L Xt` alone permits negative CPI bias under `X^0 ⟂ Y | X^{-0}`. -/
theorem marginal_sampler_convergence_cpi_counterexample :
    let Ω₂ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
    let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) bivariateGaussianCov
    let P : Measure Ω₂ := μX.prod μX
    let ν := gaussianCoordRegMean (0 : Fin 2) 0 bivariateGaussianCov
    let X : Ω₂ → EuclideanSpace ℝ (Fin 2) := Prod.fst
    let X' : Ω₂ → EuclideanSpace ℝ (Fin 2) := Prod.snd
    let mHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - ν (dropCoord 0 x)
    let Y := fun ω : Ω₂ ↦ mHat (X' ω); let Xt := X
    let Xp : ℕ → Ω₂ → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ cpiSample 0 ν (X ω) (X' ω)
    let ℓ : ℝ → ℝ → ℝ := fun a b ↦ min ((a - b) ^ 2) 1
    ((fun ω ↦ X ω 0) ⟂ᵢ[fun ω ↦ dropCoord 0 (X ω), (measurable_dropCoord 0).comp measurable_fst;
      P] Y) ∧ HasAdditiveInnovation P X 0 ν ∧ HasAdditiveNoise P X Y (fun _ ↦ 0) ∧ (∀ r ω,
      dropCoord 0 (Xp r ω) = dropCoord 0 (X ω)) ∧ (∀ r, IdentDistrib (Xp r) Xt P P) ∧
      TendstoInDistribution Xp atTop Xt (fun _ ↦ P) P ∧ Continuous mHat ∧ Continuous (fun p : ℝ ×
      ℝ ↦ ℓ p.1 p.2) ∧ (∀ a b, |ℓ a b| ≤ 1) ∧ ∃ c : ℝ, c < 0 ∧ ∀ r : ℕ, ∫ ω, (ℓ (mHat (Xp r ω)) (Y
      ω) - ℓ (mHat (X ω)) (Y ω)) ∂P = c := by
  intro Ω₂ μX P ν X X' mHat Y Xt Xp ℓ; have hPSD := bivariateGaussianCov_posDef.posSemidef
  have hXLaw : HasLaw X μX P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hX'Law : HasLaw X' μX P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian 0 hXLaw hPSD
  have hMLaw := hasLaw_gaussianResidual 0 hXLaw hPSD
  have hYLaw := hasLaw_gaussianResidual 0 hX'Law hPSD
  have hνCont : Continuous ν := by
    dsimp only [ν]; rw [funext bivariateGaussian_nu_eq]
    exact continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : {l : Fin 2 // l ≠ 0} ↦ ℝ) ⟨1, by decide⟩)
  have hmHatCont : Continuous mHat := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub
    (hνCont.comp (continuous_dropCoord 0))
  have hMX : Measurable fun ω ↦ mHat (X ω) := hmHatCont.measurable.comp measurable_fst
  have hYMeas : Measurable Y := hmHatCont.measurable.comp measurable_snd
  have hNoise : HasAdditiveNoise P X Y (fun _ ↦ 0) := by
    rw [hasAdditiveNoise_iff, show (fun ω ↦ Y ω - (0 : ℝ)) = Y by ext; simp]
    exact ⟨measurable_const, (indepFun_prod measurable_id hmHatCont.measurable).symm,
      hYLaw.integral_eq.trans integral_id_gaussianReal⟩
  have hCI := (condIndepFun_iff_exists_measurable_dropCoord (j := 0) hNoise measurable_fst hYMeas
    ((hYLaw.memLp (memLp_id_gaussianReal 2)).integrable one_le_two) (integrable_zero _ _ P)).mpr
    ⟨fun _ ↦ 0, measurable_const, .of_forall fun _ ↦ rfl⟩
  have hIdR : ∀ r, IdentDistrib (Xp r) Xt P P := fun _ ↦ hasLaw_cpiSample_of_hasAdditiveInnovation
    hInn (hXLaw.identDistrib hX'Law) (indepFun_prod measurable_id measurable_id) measurable_fst
    measurable_snd
  have hℓCont : Continuous fun p : ℝ × ℝ ↦ ℓ p.1 p.2 :=
    ((continuous_fst.sub continuous_snd).pow 2).min continuous_const
  have hℓBound : ∀ a b : ℝ, |ℓ a b| ≤ 1 := fun a b ↦
    (abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)).trans_le (min_le_right _ _)
  have hPos : 0 < ∫ ω, ℓ (mHat (X ω)) (Y ω) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ le_min (sq_nonneg _) zero_le_one)
      (Integrable.of_bound (hℓCont.measurable.comp (hMX.prodMk hYMeas)).aestronglyMeasurable 1
        (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hℓBound _ _)))]
    let supp := Function.support fun ω ↦ ℓ (mHat (X ω)) (Y ω)
    have hv0 : (.mk (gaussianCoordCondVar 0 bivariateGaussianCov)
        (gaussianCoordCondVar_nonneg 0 hPSD) : ℝ≥0) ≠ 0 := fun h ↦ by
      simpa [gaussianCoordCondVar_bivariateGaussianCov] using congrArg NNReal.toReal h
    have _ := nullSingletonClass_gaussianReal (μ := 0) hv0
    have hNull : P {ω | Y ω = mHat (X ω)} = 0 := by
      rw [show {ω : Ω₂ | Y ω = mHat (X ω)} = (fun ω ↦ (mHat (X ω), Y ω)) ⁻¹' {p : ℝ × ℝ | p.2 =
        p.1} from rfl, ← Measure.map_apply (hMX.prodMk hYMeas) (measurableSet_eq_fun
        measurable_snd measurable_fst), (indepFun_prod hmHatCont.measurable
        hmHatCont.measurable).map_prod_eq_prod_map_map hMX.aemeasurable hYMeas.aemeasurable]
      dsimp only [Y, mHat, ν]; rw [hMLaw.map_eq, hYLaw.map_eq, Measure.prod_apply
        (measurableSet_eq_fun measurable_snd measurable_fst)]
      simp [Set.preimage, Set.ofPred_eq_eq_singleton]
    have hCompl : P suppᶜ = 0 := measure_mono_null (fun ω hω ↦ by
      rw [Set.mem_compl_iff, Function.mem_support, not_not] at hω
      rcases min_eq_iff.mp hω with ⟨hsq, _⟩ | ⟨h10, _⟩
      · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
      · norm_num at h10) hNull
    have h1 := measure_union_le (μ := P) supp suppᶜ
    rw [Set.union_compl_self, measure_univ, hCompl, add_zero] at h1; exact zero_lt_one.trans_le h1
  refine ⟨hCI, hInn, hNoise, fun _ ω ↦ dropCoord_cpiSample 0 ν (X ω) (X' ω), hIdR,
    tendstoInDistribution_of_identDistrib (μ := fun _ ↦ P) 0 (fun r ↦ (hIdR 0).trans (hIdR r).symm)
      (hIdR 0), hmHatCont, hℓCont, hℓBound, -(∫ ω, ℓ (mHat (X ω)) (Y ω) ∂P), by linarith,
    fun r ↦ ?_⟩
  simp_rw [show ∀ ω, ℓ (mHat (Xp r ω)) (Y ω) = 0 from fun ω ↦ by
    rw [show mHat (Xp r ω) = Y ω by
      simp only [mHat, Xp, Y, cpiSample_apply_eq, dropCoord_cpiSample]; ring]; simp [ℓ], zero_sub]
  exact integral_neg _
end ValidSamplerBranch

/-! ### 3. Double robustness — Branch 2 (asymptotic relevance) -/
section AsymptoticRelevanceBranch
variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {j : ι} {mHat : ℕ → Ω → EuclideanSpace
  ℝ ι → ℝ} {ℓ : ℝ → ℝ → ℝ} {nTest : ℕ}

/-- Under sample-level asymptotic relevance along random `(X, Xp n)` and fiberwise uniformly
continuous `ℓ`, `generalCpiEstimator` converges almost surely to `0`. -/
theorem ae_tendsto_generalCpiEstimator_zero_of_uniformContinuous
    (hUC : ∀ b : ℝ, UniformContinuous fun a ↦ ℓ a b)
    {X : Fin nTest → Ω → EuclideanSpace ℝ ι} {Xp : ℕ → Fin nTest → Ω → EuclideanSpace ℝ ι}
    {Y : Fin nTest → Ω → ℝ}
    (hSamp : ∀ i : Fin nTest, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ mHat n ω (X i ω) - mHat n ω (Xp n i ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ generalCpiEstimator ℓ (mHat n ω) (fun i ↦ X i ω)
      (fun i ↦ Xp n i ω) (fun i ↦ Y i ω)) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr hSamp] with ω hω
  have hTerm : ∀ i, Tendsto (fun n ↦ ℓ (mHat n ω (Xp n i ω)) (Y i ω) -
      ℓ (mHat n ω (X i ω)) (Y i ω)) atTop (𝓝 0) := fun i ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hUCδ⟩ := Metric.uniformContinuous_iff.mp (hUC (Y i ω)) ε hε
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (hω i) δ hδ; refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, ← Real.dist_eq]; apply hUCδ
    have hd := hn₀ n hn; rwa [Real.dist_eq, sub_zero, abs_sub_comm, ← Real.dist_eq] at hd
  simpa [generalCpiEstimator_def] using (tendsto_finsetSum Finset.univ fun i _ ↦ hTerm
    i).const_mul (1 / (nTest : ℝ))

/-- Under sample-level asymptotic relevance along random `(X, Xp n)`, continuous `ℓ`, and a.s.
bounded `mHat n ω (X i ω)`, `generalCpiEstimator` converges almost surely to `0`. -/
theorem ae_tendsto_generalCpiEstimator_zero_of_continuous
    (hℓCont : Continuous fun p : ℝ × ℝ ↦ ℓ p.1 p.2)
    {X : Fin nTest → Ω → EuclideanSpace ℝ ι} {Xp : ℕ → Fin nTest → Ω → EuclideanSpace ℝ ι}
    {Y : Fin nTest → Ω → ℝ}
    (hSamp : ∀ i : Fin nTest, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ mHat n ω (X i ω) - mHat n ω (Xp n i ω)) atTop (𝓝 0))
    (hBound : ∀ i : Fin nTest, ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n : ℕ, |mHat n ω (X i ω)| ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ generalCpiEstimator ℓ (mHat n ω) (fun i ↦ X i ω)
      (fun i ↦ Xp n i ω) (fun i ↦ Y i ω)) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr hSamp, ae_all_iff.mpr hBound] with ω hω hMω
  have hTerm : ∀ i, Tendsto (fun n ↦ ℓ (mHat n ω (Xp n i ω)) (Y i ω) -
      ℓ (mHat n ω (X i ω)) (Y i ω)) atTop (𝓝 0) := fun i ↦ by
    obtain ⟨M, hM⟩ := hMω i; let K : Set ℝ := Set.Icc (-(|M| + 1)) (|M| + 1)
    let u := fun n ↦ mHat n ω (X i ω); let v := fun n ↦ mHat n ω (Xp n i ω)
    have hUCOn : UniformContinuousOn (fun a ↦ ℓ a (Y i ω)) K :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hℓCont.comp (continuous_id.prodMk
      continuous_const)).continuousOn
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp (hω i) 1 zero_lt_one; rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨δ, hδ, hKδ⟩ := Metric.uniformContinuousOn_iff.mp hUCOn ε hε
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp (hω i) δ hδ; refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
    have huK : u n ∈ K := abs_le.mp (by linarith [(hM n).trans (le_abs_self M)])
    have hd1 := hn₁ n ((le_max_left _ _).trans hn); rw [Real.dist_eq, sub_zero, abs_sub_comm] at hd1
    have hvK : v n ∈ K := abs_le.mp (by
      linarith [abs_sub_abs_le_abs_sub (v n) (u n), (hM n).trans (le_abs_self M)])
    have hd2 := hn₂ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_sub_comm, ← Real.dist_eq] at hd2; simpa [Real.dist_eq] using
      hKδ _ hvK _ huK hd2
  simpa [generalCpiEstimator_def] using (tendsto_finsetSum Finset.univ fun i _ ↦ hTerm
    i).const_mul (1 / (nTest : ℝ))

/-- Fixed-point specialization of `ae_tendsto_generalCpiEstimator_zero_of_uniformContinuous` using
`IsAsymptoticallyRelevant`. -/
theorem ae_tendsto_generalCpiEstimator_fixed_of_uniformContinuous
    (hAR : IsAsymptoticallyRelevant P j mHat) (hUC : ∀ b : ℝ, UniformContinuous fun a ↦ ℓ a b)
    (x : Fin nTest → EuclideanSpace ℝ ι) (s y : Fin nTest → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ generalCpiEstimator ℓ (mHat n ω) x
      (fun i ↦ updateCoord j (x i) (s i)) y) atTop (𝓝 0) :=
  ae_tendsto_generalCpiEstimator_zero_of_uniformContinuous hUC
    (X := fun i _ ↦ x i) (Xp := fun _ i _ ↦ updateCoord j (x i) (s i)) (Y := fun i _ ↦ y i)
    fun i ↦ (isAsymptoticallyRelevant_iff_ae_tendsto P j mHat).mp hAR (x i) (s i)

/-- Fixed-point specialization of `ae_tendsto_generalCpiEstimator_zero_of_continuous` using
`IsAsymptoticallyRelevant`. -/
theorem ae_tendsto_generalCpiEstimator_fixed_of_continuous
    (hAR : IsAsymptoticallyRelevant P j mHat)
    (hℓCont : Continuous fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (x : Fin nTest → EuclideanSpace ℝ ι)
    (s y : Fin nTest → ℝ)
    (hBound : ∀ i : Fin nTest, ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n : ℕ, |mHat n ω (x i)| ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ generalCpiEstimator ℓ (mHat n ω) x
      (fun i ↦ updateCoord j (x i) (s i)) y) atTop (𝓝 0) :=
  ae_tendsto_generalCpiEstimator_zero_of_continuous hℓCont
    (X := fun i _ ↦ x i) (Xp := fun _ i _ ↦ updateCoord j (x i) (s i)) (Y := fun i _ ↦ y i)
    (fun i ↦ (isAsymptoticallyRelevant_iff_ae_tendsto P j mHat).mp hAR (x i) (s i)) hBound

/-- Diverging asymptotically relevant `mHat_n` yields MSE CPI limit `π / 2 ≠ 0` under `H_0`. -/
theorem unbounded_mHat_cpi_counterexample :
    let P := bivariateGaussianMeasure
    let X : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := Prod.fst
    let Y : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := Prod.snd
    let mHat : ℕ → (EuclideanSpace ℝ (Fin 2) × ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ x ↦ (n
      : ℝ) + Real.arctan (x 0) / ((n : ℝ) + 1)
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let s : Fin 1 → ℝ := fun _ ↦ 1; let y : Fin 1 → ℝ := fun _ ↦ 0
    ((fun ω ↦ X ω 0) ⟂ᵢ[fun ω ↦ dropCoord 0 (X ω), (measurable_dropCoord 0).comp measurable_fst;
      P] Y) ∧ IsAsymptoticallyRelevant P 0 mHat ∧ Continuous (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ∧
      (∀ ω, Tendsto (fun n ↦ generalCpiEstimator (fun a b ↦ (a - b) ^ 2) (mHat n ω) x (fun i ↦
      updateCoord 0 (x i) (s i)) y) atTop (𝓝 (Real.pi / 2))) ∧ Real.pi / 2 ≠ 0 := by
  intro P X Y mHat x s y
  have hZeroNoise : HasAdditiveNoise P X Y (fun _ ↦ 0) := by
    rw [hasAdditiveNoise_iff, show (fun ω : E2 × ℝ ↦ ω.2 - (0 : ℝ)) = Prod.snd by ext; simp]
    exact ⟨measurable_const, indepFun_fst_snd_bivariateGaussianMeasure.symm,
      hasLaw_snd_bivariateGaussianMeasure.integral_eq.trans integral_id_gaussianReal⟩
  have hCI := (condIndepFun_iff_exists_measurable_dropCoord (ι := Fin 2) (j := 0) hZeroNoise
    measurable_fst measurable_snd ((hasLaw_snd_bivariateGaussianMeasure.memLp
    (memLp_id_gaussianReal 2)).integrable one_le_two) (integrable_zero (E2 × ℝ) ℝ P)).mpr
    ⟨fun _ ↦ 0, measurable_const, .of_forall fun _ ↦ rfl⟩
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) _ _)
  have hAR : IsAsymptoticallyRelevant P 0 mHat :=
    (isAsymptoticallyRelevant_iff_ae_tendsto P 0 mHat).mpr fun u t ↦ .of_forall fun ω ↦ by
      simpa [mul_zero] using (h1.const_mul (Real.arctan (u 0) - Real.arctan t)).congr fun n ↦ by
        simp only [mHat, updateCoord_self]; ring
  refine ⟨hCI, hAR, (continuous_fst.sub continuous_snd).pow 2, fun ω ↦ ?_, by positivity⟩
  have hComb : Tendsto (fun n : ℕ ↦ 2 * (Real.pi / 4) * (1 - 1 / ((n : ℝ) + 1)) +
      (Real.pi / 4) ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (Real.pi / 2)) := by
    convert (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (2 * (Real.pi / 4))).add
      ((h1.pow 2).const_mul ((Real.pi / 4) ^ 2)) using 2; ring
  refine hComb.congr fun n ↦ ?_; rw [generalCpiEstimator_def, Fin.sum_univ_one]
  simp only [mHat, x, s, y, updateCoord_self, PiLp.zero_apply, Real.arctan_zero, Real.arctan_one]
  have hn1 := Nat.cast_add_one_ne_zero (R := ℝ) n; field_simp [hn1]; ring

/-- Counterexample showing that pointwise fixed-`(x, s)` `IsAsymptoticallyRelevant` plus uniform
boundedness `|mHat n ω x| ≤ 1` and bounded continuous loss does not imply `generalCpiEstimator → 0`
along an `n`-varying conditional sampler `Xp n`. -/
theorem asymp_relevance_varying_sampler_counterexample :
    let P := bivariateGaussianMeasure
    let X : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := Prod.fst
    let Y : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := Prod.snd
    let mHat : ℕ → (EuclideanSpace ℝ (Fin 2) × ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ x ↦
      Real.exp (-(((n : ℝ) + 1) ^ 3 * (x 0 - 1 / ((n : ℝ) + 1)) ^ 2))
    let Xp : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun n ω ↦ updateCoord 0 (X ω) (1 / ((n : ℝ) + 1))
    let ℓ : ℝ → ℝ → ℝ := fun a b ↦ min ((a - b) ^ 2) 1
    ((fun ω ↦ X ω 0) ⟂ᵢ[fun ω ↦ dropCoord 0 (X ω), (measurable_dropCoord 0).comp measurable_fst;
      P] Y) ∧ IsAsymptoticallyRelevant P 0 mHat ∧ (∀ n ω x, |mHat n ω x| ≤ 1) ∧
      (∀ n ω, dropCoord 0 (Xp n ω) = dropCoord 0 (X ω)) ∧
      Continuous (fun p : ℝ × ℝ ↦ ℓ p.1 p.2) ∧ (∀ a b, |ℓ a b| ≤ 1) ∧
      ¬ ∀ᵐ ω ∂P, Tendsto (fun n ↦ generalCpiEstimator ℓ (mHat n ω) (fun _ : Fin 1 ↦ X ω)
        (fun _ : Fin 1 ↦ Xp n ω) (fun _ : Fin 1 ↦ Y ω)) atTop (𝓝 0) := by
  intro P X Y mHat Xp ℓ
  have hZeroNoise : HasAdditiveNoise P X Y (fun _ ↦ 0) := by
    rw [hasAdditiveNoise_iff, show (fun ω : E2 × ℝ ↦ ω.2 - (0 : ℝ)) = Prod.snd by ext; simp]
    exact ⟨measurable_const, indepFun_fst_snd_bivariateGaussianMeasure.symm,
      hasLaw_snd_bivariateGaussianMeasure.integral_eq.trans integral_id_gaussianReal⟩
  have hCI := (condIndepFun_iff_exists_measurable_dropCoord (ι := Fin 2) (j := 0) hZeroNoise
    measurable_fst measurable_snd ((hasLaw_snd_bivariateGaussianMeasure.memLp
    (memLp_id_gaussianReal 2)).integrable one_le_two) (integrable_zero (E2 × ℝ) ℝ P)).mpr
    ⟨fun _ ↦ 0, measurable_const, .of_forall fun _ ↦ rfl⟩
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) _ _)
  have hDecay (a : ℝ) : Tendsto (fun n : ℕ ↦
      Real.exp (-(((n : ℝ) + 1) ^ 3 * (a - 1 / ((n : ℝ) + 1)) ^ 2))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    by_cases ha : a = 0
    · subst ha
      refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [zero_sub, neg_sq, div_pow, one_pow,
        show ((n : ℝ) + 1) ^ 3 * (1 / ((n : ℝ) + 1) ^ 2) = (n : ℝ) + 1 by
          field_simp [hn1.ne']]
      linarith
    · have haPos : 0 < a ^ 2 / 4 := by positivity
      have hNat1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun n : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop
      refine tendsto_atTop_mono' atTop ?_ (((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
        hNat1).atTop_mul_const haPos)
      filter_upwards [h1.eventually (gt_mem_nhds (half_pos (abs_pos.mpr ha)))] with n hn
      have htri : |a| / 2 ≤ |a - 1 / ((n : ℝ) + 1)| := by
        have h := abs_sub_abs_le_abs_sub a (1 / ((n : ℝ) + 1))
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at h
        linarith
      have hsq : a ^ 2 / 4 ≤ (a - 1 / ((n : ℝ) + 1)) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) htri 2
        rw [div_pow, sq_abs, sq_abs] at h; exact h.trans_eq' (by norm_num)
      exact mul_le_mul_of_nonneg_left hsq
        (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 3)
  have hAR : IsAsymptoticallyRelevant P 0 mHat :=
    (isAsymptoticallyRelevant_iff_ae_tendsto P 0 mHat).mpr fun u t ↦ .of_forall fun _ ↦ by
      have hSub := (hDecay (u 0)).sub (hDecay t)
      rw [sub_zero] at hSub
      exact hSub.congr fun n ↦ by simp [mHat]
  have hBnd (n : ℕ) (ω : E2 × ℝ) (x : E2) : |mHat n ω x| ≤ 1 :=
    (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (sq_nonneg _))))
  have hℓCont : Continuous fun p : ℝ × ℝ ↦ ℓ p.1 p.2 :=
    ((continuous_fst.sub continuous_snd).pow 2).min continuous_const
  have hℓBnd (a b : ℝ) : |ℓ a b| ≤ 1 :=
    (abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)).trans_le (min_le_right _ _)
  refine ⟨hCI, hAR, hBnd, fun _ ω ↦ dropCoord_updateCoord _ _ _, hℓCont, hℓBnd, fun hAE ↦ ?_⟩
  have hL (ω : E2 × ℝ) : Tendsto (fun n ↦ generalCpiEstimator ℓ (mHat n ω) (fun _ : Fin 1 ↦ X ω)
      (fun _ : Fin 1 ↦ Xp n ω) (fun _ : Fin 1 ↦ Y ω)) atTop
      (𝓝 (ℓ 1 (Y ω) - ℓ 0 (Y ω))) := by
    have hXp (n : ℕ) : mHat n ω (Xp n ω) = 1 := by
      simp [mHat, Xp]
    have hLim : Tendsto (fun n ↦ ℓ 1 (Y ω) - ℓ (mHat n ω (X ω)) (Y ω)) atTop
        (𝓝 (ℓ 1 (Y ω) - ℓ 0 (Y ω))) :=
      tendsto_const_nhds.sub
        ((hℓCont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
          (hDecay (X ω 0)))
    exact hLim.congr fun n ↦ by simp [generalCpiEstimator_def, hXp]
  have hZeroAE : ∀ᵐ ω ∂P, ℓ 1 (Y ω) - ℓ 0 (Y ω) = 0 := by
    filter_upwards [hAE] with ω hω
    exact tendsto_nhds_unique (hL ω) hω
  have hSetSub : {ω : E2 × ℝ | Y ω ∈ Set.Icc (1 / 4 : ℝ) (3 / 8)} ⊆
      {ω | ℓ 1 (Y ω) - ℓ 0 (Y ω) ≠ 0} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨hy1, hy2⟩ := hω
    have h1 : (1 - Y ω) ^ 2 ≤ 1 := by nlinarith
    have h0 : (0 - Y ω) ^ 2 ≤ 1 := by nlinarith
    dsimp [ℓ]; rw [min_eq_left h1, min_eq_left h0]
    intro heq; linarith
  have hPos : 0 < P {ω : E2 × ℝ | Y ω ∈ Set.Icc (1 / 4 : ℝ) (3 / 8)} := by
    have _ : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
    rw [show {ω : E2 × ℝ | Y ω ∈ Set.Icc (1 / 4 : ℝ) (3 / 8)} =
          Y ⁻¹' Set.Icc (1 / 4 : ℝ) (3 / 8) from rfl,
      ← Measure.map_apply measurable_snd measurableSet_Icc,
      hasLaw_snd_bivariateGaussianMeasure.map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      MeasureTheory.withDensity_apply _ measurableSet_Icc]
    simp only [gaussianPDF]
    rw [setLIntegral_pos_iff ((measurable_gaussianPDFReal 0 1).ennreal_ofReal)]
    have hle : volume (Set.Icc (1 / 4 : ℝ) (3 / 8) ∩ Function.support fun x : ℝ ↦
        ENNReal.ofReal (gaussianPDFReal 0 1 x)) = volume (Set.Icc (1 / 4 : ℝ) (3 / 8)) := by
      congr 1; ext x; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq,
        ENNReal.ofReal_eq_zero, not_le, and_iff_left_iff_imp]
      intro _; exact gaussianPDFReal_pos 0 1 x one_ne_zero
    rw [Set.inter_comm, hle, Real.volume_Icc]; norm_num
  exact hPos.ne' (measure_mono_null hSetSub (ae_iff.mp hZeroAE))
end AsymptoticRelevanceBranch

/-! ### 4. Quadratic-loss CPI and LOCO conditional bias decompositions -/
section QuadraticBias
variable {ι Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {j : ι} {m mHat : EuclideanSpace ℝ ι → ℝ} {mMinus mMinusHat :
  EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {n : ℕ} {X Xt Xp X' : Fin n → Ω → EuclideanSpace ℝ ι} {Y
  : Fin n → Ω → ℝ} {ν νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
private lemma integral_fin_mean_eq {α : Type*} [MeasurableSpace α] (hn : 1 ≤ n) (i₀ : Fin n) {Z :
    Fin n → Ω → α} {φ : α → ℝ} (hφ : Measurable φ) (hId : ∀ i, IdentDistrib (Z i) (Z i₀) P P)
    (hInt0 : Integrable (fun ω ↦ φ (Z i₀ ω)) P) : (∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, φ (Z i ω) ∂P)
    = ∫ ω, φ (Z i₀ ω) ∂P := by
  have hIdφ : ∀ i, IdentDistrib (fun ω ↦ φ (Z i ω)) (fun ω ↦ φ (Z i₀ ω)) P P := fun i ↦ (hId
    i).comp hφ
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hIdφ i).integrable_iff.mpr hInt0];
    simp_rw [fun i ↦ (hIdφ i).integral_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; rw [← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- Single-draw quadratic-loss CPI conditional bias identity under `X^j ⟂ Y | X^{-j}`. -/
theorem integral_cpi_bias_sq_eq {X Xt Xp : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} (hNoise :
    HasAdditiveNoise P X Y m) (hX : Measurable X) (hXt : Measurable Xt) (hY : Measurable Y) (hmHat
    : Measurable mHat) (hCI : (fun ω ↦ X ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω), (measurable_dropCoord
    j).comp hX; P] Y) (hId : IdentDistrib Xt X P P) (hDrop : ∀ ω, dropCoord j (Xt ω) = dropCoord j
    (X ω)) (hIndepEps : IndepFun (fun ω ↦ Y ω - m (X ω)) (fun ω ↦ (X ω, Xt ω, Xp ω)) P) (hYL2 :
    MemLp Y 2 P) (hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P) (hmHatXL2 : MemLp (fun ω ↦ mHat (X ω)) 2 P)
    (hmHatXpL2 : MemLp (fun ω ↦ mHat (Xp ω)) 2 P) : ∫ ω, ((mHat (Xp ω) - Y ω) ^ 2 - (mHat (X ω) -
    Y ω) ^ 2) ∂P = ∫ ω, ((mHat (Xt ω) - mHat (Xp ω)) ^ 2 + 2 * (m (Xt ω) - mHat (Xt ω)) * (mHat
    (Xt ω) - mHat (Xp ω))) ∂P := by
  have hEpsL2 : MemLp (fun ω ↦ Y ω - m (X ω)) 2 P := hYL2.sub hmL2
  have hmXt : MemLp (fun ω ↦ m (Xt ω)) 2 P := (hId.comp hNoise.1).symm.memLp_snd hmL2
  have hmHatXt : MemLp (fun ω ↦ mHat (Xt ω)) 2 P := (hId.comp hmHat).symm.memLp_snd hmHatXL2
  have hOrthPrime : (∫ ω, (Y ω - mHat (Xp ω)) ^ 2 ∂P) = (∫ ω, (Y ω - m (X ω)) ^ 2 ∂P) + ∫ ω, (m (X
    ω) - mHat (Xp ω)) ^ 2 ∂P := hNoise.integral_sub_sq_eq_add_of_indepFun ((hIndepEps.comp
    measurable_id ((hNoise.1.comp measurable_fst).sub (hmHat.comp (measurable_snd.comp
    measurable_snd)))).congr .rfl (.of_forall fun _ ↦ rfl)) hEpsL2 (hmL2.sub hmHatXpL2)
  have hOrthX := hNoise.integral_sub_sq_eq_add hmHat hEpsL2 (hmL2.sub hmHatXL2)
  obtain ⟨g, hg, hgEq⟩ := (condIndepFun_iff_exists_measurable_dropCoord hNoise hX hY
    (hYL2.integrable one_le_two) (hmL2.integrable one_le_two)).mp hCI
  have hmXtEq : (fun ω ↦ m (X ω)) =ᵐ[P] fun ω ↦ m (Xt ω) := by
    let φ : EuclideanSpace ℝ ι → ℝ := fun x ↦ m x - g (dropCoord j x)
    have hφ0 : MeasurableSet {x | φ x = 0} := measurableSet_eq_fun (hNoise.1.sub (hg.comp
      (measurable_dropCoord j))) measurable_const
    have hMap : ∀ᵐ x ∂P.map X, φ x = 0 := (ae_map_iff hX.aemeasurable hφ0).mpr (hgEq.mono fun _ h
      ↦ sub_eq_zero.mpr h)
    rw [← hId.map_eq] at hMap
    filter_upwards [hgEq, (ae_map_iff hXt.aemeasurable hφ0).mp hMap] with ω h1 h2
    dsimp only [φ] at h2; rw [hDrop ω] at h2; linarith
  have hSwapM : (∫ ω, (m (X ω) - mHat (Xp ω)) ^ 2 ∂P) = ∫ ω, (m (Xt ω) - mHat (Xp ω)) ^ 2 ∂P :=
    integral_congr_ae (hmXtEq.mono fun _ hω ↦ by dsimp at hω ⊢; rw [hω])
  have hCancelX : (∫ ω, (m (Xt ω) - mHat (Xt ω)) ^ 2 ∂P) = ∫ ω, (m (X ω) - mHat (X ω)) ^ 2 ∂P :=
    (hId.comp ((hNoise.1.sub hmHat).pow_const 2)).integral_eq
  have hA : Integrable (fun ω ↦ (m (Xt ω) - mHat (Xt ω)) ^ 2) P := (hmXt.sub
    hmHatXt).integrable_sq
  have hB : Integrable (fun ω ↦ (mHat (Xt ω) - mHat (Xp ω)) ^ 2 + 2 * (m (Xt ω) - mHat (Xt ω)) *
    (mHat (Xt ω) - mHat (Xp ω))) P := (hmHatXt.sub hmHatXpL2).integrable_sq.add (((hmXt.sub
    hmHatXt).const_mul 2).integrable_mul (hmHatXt.sub hmHatXpL2))
  have h1 : Integrable (fun ω ↦ (mHat (Xp ω) - Y ω) ^ 2) P := (hmHatXpL2.sub hYL2).integrable_sq
  have h2 : Integrable (fun ω ↦ (mHat (X ω) - Y ω) ^ 2) P := (hmHatXL2.sub hYL2).integrable_sq
  have hLHS : (∫ ω, ((mHat (Xp ω) - Y ω) ^ 2 - (mHat (X ω) - Y ω) ^ 2) ∂P) =
      (∫ ω, (Y ω - mHat (Xp ω)) ^ 2 ∂P) - ∫ ω, (Y ω - mHat (X ω)) ^ 2 ∂P := by
    rw [integral_sub h1 h2]; congr 1 <;> exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hLHS, hOrthPrime, hOrthX, hSwapM, (integral_congr_ae (.of_forall fun _ ↦ by ring) :
    (∫ ω, (m (Xt ω) - mHat (Xp ω)) ^ 2 ∂P) = _).trans (integral_add hA hB), hCancelX]; ring

/-- Finite-test-sample quadratic-loss conditional bias identity for `generalCpiEstimator`. -/
theorem integral_generalCpiEstimator_sq_eq (hn : 1 ≤ n) (i₀ : Fin n) (hNoise : HasAdditiveNoise P
    (X i₀) (Y i₀) m) (hX : ∀ i, Measurable (X i)) (hXt : Measurable (Xt i₀)) (hY : ∀ i, Measurable
    (Y i)) (hmHat : Measurable mHat) (hCI : (fun ω ↦ X i₀ ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X i₀ ω),
    (measurable_dropCoord j).comp (hX i₀); P] (Y i₀)) (hId : IdentDistrib (Xt i₀) (X i₀) P P)
    (hDrop : ∀ ω, dropCoord j (Xt i₀ ω) = dropCoord j (X i₀ ω)) (hIndepEps : IndepFun (fun ω ↦ Y
    i₀ ω - m (X i₀ ω)) (fun ω ↦ (X i₀ ω, Xt i₀ ω, Xp i₀ ω)) P) (hIdTest : ∀ i, IdentDistrib (fun ω
    ↦ (X i ω, Xp i ω, Y i ω)) (fun ω ↦ (X i₀ ω, Xp i₀ ω, Y i₀ ω)) P P) (hYL2 : MemLp (Y i₀) 2 P)
    (hmL2 : MemLp (fun ω ↦ m (X i₀ ω)) 2 P) (hmHatXL2 : MemLp (fun ω ↦ mHat (X i₀ ω)) 2 P)
    (hmHatXpL2 : MemLp (fun ω ↦ mHat (Xp i₀ ω)) 2 P) :
    ∫ ω, generalCpiEstimator (fun a b ↦ (a - b) ^ 2) mHat (fun i ↦ X i ω) (fun i ↦ Xp i ω)
      (fun i ↦ Y i ω) ∂P = ∫ ω, ((mHat (Xt i₀ ω) - mHat (Xp i₀ ω)) ^ 2 +
      2 * (m (Xt i₀ ω) - mHat (Xt i₀ ω)) * (mHat (Xt i₀ ω) - mHat (Xp i₀ ω))) ∂P := by
  simp only [generalCpiEstimator_def]
  exact (integral_fin_mean_eq hn i₀ (Z := fun i ω ↦ (X i ω, Xp i ω, Y i ω))
    (φ := fun q ↦ (mHat q.2.1 - q.2.2) ^ 2 - (mHat q.1 - q.2.2) ^ 2)
    ((((hmHat.comp (measurable_fst.comp measurable_snd)).sub
      (measurable_snd.comp measurable_snd)).pow_const 2).sub
      (((hmHat.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).pow_const 2))
    hIdTest ((hmHatXpL2.sub hYL2).integrable_sq.sub (hmHatXL2.sub hYL2).integrable_sq)).trans
    (integral_cpi_bias_sq_eq hNoise (hX i₀) hXt (hY i₀) hmHat hCI hId hDrop hIndepEps hYL2 hmL2
      hmHatXL2 hmHatXpL2)

/-- Quadratic-loss conditional bias identity for `cpiEstimator` under additive innovation. -/
theorem integral_cpiEstimator_sq_eq_of_condIndepFun (hn : 1 ≤ n) (i₀ : Fin n) (hInn :
    HasAdditiveInnovation P (X i₀) j ν) (hNoise : HasAdditiveNoise P (X i₀) (Y i₀) m) (hX : ∀ i,
    Measurable (X i)) (hX' : ∀ i, Measurable (X' i)) (hY : ∀ i, Measurable (Y i)) (hmHat :
    Measurable mHat) (hνHat : Measurable νHat) (hCI : (fun ω ↦ X i₀ ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X
    i₀ ω), (measurable_dropCoord j).comp (hX i₀); P] (Y i₀)) (hIdX' : IdentDistrib (X i₀) (X' i₀)
    P P) (hIndepXX' : IndepFun (X i₀) (X' i₀) P) (hIndepEps : IndepFun (fun ω ↦ Y i₀ ω - m (X i₀
    ω)) (fun ω ↦ (X i₀ ω, X' i₀ ω)) P) (hIdTest : ∀ i, IdentDistrib (fun ω ↦ (X i ω, X' i ω, Y i
    ω)) (fun ω ↦ (X i₀ ω, X' i₀ ω, Y i₀ ω)) P P) (hYL2 : MemLp (Y i₀) 2 P) (hmL2 : MemLp (fun ω ↦
    m (X i₀ ω)) 2 P) (hmHatXL2 : MemLp (fun ω ↦ mHat (X i₀ ω)) 2 P) (hmHatXpL2 : MemLp (fun ω ↦
    mHat (cpiSample j νHat (X i₀ ω) (X' i₀ ω))) 2 P) :
    let xt := fun ω ↦ cpiSample j ν (X i₀ ω) (X' i₀ ω)
    let xp := fun ω ↦ cpiSample j νHat (X i₀ ω) (X' i₀ ω)
    ∫ ω, cpiEstimator j (fun a b ↦ (a - b) ^ 2) mHat νHat (fun i ↦ X i ω) (fun i ↦ X' i ω) (fun i
      ↦ Y i ω) ∂P = ∫ ω, ((mHat (xt ω) - mHat (xp ω)) ^ 2 + 2 * (m (xt ω) - mHat (xt ω)) * (mHat
      (xt ω) - mHat (xp ω))) ∂P := by
  intro xt xp; simp_rw [cpiEstimator_eq_generalCpiEstimator]
  exact integral_generalCpiEstimator_sq_eq (Xt := fun i ω ↦ cpiSample j ν (X i ω) (X' i ω))
    (Xp := fun i ω ↦ cpiSample j νHat (X i ω) (X' i ω)) hn i₀ hNoise hX
    ((measurable_cpiSample j hInn.1).comp ((hX i₀).prodMk (hX' i₀))) hY hmHat hCI
    (hasLaw_cpiSample_of_hasAdditiveInnovation hInn hIdX' hIndepXX' (hX i₀) (hX' i₀))
    (fun ω ↦ dropCoord_cpiSample j ν (X i₀ ω) (X' i₀ ω))
    ((hIndepEps.comp measurable_id (measurable_fst.prodMk ((measurable_cpiSample j hInn.1).prodMk
      (measurable_cpiSample j hνHat)))).congr .rfl (.of_forall fun _ ↦ rfl))
    (fun i ↦ (hIdTest i).comp (measurable_fst.prodMk (((measurable_cpiSample j hνHat).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)))) hYL2 hmL2 hmHatXL2 hmHatXpL2
omit [StandardBorelSpace Ω] in
/-- General quadratic-loss LOCO bias decomposition into `totalSobolIndex` plus estimation error. -/
theorem integral_locoEstimator_sq_eq_totalSobolIndex_add (hn : 1 ≤ n) (i₀ : Fin n) (hNoise :
    HasAdditiveNoise P (X i₀) (Y i₀) m) (hX : ∀ i, Measurable (X i)) (hmMinus : Measurable mMinus)
    (hmHat : Measurable mHat) (hmMinusHat : Measurable mMinusHat) (hmMinusEq : (fun ω ↦ mMinus
    (dropCoord j (X i₀ ω))) =ᵐ[P] P[Y i₀ | MeasurableSpace.comap (fun ω ↦ dropCoord j (X i₀ ω))
    inferInstance]) (hIdTest : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X i₀ ω, Y i₀
    ω)) P P) (hYL2 : MemLp (Y i₀) 2 P) (hmL2 : MemLp (fun ω ↦ m (X i₀ ω)) 2 P) (hmHatL2 : MemLp
    (fun ω ↦ mHat (X i₀ ω)) 2 P) (hmMinusHatL2 : MemLp (fun ω ↦ mMinusHat (dropCoord j (X i₀ ω)))
    2 P) : ∫ ω, locoEstimator j (fun a b ↦ (a - b) ^ 2) mHat mMinusHat (fun i ↦ X i ω) (fun i ↦ Y
    i ω) ∂P = totalSobolIndex P (X i₀) (Y i₀) j (fun a b ↦ (a - b) ^ 2) m mMinus + ∫ ω, ((mMinus
    (dropCoord j (X i₀ ω)) - mMinusHat (dropCoord j (X i₀ ω))) ^ 2 - (m (X i₀ ω) - mHat (X i₀ ω))
    ^ 2) ∂P := by
  let Z := fun ω ↦ dropCoord j (X i₀ ω); have hZ := (measurable_dropCoord j).comp (hX i₀)
  have hgL2 : MemLp (fun ω ↦ mMinus (Z ω)) 2 P := (hYL2.condExp one_le_two).ae_eq hmMinusEq.symm
  have hOrthFull := hNoise.integral_sub_sq_eq_add hmHat (hYL2.sub hmL2) (hmL2.sub hmHatL2)
  let u := fun ω ↦ mMinus (Z ω) - mMinusHat (Z ω); let w := fun ω ↦ Y i₀ ω - mMinus (Z ω)
  have huL2 : MemLp u 2 P := hgL2.sub hmMinusHatL2; have hwL2 : MemLp w 2 P := hYL2.sub hgL2
  have hpull : P[fun ω ↦ mMinus (Z ω) | MeasurableSpace.comap Z inferInstance] =
      fun ω ↦ mMinus (Z ω) :=
    condExp_of_stronglyMeasurable hZ.comap_le (hmMinus.stronglyMeasurable.comp_measurable
      (comap_measurable Z)) (hgL2.integrable one_le_two)
  have hwCE : P[w | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hYL2.integrable one_le_two) (hgL2.integrable one_le_two)
      (MeasurableSpace.comap Z inferInstance), hmMinusEq] with ω h1 h2
    change P[w | _] ω = P[Y i₀ | _] ω - P[fun ω' ↦ mMinus (Z ω') | _] ω at h1
    rw [congrFun hpull ω] at h1; change mMinus (Z ω) = P[Y i₀ | _] ω at h2
    change P[w | _] ω = 0; linarith
  have hCross : ∫ ω, u ω * w ω ∂P = 0 := (integral_condExp hZ.comap_le).symm.trans
    ((integral_congr_ae (condExp_mul_of_stronglyMeasurable_left ((hmMinus.sub
      hmMinusHat).stronglyMeasurable.comp_measurable (comap_measurable Z)) (huL2.integrable_mul
      hwL2) (hwL2.integrable one_le_two))).trans ((integral_congr_ae (hwCE.mono fun ω hω ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]; change P[w | _] ω = 0 at hω
        rw [hω, mul_zero])).trans (integral_zero _ _)))
  have hI_w : Integrable (fun ω ↦ w ω ^ 2) P := hwL2.integrable_sq
  have hI_u : Integrable (fun ω ↦ (mMinus (Z ω) - mMinusHat (Z ω)) ^ 2) P := huL2.integrable_sq
  have hI_uw : Integrable (fun ω ↦ 2 * (u ω * w ω)) P := (huL2.integrable_mul hwL2).const_mul 2
  have hOrthRed : (∫ ω, (mMinusHat (Z ω) - Y i₀ ω) ^ 2 ∂P) =
      (∫ ω, (mMinus (Z ω) - Y i₀ ω) ^ 2 ∂P) + ∫ ω, (mMinus (Z ω) - mMinusHat (Z ω)) ^ 2 ∂P := by
    rw [show (fun ω ↦ (mMinusHat (Z ω) - Y i₀ ω) ^ 2) = fun ω ↦ (w ω ^ 2 + (mMinus (Z ω) -
        mMinusHat (Z ω)) ^ 2) + 2 * (u ω * w ω) by ext ω; dsimp [u, w]; ring,
      integral_add (f := fun ω ↦ w ω ^ 2 + (mMinus (Z ω) - mMinusHat (Z ω)) ^ 2) (hI_w.add hI_u)
        hI_uw, integral_add hI_w hI_u, integral_const_mul, hCross, mul_zero, add_zero,
      show (∫ ω, w ω ^ 2 ∂P) = ∫ ω, (mMinus (Z ω) - Y i₀ ω) ^ 2 ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by dsimp [w]; ring)]
  have hI_redY : Integrable (fun ω ↦ (mMinusHat (Z ω) - Y i₀ ω) ^ 2) P :=
    (hmMinusHatL2.sub hYL2).integrable_sq
  have hIf : Integrable (fun ω ↦ (mHat (X i₀ ω) - Y i₀ ω) ^ 2) P := (hmHatL2.sub hYL2).integrable_sq
  have hI_mHat : Integrable (fun ω ↦ (m (X i₀ ω) - mHat (X i₀ ω)) ^ 2) P :=
    (hmL2.sub hmHatL2).integrable_sq
  simp only [locoEstimator_def, totalSobolIndex_def]
  rw [integral_fin_mean_eq hn i₀ (Z := fun i ω ↦ (X i ω, Y i ω))
    (φ := fun q ↦ (mMinusHat (dropCoord j q.1) - q.2) ^ 2 - (mHat q.1 - q.2) ^ 2)
    ((((hmMinusHat.comp (measurable_dropCoord j)).comp measurable_fst).sub
      measurable_snd).pow_const 2 |>.sub
      (((hmHat.comp measurable_fst).sub measurable_snd).pow_const 2))
    hIdTest (hI_redY.sub hIf)]; dsimp only; rw [integral_sub hI_redY hIf, hOrthRed,
    show (∫ ω, (mHat (X i₀ ω) - Y i₀ ω) ^ 2 ∂P) = ∫ ω, (Y i₀ ω - mHat (X i₀ ω)) ^ 2 ∂P from
      integral_congr_ae (.of_forall fun _ ↦ by ring), hOrthFull,
    show (∫ ω, (Y i₀ ω - m (X i₀ ω)) ^ 2 ∂P) = ∫ ω, (m (X i₀ ω) - Y i₀ ω) ^ 2 ∂P from
      integral_congr_ae (.of_forall fun _ ↦ by ring), integral_sub hI_u hI_mHat]; ring

/-- Conditional-null specialization of the LOCO quadratic-loss bias decomposition. -/
theorem integral_locoEstimator_sq_eq_of_condIndepFun (hn : 1 ≤ n) (i₀ : Fin n) (hNoise :
    HasAdditiveNoise P (X i₀) (Y i₀) m) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hmMinus : Measurable mMinus) (hmHat : Measurable mHat) (hmMinusHat : Measurable mMinusHat)
    (hCI : (fun ω ↦ X i₀ ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X i₀ ω), (measurable_dropCoord j).comp (hX
    i₀); P] (Y i₀)) (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X i₀ ω))) =ᵐ[P] P[Y i₀ |
    MeasurableSpace.comap (fun ω ↦ dropCoord j (X i₀ ω)) inferInstance]) (hIdTest : ∀ i,
    IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X i₀ ω, Y i₀ ω)) P P) (hYL2 : MemLp (Y i₀) 2
    P) (hmL2 : MemLp (fun ω ↦ m (X i₀ ω)) 2 P) (hmHatL2 : MemLp (fun ω ↦ mHat (X i₀ ω)) 2 P)
    (hmMinusHatL2 : MemLp (fun ω ↦ mMinusHat (dropCoord j (X i₀ ω))) 2 P) : ∫ ω, locoEstimator j
    (fun a b ↦ (a - b) ^ 2) mHat mMinusHat (fun i ↦ X i ω) (fun i ↦ Y i ω) ∂P = ∫ ω, ((mMinus
    (dropCoord j (X i₀ ω)) - mMinusHat (dropCoord j (X i₀ ω))) ^ 2 - (m (X i₀ ω) - mHat (X i₀ ω))
    ^ 2) ∂P := by
  rw [integral_locoEstimator_sq_eq_totalSobolIndex_add hn i₀ hNoise hX hmMinus hmHat hmMinusHat
    hmMinusEq hIdTest hYL2 hmL2 hmHatL2 hmMinusHatL2]
  have hY1 := hYL2.integrable one_le_two; have hm1 := hmL2.integrable one_le_two
  have hmEq := (hNoise.condExp_eq (hX i₀) (hY i₀) hY1 hm1).symm
  obtain ⟨g, hg, hgEq⟩ :=
    (condIndepFun_iff_exists_measurable_dropCoord hNoise (hX i₀) (hY i₀) hY1 hm1).mp hCI
  let Z := fun ω ↦ dropCoord j (X i₀ ω)
  have hmEqMMinus : (fun ω ↦ m (X i₀ ω)) =ᵐ[P] fun ω ↦ mMinus (Z ω) := hgEq.trans
    (((condExp_condExp_of_le (comap_dropCoord_le j (X i₀)) (hX i₀).comap_le).symm.trans
      ((condExp_congr_ae (hmEq.symm.trans hgEq)).trans (.of_eq (condExp_of_stronglyMeasurable
        ((measurable_dropCoord j).comp (hX i₀)).comap_le
        (hg.stronglyMeasurable.comp_measurable (comap_measurable Z))
        (hm1.congr hgEq))))).symm.trans hmMinusEq.symm)
  rw [totalSobolIndex_sq_eq_integral_sq (hX i₀) hNoise.1 hmMinus hYL2 hmEq hmMinusEq,
    (integral_congr_ae (hmEqMMinus.mono fun ω hω ↦ by dsimp [Z] at hω; simp [hω])).trans
      (integral_zero _ _), zero_add]

/-- Non-null Gaussian counterexample where oracle `mHat = m`, `mMinusHat = mMinus` give `3 ≠ 0`. -/
theorem loco_bias_nonnull_counterexample :
    let P := bivariateGaussianMeasure; let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let X : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := Prod.fst
    let Y : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ ⟪p.1, β⟫ + p.2
    let ν := gaussianCoordRegMean (0 : Fin 2) 0 bivariateGaussianCov
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x, β⟫
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun z ↦ 2 * ν z + z ⟨1, by decide⟩
    let locoMean := ∫ ω, locoEstimator 0 (fun a b ↦ (a - b) ^ 2) m mMinus (fun _ : Fin 1 ↦ X ω)
      (fun _ : Fin 1 ↦ Y ω) ∂P
    let biasTerm := ∫ ω, ((mMinus (dropCoord 0 (X ω)) - mMinus (dropCoord 0 (X ω))) ^ 2 - (m (X ω)
      - m (X ω)) ^ 2) ∂P
    HasAdditiveNoise P X Y m ∧ ((fun ω ↦ mMinus (dropCoord 0 (X ω))) =ᵐ[P] P[Y |
      MeasurableSpace.comap (fun ω ↦ dropCoord 0 (X ω)) inferInstance]) ∧ locoMean = 3 ∧ biasTerm
      = 0 ∧ locoMean ≠ biasTerm := by
  intro P β X Y ν m mMinus locoMean biasTerm
  have hNoise : HasAdditiveNoise P X Y m := bivariateGaussian_witness_hasAdditiveNoise
  have hInn : HasAdditiveInnovation P X 0 ν := bivariateGaussian_witness_hasAdditiveInnovation
  have hXMem : MemLp X 2 P := hasLaw_fst_bivariateGaussianMeasure.memLp IsGaussian.memLp_two_id
  have hmXL2 : MemLp (fun ω ↦ m (X ω)) 2 P :=
    ((innerSL ℝ β).comp_memLp' hXMem).ae_eq (.of_forall fun ω ↦ real_inner_comm (X ω) β)
  have hYL2 : MemLp Y 2 P :=
    hmXL2.add (hasLaw_snd_bivariateGaussianMeasure.memLp (memLp_id_gaussianReal 2))
  have hmEq := (hNoise.condExp_eq measurable_fst ((hNoise.1.comp measurable_fst).add
    measurable_snd) (hYL2.integrable one_le_two) (hmXL2.integrable one_le_two)).symm
  have hmMinus : Measurable mMinus := (measurable_const.mul hInn.1).add
    (measurable_eval_euclideanSpace (ι := {l : Fin 2 // l ≠ 0}) ⟨1, by decide⟩)
  have hResLaw := hasLaw_gaussianResidual 0 hasLaw_fst_bivariateGaussianMeasure
    bivariateGaussianCov_posDef.posSemidef
  have hRL2 := hResLaw.memLp (memLp_id_gaussianReal 2)
  have hSplit : ∀ x, m x = mMinus (dropCoord 0 x) + 2 * (x 0 - ν (dropCoord 0 x)) := fun x ↦ by
    simp only [m, β, mMinus, dropCoord_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  let Z := fun ω ↦ dropCoord 0 (X ω); let R : E2 × ℝ → ℝ := fun ω ↦ X ω 0 - ν (Z ω)
  have hZ : Measurable Z := (measurable_dropCoord 0).comp measurable_fst
  have hmMinusL2 : MemLp (fun ω ↦ mMinus (Z ω)) 2 P :=
    (show (fun ω ↦ mMinus (Z ω)) = fun ω ↦ m (X ω) - 2 * R ω by ext ω; linarith [hSplit (X ω)]) ▸
      hmXL2.sub (hRL2.const_mul 2)
  have hmMinusEq : (fun ω ↦ mMinus (Z ω)) =ᵐ[P] P[Y | MeasurableSpace.comap Z inferInstance] := by
    have hTower := (condExp_condExp_of_le (comap_dropCoord_le 0 X) measurable_fst.comap_le).symm
      |>.trans (condExp_congr_ae hmEq.symm)
    have hRmeas : Measurable (fun ω ↦ 2 * R ω) := measurable_const.mul
      (((measurable_eval_euclideanSpace 0).comp measurable_fst).sub (hInn.1.comp hZ))
    have hRce : P[fun ω ↦ 2 * R ω | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 :=
      (condExp_indep_eq hRmeas.comap_le hZ.comap_le (comap_measurable _).stronglyMeasurable
        (hInn.2.1.comp (measurable_const.mul measurable_id) measurable_id)).trans
        (.of_forall fun _ ↦ by rw [integral_const_mul, hInn.2.2, mul_zero]; rfl)
    have hgce : P[fun ω ↦ mMinus (Z ω) | MeasurableSpace.comap Z inferInstance] =
        fun ω ↦ mMinus (Z ω) :=
      condExp_of_stronglyMeasurable hZ.comap_le (hmMinus.stronglyMeasurable.comp_measurable
        (comap_measurable Z)) (hmMinusL2.integrable one_le_two)
    have hadd := (show (fun ω ↦ m (X ω)) = (fun ω ↦ mMinus (Z ω)) + fun ω ↦ 2 * R ω by
        ext ω; exact hSplit (X ω)) ▸ condExp_add (hmMinusL2.integrable one_le_two)
      ((hRL2.const_mul 2).integrable one_le_two) (MeasurableSpace.comap Z inferInstance)
    refine (hTower.trans (hadd.trans ?_)).symm; filter_upwards [hRce] with ω hω
    simp only [Pi.add_apply, hgce]; change P[fun ω' ↦ 2 * R ω' | _] ω = 0 at hω; linarith
  have hTSI : totalSobolIndex P X Y 0 (fun a b ↦ (a - b) ^ 2) m mMinus = 3 := by
    rw [totalSobolIndex_sq_eq_integral_sq measurable_fst hNoise.1 hmMinus hYL2 hmEq hmMinusEq]
    have hvarEq := variance_eq_sub hRL2
    have hvar : Var[R; P] = 3 / 4 :=
      hResLaw.variance_eq.trans (by simp [gaussianCoordCondVar_bivariateGaussianCov])
    rw [hvar, hInn.2.2] at hvarEq; simp only [Pi.pow_apply] at hvarEq
    change ∫ ω, (m (X ω) - mMinus (Z ω)) ^ 2 ∂P = 3
    rw [show (fun ω ↦ (m (X ω) - mMinus (Z ω)) ^ 2) = fun ω ↦ 4 * R ω ^ 2 by
      ext ω; rw [hSplit (X ω)]; ring, integral_const_mul]; linarith
  have hLoco : locoMean = 3 := by
    dsimp only [locoMean]; simp only [locoEstimator_def, Fin.sum_univ_one, Nat.cast_one, div_one,
      one_mul]; exact (integral_sub (hmMinusL2.sub hYL2).integrable_sq
      (hmXL2.sub hYL2).integrable_sq).trans hTSI
  exact ⟨hNoise, hmMinusEq, hLoco, by simp [biasTerm], by rw [hLoco]; simp [biasTerm]⟩
end QuadraticBias

/-! ### 5. Joint correlated bivariate Gaussian witness under the conditional null -/
/-- Joint correlated bivariate Gaussian witness under `X^0 ⟂ Y | X^{-0}` verifying both double
robustness branches under misspecification and the CPI and LOCO quadratic bias identities. -/
theorem bivariateGaussian_doubleRobustness_witness :
    let Ω₀ := (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω₀ := bivariateGaussianMeasure.prod (multivariateGaussian 0
      bivariateGaussianCov)
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]; let X := fun ω : Ω₀ ↦ ω.1.1
    let X' := fun ω : Ω₀ ↦ ω.2; let Y := fun ω : Ω₀ ↦ ⟪ω.1.1, β⟫ + ω.1.2
    let ν := gaussianCoordRegMean (0 : Fin 2) 0 bivariateGaussianCov
    let νHat : ℕ → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      fun r z ↦ ν z + (1 / ((r : ℝ) + 1)) * z ⟨1, by decide⟩
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x, β⟫
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun z ↦ z ⟨1, by decide⟩
    let mHatBad : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let mHatSeq : ℕ → Ω₀ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun n _ x ↦ (1 / ((n : ℝ) + 1)) * x 0 + x 1
    let ℓClip := fun a b : ℝ ↦ min ((a - b) ^ 2) 1; let sqLoss := fun a b : ℝ ↦ (a - b) ^ 2
    let Xt := fun ω : Ω₀ ↦ cpiSample 0 ν (X ω) (X' ω)
    let Xp := fun ω : Ω₀ ↦ cpiSample 0 (νHat 0) (X ω) (X' ω)
    HasAdditiveInnovation P X 0 ν ∧ HasAdditiveNoise P X Y m ∧ ((fun ω ↦ X ω 0) ⟂ᵢ[fun ω ↦
      dropCoord 0 (X ω), (measurable_dropCoord 0).comp (measurable_fst.comp measurable_fst); P] Y)
      ∧ IsAsymptoticallyRelevant P 0 mHatSeq ∧ Tendsto (fun r ↦ ∫ ω, (ℓClip (mHatBad (cpiSample 0
      (νHat r) (X ω) (X' ω))) (Y ω) - ℓClip (mHatBad (X ω)) (Y ω)) ∂P) atTop (𝓝 0) ∧ (∀ (nTest :
      ℕ), ∀ᵐ ω ∂P, Tendsto (fun n ↦ generalCpiEstimator sqLoss (mHatSeq n ω) (fun _ : Fin nTest ↦
      X ω) (fun _ : Fin nTest ↦ cpiSample 0 (νHat n) (X ω) (X' ω)) (fun _ : Fin nTest ↦ Y ω))
      atTop (𝓝 0)) ∧ (∫ ω, cpiEstimator 0 sqLoss mHatBad (νHat 0) (fun _ : Fin 1 ↦ X ω) (fun _ :
      Fin 1 ↦ X' ω) (fun _ : Fin 1 ↦ Y ω) ∂P = ∫ ω, ((mHatBad (Xt ω) - mHatBad (Xp ω)) ^ 2 + 2 *
      (m (Xt ω) - mHatBad (Xt ω)) * (mHatBad (Xt ω) - mHatBad (Xp ω))) ∂P) ∧ (∫ ω, locoEstimator 0
      sqLoss mHatBad (fun _ ↦ 0) (fun _ : Fin 1 ↦ X ω) (fun _ : Fin 1 ↦ Y ω) ∂P = ∫ ω, ((mMinus
      (dropCoord 0 (X ω)) - 0) ^ 2 - (m (X ω) - mHatBad (X ω)) ^ 2) ∂P) := by
  intro Ω₀ P β X X' Y ν νHat m mMinus mHatBad mHatSeq ℓClip sqLoss Xt Xp
  let μX := multivariateGaussian (0 : E2) bivariateGaussianCov
  have hXLaw : HasLaw X μX P :=
    hasLaw_fst_bivariateGaussianMeasure.comp ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hX'Law : HasLaw X' μX P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hEpsLaw : HasLaw (fun ω ↦ ω.1.2) (gaussianReal 0 1) P :=
    hasLaw_snd_bivariateGaussianMeasure.comp ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hX : Measurable X := measurable_fst.comp measurable_fst; let Z := fun ω ↦ dropCoord 0 (X ω)
  have hX' : Measurable X' := measurable_snd; have hm : Measurable m := by fun_prop
  have hmMinus : Measurable mMinus :=
    measurable_eval_euclideanSpace (ι := {l : Fin 2 // l ≠ 0}) ⟨1, by decide⟩
  have hmHatBadCont : Continuous mHatBad := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hY : Measurable Y := (hm.comp hX).add (measurable_snd.comp measurable_fst)
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian 0 hXLaw
    bivariateGaussianCov_posDef.posSemidef
  have hBivProd : bivariateGaussianMeasure = μX.prod (gaussianReal 0 1) := by
    simpa [Measure.map_id, hasLaw_fst_bivariateGaussianMeasure.map_eq,
      hasLaw_snd_bivariateGaussianMeasure.map_eq] using
      indepFun_fst_snd_bivariateGaussianMeasure.map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hIndEpsXX' : IndepFun (fun ω ↦ ω.1.2) (fun ω ↦ (X ω, X' ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hEpsLaw.aemeasurable (hX.prodMk hX').aemeasurable,
      hEpsLaw.map_eq]; dsimp only [Ω₀, P, X, X']; rw [show (fun ω : (E2 × ℝ) × E2 ↦ (ω.1.1, ω.2))
      = Prod.map Prod.fst id from rfl, ← Measure.map_prod_map _ _ measurable_fst measurable_id,
      hasLaw_fst_bivariateGaussianMeasure.map_eq, Measure.map_id, hBivProd, show (fun ω : (E2 × ℝ)
      × E2 ↦ (ω.1.2, (ω.1.1, ω.2))) = MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (measurable_swap.prodMap
      measurable_id), ← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap,
      Measure.map_id, Measure.prodAssoc_prod]
  have hNoise : HasAdditiveNoise P X Y m := by
    rw [hasAdditiveNoise_iff, show (fun ω ↦ Y ω - m (X ω)) = fun ω ↦ ω.1.2 by ext; simp [Y, m, X]]
    exact ⟨hm, hIndEpsXX'.comp measurable_id measurable_fst,
      hEpsLaw.integral_eq.trans integral_id_gaussianReal⟩
  have hXMem := hXLaw.memLp IsGaussian.memLp_two_id
  have hX'Mem := hX'Law.memLp IsGaussian.memLp_two_id
  have hmXL2 : MemLp (fun ω ↦ m (X ω)) 2 P :=
    ((innerSL ℝ β).comp_memLp' hXMem).ae_eq (.of_forall fun ω ↦ real_inner_comm (X ω) β)
  have hYL2 : MemLp Y 2 P := hmXL2.add (hEpsLaw.memLp (memLp_id_gaussianReal 2))
  have hmEqMMinus : ∀ x, m x = mMinus (dropCoord 0 x) := fun x ↦ by
    simp [m, β, mMinus, PiLp.inner_apply, Fin.sum_univ_two]
  have hCI := (condIndepFun_iff_exists_measurable_dropCoord hNoise hX hY (hYL2.integrable
    one_le_two) (hmXL2.integrable one_le_two)).mpr ⟨mMinus, hmMinus, .of_forall fun ω ↦ hmEqMMinus
    (X ω)⟩
  have hAR : IsAsymptoticallyRelevant P 0 mHatSeq :=
    (isAsymptoticallyRelevant_iff_ae_tendsto P 0 mHatSeq).mpr fun x s ↦ .of_forall fun ω ↦ by
      simpa [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (x 0 - s)).congr
        fun n ↦ by simp only [mHatSeq, updateCoord_self,
          updateCoord_of_ne 0 x s (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hνDiffMem : ∀ r, MemLp (fun ω ↦ νHat r (dropCoord 0 (X ω)) - ν (dropCoord 0 (X ω))) 2 P :=
    fun r ↦ (show (fun ω ↦ νHat r (dropCoord 0 (X ω)) - ν (dropCoord 0 (X ω))) =
      fun ω ↦ (1 / ((r : ℝ) + 1)) * X ω 1 by ext ω; simp [νHat]) ▸
      (memLp_coord_two hXMem 1).const_mul _
  have hνTendsto : Tendsto (fun r ↦ ∫ ω, (νHat r (dropCoord 0 (X ω)) - ν (dropCoord 0 (X ω))) ^ 2
      ∂P) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).mul_const
      (∫ ω, (X ω 1) ^ 2 ∂P)).congr fun r ↦ by
      rw [← integral_const_mul]; congr 1; ext ω; simp only [νHat, add_sub_cancel_left,
        dropCoord_apply]; ring
  have hIndXYX' : IndepFun (fun ω ↦ (X ω, Y ω)) X' P := indepFun_prod (measurable_fst.prodMk
    ((hm.comp measurable_fst).add measurable_snd)) measurable_id
  have hmHatBadPrimeL2 : MemLp (fun ω ↦ mHatBad (Xp ω)) 2 P := by
    let c := gaussianCoordRegSlope 0 bivariateGaussianCov ⟨1, by decide⟩ + 1
    refine (show (fun ω ↦ mHatBad (Xp ω)) = fun ω ↦ X' ω 0 + c * X ω 1 - c * X' ω 1 from ?_) ▸
      ((memLp_coord_two hX'Mem 0).add ((memLp_coord_two hXMem 1).const_mul c)).sub
      ((memLp_coord_two hX'Mem 1).const_mul c)
    ext ω; simp only [mHatBad, Xp, cpiSample_apply_eq, νHat, Nat.cast_zero, zero_add, div_one,
      one_mul]; dsimp only [ν]; rw [bivariateGaussian_nu_eq, bivariateGaussian_nu_eq]
    simp only [dropCoord_apply, c]; ring
  have hmMinusEq : (fun ω ↦ mMinus (Z ω)) =ᵐ[P] P[Y | MeasurableSpace.comap Z inferInstance] :=
    (((condExp_condExp_of_le (comap_dropCoord_le 0 X) hX.comap_le).symm.trans (condExp_congr_ae
    ((hNoise.condExp_eq hX hY (hYL2.integrable one_le_two) (hmXL2.integrable one_le_two)).trans
    (.of_forall fun ω ↦ hmEqMMinus (X ω))))).trans (.of_eq (condExp_of_stronglyMeasurable
    ((measurable_dropCoord 0).comp hX).comap_le (hmMinus.stronglyMeasurable.comp_measurable
    (comap_measurable Z)) ((hmXL2.integrable one_le_two).congr (.of_forall fun ω ↦ hmEqMMinus (X
    ω)))))).symm
  have hSampRand : ∀ᵐ ω ∂P, Tendsto (fun n ↦ mHatSeq n ω (X ω) -
      mHatSeq n ω (cpiSample 0 (νHat n) (X ω) (X' ω))) atTop (𝓝 0) := .of_forall fun ω ↦ by
    have hDiff (n : ℕ) : mHatSeq n ω (X ω) - mHatSeq n ω (cpiSample 0 (νHat n) (X ω) (X' ω)) =
        (1 / ((n : ℝ) + 1)) * (X ω 0 - Xt ω 0) -
          (1 / ((n : ℝ) + 1)) ^ 2 * (X ω 1 - X' ω 1) := by
      simp only [mHatSeq, Xt, cpiSample_apply_eq,
        cpiSample_apply_ne 0 _ _ _ (by decide : (1 : Fin 2) ≠ 0), νHat, dropCoord_apply]
      ring
    have hLim := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (X ω 0 - Xt ω 0)).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).mul_const (X ω 1 - X' ω 1))
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      sub_zero] using hLim.congr fun n ↦ (hDiff n).symm
  refine ⟨hInn, hNoise, hCI, hAR, (tendsto_integral_cpiSample_zero_of_consistent_nu hInn
    (hXLaw.identDistrib hX'Law) hIndXYX' hX hX' hY hCI hmHatBadCont (((continuous_fst.sub
    continuous_snd).pow 2).min continuous_const) ⟨1, fun a b ↦
      (abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)).trans_le (min_le_right _ _)⟩
      (fun _ ↦ hInn.1.add (measurable_const.mul hmMinus)) hνDiffMem hνTendsto).2,
    fun nTest ↦ ae_tendsto_generalCpiEstimator_zero_of_continuous ((continuous_fst.sub
      continuous_snd).pow 2) (fun _ ↦ hSampRand) fun _ ↦ .of_forall fun ω ↦
      ⟨|X ω 0| + |X ω 1|, fun n ↦ (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ n + 1) (by positivity),
          abs_nonneg (X ω 0)])⟩,
    integral_cpiEstimator_sq_eq_of_condIndepFun (by decide : 1 ≤ 1) (0 : Fin 1) hInn hNoise (fun _
      ↦ hX) (fun _ ↦ hX') (fun _ ↦ hY) hmHatBadCont.measurable (hInn.1.add (measurable_const.mul
      hmMinus)) hCI (hXLaw.identDistrib hX'Law) (hIndXYX'.comp measurable_fst measurable_id)
      (hIndEpsXX'.congr (.of_forall fun ω ↦ by simp [Y, m, X]) .rfl)
      (fun _ ↦ IdentDistrib.refl (hX.prodMk (hX'.prodMk hY)).aemeasurable) hYL2 hmXL2
      (memLp_coord_two hXMem 0) hmHatBadPrimeL2,
    integral_locoEstimator_sq_eq_of_condIndepFun (by decide : 1 ≤ 1) (0 : Fin 1) hNoise (fun _ ↦
      hX) (fun _ ↦ hY) hmMinus hmHatBadCont.measurable measurable_const hCI hmMinusEq (fun _ ↦
      IdentDistrib.refl (hX.prodMk hY).aemeasurable) hYL2 hmXL2 (memLp_coord_two hXMem 0)
      MemLp.zero⟩
end Papers.arxiv_2501_17520
end
