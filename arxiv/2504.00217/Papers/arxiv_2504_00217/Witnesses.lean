module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.BatchAnalysis
public import Papers.arxiv_2504_00217.OnlineAndHighProb
public import Papers.arxiv_2504_00217.BiasAndCounterexample

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Non-Degenerate Non-Vacuity Witnesses for `arXiv:2504.00217v2`

Provides non-degenerate ($\mathbb{C}^2$, $\mathbb{C}^{2 \times 2}$, and $\mathbb{R}^2$, nonzero
mean, strict segment overlap $1 \le K < M$) joint-hypothesis non-vacuity witnesses on
`counterexampleMeasure` instantiating Theorem 1 (`nonvacuity_theorem_L_mixing_sum`,
`nonvacuity_theorem_L_mixing_sum_matrix`), Lemma 1, Lemma 2, Theorem 2, Theorem 3,
Proposition 1 (`nonvacuity_estimators_and_bias`), and Theorem 4 (`nonvacuity_theorem_highProb`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

/-- Local `ContinuousENorm` instance on matrix spaces for conditional expectation integrability. -/
noncomputable local instance instWitnessContinuousENormMatrix {m k α : Type*} [Fintype m]
    [Fintype k] [SeminormedAddCommGroup α] : ContinuousENorm (Matrix m k α) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

private instance instIsProbabilityMeasure_witnessCoin :
    IsProbabilityMeasure counterexampleCoinMeasure := by
  refine ⟨?_⟩; rw [counterexampleCoinMeasure_def]; simp [ENNReal.inv_two_add_inv_two]

private instance instIsProbabilityMeasure_witnessMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  rw [counterexampleMeasure_def]; infer_instance

section WitnessDefinitions

/-- Zero-mean $1$-dependent $\mathbb{C}^2$ Rademacher vector process
$Y_k(\omega) = (\varepsilon_k(\omega), \varepsilon_{k+1}(\omega))^\top$. -/
def witnessZeroMeanVec (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℂ (Fin 2) :=
  toComplexVec (WithLp.toLp 2 ![counterexampleEps k ω, counterexampleEps (k + 1) ω])

lemma witnessZeroMeanVec_def (k : ℕ) (ω : ℕ → Bool) :
    witnessZeroMeanVec k ω =
      toComplexVec (WithLp.toLp 2 ![counterexampleEps k ω, counterexampleEps (k + 1) ω]) :=
  by rfl

/-- Zero-mean $1$-dependent $\mathbb{C}^{2 \times 2}$ diagonal Rademacher matrix process
$M_k(\omega) = \mathrm{diag}(\varepsilon_k(\omega), \varepsilon_{k+1}(\omega))$. -/
def witnessZeroMeanMat (k : ℕ) (ω : ℕ → Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((counterexampleEps k ω : ℝ) : ℂ), ((counterexampleEps (k + 1) ω : ℝ) : ℂ)]

lemma witnessZeroMeanMat_def (k : ℕ) (ω : ℕ → Bool) :
    witnessZeroMeanMat k ω = Matrix.diagonal
      ![((counterexampleEps k ω : ℝ) : ℂ), ((counterexampleEps (k + 1) ω : ℝ) : ℂ)] := by rfl

/-- Nonzero-mean stationary $1$-dependent $\mathbb{R}^2$ process
$Y_k(\omega) = (1 + \varepsilon_k(\omega), 1 + \varepsilon_{k+1}(\omega))^\top$. -/
def witnessStatProcess (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + counterexampleEps k ω, 1 + counterexampleEps (k + 1) ω]

lemma witnessStatProcess_def (k : ℕ) (ω : ℕ → Bool) :
    witnessStatProcess k ω =
      WithLp.toLp 2 ![1 + counterexampleEps k ω, 1 + counterexampleEps (k + 1) ω] := by rfl

/-- Nonzero Welch taper $v = (1, 2)^\top \in \mathbb{R}^2$ for $M = 2$, $K = 1$ ($1 \le K < M$). -/
def witnessWelchTaper : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]

lemma witnessWelchTaper_def : witnessWelchTaper = WithLp.toLp 2 ![1, 2] := by rfl

/-- Past $\sigma$-algebra $\mathcal{F}_k = \sigma(\varepsilon_0, \dots, \varepsilon_{k+1})$. -/
@[instance_reducible]
def witnessPast (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ Set.Iic (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance

/-- Future $\sigma$-algebra
$\mathcal{F}_k^+ = \sigma(\varepsilon_{k+2}, \varepsilon_{k+3}, \dots)$. -/
@[instance_reducible]
def witnessFuture (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ Set.Ioi (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance

end WitnessDefinitions

section WitnessHelpers

private lemma measurable_eps (k : ℕ) : Measurable (counterexampleEps k) := by
  rw [show counterexampleEps k = fun ω ↦ (if ω k then (1 : ℝ) else -1) from
    funext (counterexampleEps_def k)]
  exact (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
    (measurable_pi_apply k)

private lemma norm_eps (k : ℕ) (ω : ℕ → Bool) : ‖counterexampleEps k ω‖ = 1 := by
  simp only [counterexampleEps_def, Real.norm_eq_abs]; split_ifs <;> norm_num

private lemma integrable_eps (k : ℕ) : Integrable (counterexampleEps k) counterexampleMeasure :=
  Integrable.of_bound (measurable_eps k).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ (norm_eps k ω).le)

private lemma stronglyMeasurable_eps_comap (k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance]
      (counterexampleEps k) := by
  rw [show counterexampleEps k = fun ω ↦ (if ω k then (1 : ℝ) else -1) from
    funext (counterexampleEps_def k)]
  exact ((measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
    (comap_measurable (fun ω : ℕ → Bool ↦ ω k))).stronglyMeasurable

private lemma iIndepFun_coords :
    iIndepFun (fun (j : ℕ) (ω : ℕ → Bool) ↦ ω j) counterexampleMeasure := by
  rw [counterexampleMeasure_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)

private lemma isDiscretePastFuturePair_counterexample :
    IsDiscretePastFuturePair counterexampleMeasure witnessPast witnessFuture := by
  rw [isDiscretePastFuturePair_def]
  refine ⟨fun k ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le,
    fun k ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le,
    fun k₁ k₂ hk ↦ iSup₂_le fun j hj ↦ le_iSup₂ (f := fun j (_ : j ∈ Set.Iic (k₂ + 1)) ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) j
      (Set.mem_Iic.mpr (by simp only [Set.mem_Iic] at hj; omega)),
    fun k₁ k₂ hk ↦ iSup₂_le fun j hj ↦ le_iSup₂ (f := fun j (_ : j ∈ Set.Ioi (k₁ + 1)) ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) j
      (Set.mem_Ioi.mpr (by simp only [Set.mem_Ioi] at hj; omega)),
    fun k ↦ indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le)
      iIndepFun_coords (Set.Iic_disjoint_Ioi le_rfl)⟩

private lemma stronglyMeasurable_eps_past {j k : ℕ} (hjk : j ≤ k + 1) :
    StronglyMeasurable[witnessPast k] (counterexampleEps j) :=
  (stronglyMeasurable_eps_comap j).mono (le_iSup₂ (f := fun i (_ : i ∈ Set.Iic (k + 1)) ↦
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance) j (Set.mem_Iic.mpr hjk))

private lemma stronglyMeasurable_eps_future {j k : ℕ} (hjk : k + 1 < j) :
    StronglyMeasurable[witnessFuture k] (counterexampleEps j) :=
  (stronglyMeasurable_eps_comap j).mono (le_iSup₂ (f := fun i (_ : i ∈ Set.Ioi (k + 1)) ↦
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance) j (Set.mem_Ioi.mpr hjk))

private lemma integral_eps_zero (k : ℕ) :
    ∫ ω, counterexampleEps k ω ∂counterexampleMeasure = 0 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hfin : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  have heq : counterexampleEps k = fun ω ↦ f (ω k) := funext (counterexampleEps_def k)
  rw [heq, ← integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable,
    counterexampleMeasure_def, Measure.infinitePi_map_eval, counterexampleCoinMeasure_def,
    integral_add_measure (.of_finite) (.of_finite), integral_smul_measure, integral_smul_measure]
  simp [f]

private lemma integral_eps_mul_ite (j k : ℕ) :
    ∫ ω, counterexampleEps j ω * counterexampleEps k ω ∂counterexampleMeasure =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    have hsq : ∀ ω, counterexampleEps j ω * counterexampleEps j ω = 1 := fun ω ↦ by
      simp only [counterexampleEps_def]; split_ifs <;> norm_num
    simp [hsq, probReal_univ]
  · simp only [hjk, ↓reduceIte]
    have hint_mul : Integrable (fun ω ↦ counterexampleEps k ω * counterexampleEps j ω)
        counterexampleMeasure := Integrable.of_bound
      ((measurable_eps k).mul (measurable_eps j)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
          norm_eps, norm_eps, mul_one])
    have hce : counterexampleMeasure[counterexampleEps j |
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance]
        =ᵐ[counterexampleMeasure] 0 := by
      filter_upwards [condExp_indep_eq (measurable_pi_apply j).comap_le
        (measurable_pi_apply k).comap_le (stronglyMeasurable_eps_comap j)
        (iIndepFun_coords.indepFun hjk)] with ω hω
      rw [hω, integral_eps_zero j, Pi.zero_apply]
    have hpull := condExp_mul_of_stronglyMeasurable_left (f := counterexampleEps k)
      (g := counterexampleEps j) (m := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance)
      (stronglyMeasurable_eps_comap k) hint_mul (integrable_eps j)
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm (counterexampleEps j ω) _),
      ← integral_condExp (measurable_pi_apply k).comap_le]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, hce] with ω h1 h2
    change counterexampleMeasure[counterexampleEps k * counterexampleEps j |
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance] ω = 0
    have h1' : counterexampleMeasure[counterexampleEps k * counterexampleEps j |
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance] ω =
        counterexampleEps k ω * counterexampleMeasure[counterexampleEps j |
          MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance] ω := h1
    have h2' : counterexampleMeasure[counterexampleEps j |
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance] ω = 0 := h2
    rw [h1', h2', mul_zero]

private lemma isDiscreteLMixing_affine_epsPair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (c e₀ e₁ : E) :
    IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture
      (fun k ω ↦ c + counterexampleEps k ω • e₀ + counterexampleEps (k + 1) ω • e₁) := by
  let X : ℕ → (ℕ → Bool) → E :=
    fun k ω ↦ c + counterexampleEps k ω • e₀ + counterexampleEps (k + 1) ω • e₁
  let B : ℝ := ‖c‖ + ‖e₀‖ + ‖e₁‖
  have hB_nn : 0 ≤ B := add_nonneg (add_nonneg (norm_nonneg c) (norm_nonneg e₀)) (norm_nonneg e₁)
  have hnorm : ∀ k ω, ‖X k ω‖ ≤ B := fun k ω ↦ by
    calc ‖X k ω‖
        ≤ ‖c + counterexampleEps k ω • e₀‖ + ‖counterexampleEps (k + 1) ω • e₁‖ :=
          norm_add_le _ _
      _ ≤ (‖c‖ + ‖counterexampleEps k ω • e₀‖) + ‖counterexampleEps (k + 1) ω • e₁‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = B := by rw [norm_smul, norm_smul, norm_eps, norm_eps, one_mul, one_mul]
  have hsm_past : ∀ k : ℕ, StronglyMeasurable[witnessPast k] (X k) := fun k ↦
    (stronglyMeasurable_const.add ((stronglyMeasurable_eps_past (by omega)).smul_const e₀)).add
      ((stronglyMeasurable_eps_past le_rfl).smul_const e₁)
  have hae : ∀ k : ℕ, AEStronglyMeasurable (X k) counterexampleMeasure := fun k ↦
    ((hsm_past k).mono (isDiscretePastFuturePair_counterexample.past_le k)).aestronglyMeasurable
  have hbdd_eLp : ∀ (q : ℝ≥0) (hq : 1 ≤ q) (k : ℕ),
      eLpNorm (X k) q counterexampleMeasure ≤ ENNReal.ofReal B := fun q hq k ↦ by
    have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hq).ne'
    refine (eLpNorm_mono_ae_real (hae k) (Eventually.of_forall (hnorm k))).trans ?_
    rw [eLpNorm_const B hq0 (IsProbabilityMeasure.ne_zero counterexampleMeasure), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal hB_nn]
  have htail : ∀ (q : ℝ≥0) (τ : ℕ), 2 ≤ τ →
      (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
        eLpNorm (fun ω ↦ X k ω - (counterexampleMeasure[X k | witnessFuture (k - τ)]) ω)
          q counterexampleMeasure) = 0 := fun q τ hτ ↦
    le_antisymm (iSup₂_le fun k hk ↦ by
      have hsm_fut : StronglyMeasurable[witnessFuture (k - τ)] (X k) :=
        (stronglyMeasurable_const.add
          ((stronglyMeasurable_eps_future (by omega)).smul_const e₀)).add
          ((stronglyMeasurable_eps_future (by omega)).smul_const e₁)
      have hce := condExp_of_stronglyMeasurable (isDiscretePastFuturePair_counterexample.future_le
        (k - τ)) hsm_fut (Integrable.of_bound (hae k) B (Eventually.of_forall (hnorm k)))
      rw [show (fun ω ↦ X k ω - (counterexampleMeasure[X k | witnessFuture (k - τ)]) ω) = 0
        from funext fun ω ↦ by rw [hce]; exact sub_self _, eLpNorm_zero]) bot_le
  rw [isDiscreteLMixing_def]
  refine ⟨isDiscretePastFuturePair_counterexample, hsm_past,
    fun q hq ↦ (iSup_le (hbdd_eLp q hq)).trans_lt ENNReal.ofReal_lt_top, fun q hq ↦ ?_⟩
  rw [tsum_eq_sum (s := Finset.range 2) (fun τ hτ ↦ htail q τ (by simp at hτ; omega))]
  refine ENNReal.sum_lt_top.mpr fun τ _ ↦ (iSup₂_le fun k _ ↦
    (eLpNorm_sub_condExp_le_two_mul hq).trans
      (mul_le_mul_of_nonneg_left (hbdd_eLp q hq k) zero_le_two)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_ne_top 2).lt_top ENNReal.ofReal_lt_top)

private lemma integral_affine_epsPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c e₀ e₁ : E) (k : ℕ) :
    ∫ ω, (c + counterexampleEps k ω • e₀ + counterexampleEps (k + 1) ω • e₁)
      ∂counterexampleMeasure = c := by
  let S₀ : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight e₀
  let S₁ : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight e₁
  have hi0 : Integrable (fun ω ↦ counterexampleEps k ω • e₀) counterexampleMeasure :=
    S₀.integrable_comp (integrable_eps k)
  have hi1 : Integrable (fun ω ↦ counterexampleEps (k + 1) ω • e₁) counterexampleMeasure :=
    S₁.integrable_comp (integrable_eps (k + 1))
  have h0 : ∫ ω, counterexampleEps k ω • e₀ ∂counterexampleMeasure = 0 := by
    change ∫ ω, S₀ (counterexampleEps k ω) ∂counterexampleMeasure = 0
    rw [S₀.integral_comp_comm (integrable_eps k), integral_eps_zero k, map_zero]
  have h1 : ∫ ω, counterexampleEps (k + 1) ω • e₁ ∂counterexampleMeasure = 0 := by
    change ∫ ω, S₁ (counterexampleEps (k + 1) ω) ∂counterexampleMeasure = 0
    rw [S₁.integral_comp_comm (integrable_eps (k + 1)), integral_eps_zero (k + 1), map_zero]
  calc ∫ ω, (c + counterexampleEps k ω • e₀ + counterexampleEps (k + 1) ω • e₁)
        ∂counterexampleMeasure
      = ∫ ω, (c + counterexampleEps k ω • e₀) ∂counterexampleMeasure +
          ∫ ω, counterexampleEps (k + 1) ω • e₁ ∂counterexampleMeasure :=
        integral_add ((integrable_const c).add hi0) hi1
    _ = (∫ _ω, c ∂counterexampleMeasure +
          ∫ ω, counterexampleEps k ω • e₀ ∂counterexampleMeasure) + 0 := by
        rw [h1]; congr 1; exact integral_add (integrable_const c) hi0
    _ = c := by simp [integral_const, probReal_univ, h0]

private lemma witnessZeroMeanVec_eq_affine (k : ℕ) :
    witnessZeroMeanVec k = fun ω ↦ (0 : EuclideanSpace ℂ (Fin 2)) +
      counterexampleEps k ω • toComplexVec (WithLp.toLp 2 ![1, 0]) +
      counterexampleEps (k + 1) ω • toComplexVec (WithLp.toLp 2 ![0, 1]) := by
  funext ω; ext i; fin_cases i <;> simp [witnessZeroMeanVec_def, Complex.real_smul]

private lemma witnessZeroMeanMat_eq_affine (k : ℕ) :
    witnessZeroMeanMat k = fun ω ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ) +
      counterexampleEps k ω • Matrix.diagonal ![(1 : ℂ), 0] +
      counterexampleEps (k + 1) ω • Matrix.diagonal ![0, (1 : ℂ)] := by
  funext ω; ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessZeroMeanMat_def, Complex.real_smul]

private lemma witnessStatProcess_eq_affine (k : ℕ) :
    witnessStatProcess k = fun ω ↦ WithLp.toLp 2 ![1, 1] +
      counterexampleEps k ω • WithLp.toLp 2 ![1, 0] +
      counterexampleEps (k + 1) ω • WithLp.toLp 2 ![0, 1] := by
  funext ω; ext i; fin_cases i <;> simp [witnessStatProcess_def]

private lemma isDiscreteLMixing_witnessStatProcess :
    IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture
      witnessStatProcess := by
  rw [show witnessStatProcess = fun k ω ↦ WithLp.toLp 2 ![1, 1] +
      counterexampleEps k ω • WithLp.toLp 2 ![1, 0] +
      counterexampleEps (k + 1) ω • WithLp.toLp 2 ![0, 1] from
    funext witnessStatProcess_eq_affine]
  exact isDiscreteLMixing_affine_epsPair _ _ _

private noncomputable def matrixEntryProj2 (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun A ↦ by change |A a b| ≤ 1 * ‖A‖; rw [one_mul]; simpa [Real.norm_eq_abs] using
      Matrix.norm_apply_le_frobenius_norm A a b)

private lemma isSecondOrderStationary_witnessStatProcess :
    IsSecondOrderStationary counterexampleMeasure witnessStatProcess := by
  have hmean : ∀ i : ℕ, ∫ ω, witnessStatProcess i ω ∂counterexampleMeasure =
      WithLp.toLp 2 ![1, 1] := fun i ↦ by
    rw [witnessStatProcess_eq_affine i]; exact integral_affine_epsPair _ _ _ i
  have hpm : processMean counterexampleMeasure witnessStatProcess = WithLp.toLp 2 ![1, 1] := by
    rw [processMean_def]; exact hmean 0
  rw [isSecondOrderStationary_def]
  refine ⟨fun i ↦ (hmean i).trans hpm.symm, fun i j k hik hjk ↦ ?_⟩
  have hcentered : ∀ r ω, witnessStatProcess r ω -
      processMean counterexampleMeasure witnessStatProcess =
      WithLp.toLp 2 ![counterexampleEps r ω, counterexampleEps (r + 1) ω] := fun r ω ↦ by
    rw [hpm]; ext a; fin_cases a <;> simp [witnessStatProcess_def]
  have hint_outer : ∀ r s : ℕ, Integrable (fun ω ↦
      outerReal (witnessStatProcess r ω - processMean counterexampleMeasure witnessStatProcess)
        (witnessStatProcess s ω - processMean counterexampleMeasure witnessStatProcess))
      counterexampleMeasure := fun r s ↦ by
    have hsm : ∀ t, AEStronglyMeasurable (fun ω ↦
        witnessStatProcess t ω - processMean counterexampleMeasure witnessStatProcess)
        counterexampleMeasure := fun t ↦
      ((isDiscreteLMixing_witnessStatProcess.stronglyMeasurable t).mono
        (isDiscretePastFuturePair_counterexample.past_le t)).aestronglyMeasurable.sub
        aestronglyMeasurable_const
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        outerReal p.1 p.2) := by
      rw [show (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          outerReal p.1 p.2) = fun p ↦ Matrix.of fun a b ↦ p.1.ofLp a * p.2.ofLp b from
        funext fun p ↦ by ext a b; rw [outerReal_apply]; rfl]
      exact continuous_matrix fun a b ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) b).comp continuous_snd)
    have hbd : ∀ t ω, ‖witnessStatProcess t ω -
        processMean counterexampleMeasure witnessStatProcess‖ ≤ 2 := fun t ω ↦ by
      rw [hcentered t ω, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := norm_eps t ω
      have h1 := norm_eps (t + 1) ω
      change √(‖counterexampleEps t ω‖ ^ 2 + ‖counterexampleEps (t + 1) ω‖ ^ 2) ≤ 2
      rw [h0, h1]
      exact (Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ^ 2 + 1 ^ 2 ≤ 4)).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    refine Integrable.of_bound (hcont.comp_aestronglyMeasurable ((hsm r).prodMk (hsm s))) 4
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_outerReal]
    exact (mul_le_mul (hbd r ω) (hbd s ω) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hentry : ∀ (r s : ℕ) (a b : Fin 2),
      (∫ ω, outerReal (witnessStatProcess r ω -
        processMean counterexampleMeasure witnessStatProcess)
        (witnessStatProcess s ω - processMean counterexampleMeasure witnessStatProcess)
        ∂counterexampleMeasure) a b = if r + a.val = s + b.val then 1 else 0 := fun r s a b ↦ by
    have hcomm := ((matrixEntryProj2 a b).integral_comp_comm (hint_outer r s)).symm
    change (matrixEntryProj2 a b) _ = _ at hcomm; change (matrixEntryProj2 a b) _ = _
    rw [hcomm, ← integral_eps_mul_ite (r + a.val) (s + b.val)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    change outerReal _ _ a b = _; rw [outerReal_apply, hcentered r ω, hcentered s ω]
    fin_cases a <;> fin_cases b <;> simp
  ext a b; rw [hentry (((i : ℤ) + k).toNat) i a b, hentry (((j : ℤ) + k).toNat) j a b]
  have h1 : (((i : ℤ) + k).toNat + a.val = i + b.val) ↔ (k + (a.val : ℤ) = (b.val : ℤ)) := by
    omega
  have h2 : (((j : ℤ) + k).toNat + a.val = j + b.val) ↔ (k + (a.val : ℤ) = (b.val : ℤ)) := by
    omega
  simp only [h1, h2]

end WitnessHelpers

section HighProbHelpers

private lemma norm_witnessStatProcess_le_three (k : ℕ) (ω : ℕ → Bool) :
    ‖witnessStatProcess k ω‖ ≤ 3 := by
  have hcomp : ∀ j : ℕ, |1 + counterexampleEps j ω| ^ 2 ≤ (4 : ℝ) := fun j ↦ by
    simp only [counterexampleEps_def]; split_ifs <;> norm_num
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  have hsum : ‖witnessStatProcess k ω 0‖ ^ 2 + ‖witnessStatProcess k ω 1‖ ^ 2 ≤ (9 : ℝ) := by
    simp only [witnessStatProcess_def, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    linarith [hcomp k, hcomp (k + 1)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

private lemma eLpNorm_witnessStatProcess_le_three (k : ℕ) {p : ℝ≥0} (hp : 1 ≤ p) :
    eLpNorm (witnessStatProcess k) p counterexampleMeasure ≤ ENNReal.ofReal 3 := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
  have hae : AEStronglyMeasurable (witnessStatProcess k) counterexampleMeasure :=
    ((isDiscreteLMixing_witnessStatProcess.stronglyMeasurable k).mono
      (isDiscretePastFuturePair_counterexample.past_le k)).aestronglyMeasurable
  refine (eLpNorm_mono_ae_real hae
    (Eventually.of_forall (norm_witnessStatProcess_le_three k))).trans ?_
  rw [eLpNorm_const (3 : ℝ) hp0 (IsProbabilityMeasure.ne_zero counterexampleMeasure), measure_univ,
    ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (by norm_num)]

private lemma momentBound_witnessStatProcess_le_three {p : ℝ≥0} (hp : 1 ≤ p) :
    momentBound counterexampleMeasure witnessStatProcess p ≤ 3 :=
  momentBound_le_of_bound (by norm_num) (fun k ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNorm_witnessStatProcess_le_three k hp)).trans_eq (ENNReal.toReal_ofReal (by norm_num)))
    (fun k ↦ isDiscreteLMixing_witnessStatProcess.eLpNorm_ne_top hp k)

private lemma mixingSum_witnessStatProcess_le_twelve {p : ℝ≥0} (hp : 1 ≤ p) :
    mixingSum counterexampleMeasure witnessFuture witnessStatProcess p ≤ 12 := by
  have hcoeff_le : ∀ τ : ℕ,
      mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess p τ ≤ 6 := by
    intro τ
    refine mixingCoeff_le_of_bound (by norm_num) (fun k _ ↦ ?_)
      (fun k _ ↦ isDiscreteLMixing_witnessStatProcess.eLpNorm_sub_condExp_ne_top hp τ k)
    have h2 : 2 * eLpNorm (witnessStatProcess k) p counterexampleMeasure ≤ ENNReal.ofReal 6 :=
      (mul_le_mul_of_nonneg_left (eLpNorm_witnessStatProcess_le_three k hp) zero_le_two).trans_eq
        (by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_sub_condExp_le_two_mul hp).trans h2)).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  have htail : ∀ τ : ℕ, 2 ≤ τ →
      mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess p τ = 0 := by
    intro τ hτ; rw [mixingCoeff_def]
    have hzero : (⨆ k : ℕ, ⨆ (_ : τ ≤ k), eLpNorm (fun ω ↦ witnessStatProcess k ω -
        (counterexampleMeasure[witnessStatProcess k | witnessFuture (k - τ)]) ω)
        p counterexampleMeasure) = 0 := le_antisymm (iSup₂_le fun k hk ↦ by
      have hsm_fut : StronglyMeasurable[witnessFuture (k - τ)] (witnessStatProcess k) := by
        rw [witnessStatProcess_eq_affine k]
        exact (stronglyMeasurable_const.add
          ((stronglyMeasurable_eps_future (by omega)).smul_const _)).add
          ((stronglyMeasurable_eps_future (by omega)).smul_const _)
      have hce := condExp_of_stronglyMeasurable
        (isDiscretePastFuturePair_counterexample.future_le (k - τ)) hsm_fut
        (isDiscreteLMixing_witnessStatProcess.integrable k)
      rw [show (fun ω ↦ witnessStatProcess k ω -
          (counterexampleMeasure[witnessStatProcess k | witnessFuture (k - τ)]) ω) = 0
        from funext fun ω ↦ by rw [hce]; exact sub_self _, eLpNorm_zero]) bot_le
    rw [hzero, ENNReal.toReal_zero]
  rw [mixingSum_def, tsum_eq_sum (s := Finset.range 2) (fun τ hτ ↦ htail τ (by simp at hτ; omega)),
    Finset.sum_range_succ, Finset.sum_range_one]
  linarith [hcoeff_le 0, hcoeff_le 1]

private lemma witnessWelchTaper_ne_zero : witnessWelchTaper ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp [witnessWelchTaper_def] at h0

private lemma stronglyMeasurable_segmentMean (i : ℕ) :
    StronglyMeasurable (segmentMean 2 1 witnessStatProcess i) := by
  rw [show segmentMean 2 1 witnessStatProcess i = fun ω ↦
      (2 : ℝ)⁻¹ • ∑ j ∈ Finset.range 2, witnessStatProcess (i * 1 + j) ω from
    funext (segmentMean_def 2 1 witnessStatProcess i)]
  exact (Finset.stronglyMeasurable_fun_sum (Finset.range 2) fun j _ ↦
    (isDiscreteLMixing_witnessStatProcess.stronglyMeasurable (i * 1 + j)).mono
      (isDiscretePastFuturePair_counterexample.past_le _)).const_smul (2 : ℝ)⁻¹

private lemma norm_runningMean_le_three {k : ℕ} (hk : 1 ≤ k) (ω : ℕ → Bool) :
    ‖runningMean 2 1 witnessStatProcess k ω‖ ≤ 3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hseg : ∀ i, ‖segmentMean 2 1 witnessStatProcess i ω‖ ≤ 3 := fun i ↦ by
    rw [segmentMean_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ)⁻¹ * ‖∑ j ∈ Finset.range 2, witnessStatProcess (i * 1 + j) ω‖
        ≤ (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range 2, ‖witnessStatProcess (i * 1 + j) ω‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * ∑ _j ∈ Finset.range 2, (3 : ℝ) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ norm_witnessStatProcess_le_three _ ω) (by positivity)
      _ = 3 := by norm_num
  rw [runningMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  calc (k : ℝ)⁻¹ * ‖∑ i ∈ Finset.range k, segmentMean 2 1 witnessStatProcess i ω‖
      ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, ‖segmentMean 2 1 witnessStatProcess i ω‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
    _ ≤ (k : ℝ)⁻¹ * ∑ _i ∈ Finset.range k, (3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hseg i) (inv_nonneg.mpr hk_pos.le)
    _ = 3 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hk_pos.ne', one_mul]

private lemma memLp_witnessAvgError {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞)
    (μhat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2))
    (hsm_μ : ∀ i, StronglyMeasurable (μhat i)) (hnorm_μ : ∀ i ω, ‖μhat i ω‖ ≤ 3) :
    MemLp (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
        outerComplex
          (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
            windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω))
          (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
            windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω)) -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess 0) p counterexampleMeasure := by
  have hw_valid : IsValidWindow 2 1 (welchWindow 2 witnessWelchTaper) :=
    isValidWindow_welch le_rfl (by norm_num) witnessWelchTaper_ne_zero
  have hsm_sf : ∀ i, StronglyMeasurable (fun ω ↦
      segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω) :=
    fun i ↦ by
      have heq : (fun ω ↦
          segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω) =
          fun ω ↦ ∑ j ∈ Finset.range 2, welchWindow 2 witnessWelchTaper j 0 •
            toComplexVecL (witnessStatProcess (i * 1 + j) ω) :=
        funext fun ω ↦ by rw [segmentFourier_def]; simp_rw [← toComplexVecL_apply]
      rw [heq]
      exact Finset.stronglyMeasurable_fun_sum (Finset.range 2) fun j _ ↦
        (toComplexVecL.continuous.comp_stronglyMeasurable
          ((isDiscreteLMixing_witnessStatProcess.stronglyMeasurable (i * 1 + j)).mono
            (isDiscretePastFuturePair_counterexample.past_le _))).const_smul
          (welchWindow 2 witnessWelchTaper j 0)
  have hsm_μc : ∀ i, StronglyMeasurable (fun ω ↦ toComplexVec (μhat i ω)) := fun i ↦ by
    simp_rw [← toComplexVecL_apply]
    exact toComplexVecL.continuous.comp_stronglyMeasurable (hsm_μ i)
  have hsm_avg : StronglyMeasurable (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
      outerComplex
        (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
          windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω))
        (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
          windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω)) -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess 0) :=
    StronglyMeasurable.sub
      ((Finset.stronglyMeasurable_fun_sum (Finset.range k) fun i _ ↦
        continuous_outerComplex.comp_stronglyMeasurable (StronglyMeasurable.prodMk
          ((hsm_sf i).sub
            ((hsm_μc i).const_smul (windowSum 2 (welchWindow 2 witnessWelchTaper) 0)))
          ((hsm_sf i).sub
            ((hsm_μc i).const_smul (windowSum 2 (welchWindow 2 witnessWelchTaper) 0))))).const_smul
        (k : ℝ)⁻¹)
      stronglyMeasurable_const
  have hw_le1 : ∀ j ∈ Finset.range 2, ‖welchWindow 2 witnessWelchTaper j 0‖ ≤ 1 :=
    fun j hj ↦ by
      have hsq := Finset.single_le_sum
        (f := fun i ↦ ‖welchWindow 2 witnessWelchTaper i 0‖ ^ 2) (fun i _ ↦ sq_nonneg _) hj
      rw [((isValidWindow_def 2 1 (welchWindow 2 witnessWelchTaper)).mp hw_valid).2.2 0] at hsq
      nlinarith [norm_nonneg (welchWindow 2 witnessWelchTaper j 0)]
  have hnorm_sf : ∀ i ω,
      ‖segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω‖ ≤ 6 :=
    fun i ω ↦ by
      rw [segmentFourier_def]
      calc ‖∑ j ∈ Finset.range 2, welchWindow 2 witnessWelchTaper j 0 •
              toComplexVec (witnessStatProcess (i * 1 + j) ω)‖
          ≤ ∑ j ∈ Finset.range 2, ‖welchWindow 2 witnessWelchTaper j 0 •
              toComplexVec (witnessStatProcess (i * 1 + j) ω)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range 2, (3 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
            rw [norm_smul, norm_toComplexVec]
            exact (mul_le_mul (hw_le1 j hj) (norm_witnessStatProcess_le_three (i * 1 + j) ω)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul 3)
        _ = 6 := by norm_num
  have hnorm_ws : ‖windowSum 2 (welchWindow 2 witnessWelchTaper) 0‖ ≤ 2 :=
    (norm_windowSum_le_sqrt hw_valid 0).trans (by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]; exact Real.sqrt_le_sqrt (by norm_num))
  refine MemLp.of_bound hsm_avg.aestronglyMeasurable
    (144 + ‖expectedSegmentSpectrum counterexampleMeasure 2 1
      (welchWindow 2 witnessWelchTaper) witnessStatProcess 0‖)
    (Eventually.of_forall fun ω ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hterm : ∀ i, ‖outerComplex
      (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
        windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω))
      (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
        windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω))‖ ≤ 144 :=
    fun i ↦ by
      rw [norm_outerComplex]
      have hd : ‖segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
          windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω)‖ ≤ 12 :=
        (norm_sub_le _ _).trans (by
          rw [norm_smul, norm_toComplexVec]
          linarith [hnorm_sf i ω, mul_le_mul hnorm_ws (hnorm_μ i ω) (norm_nonneg _) (by norm_num)])
      nlinarith [norm_nonneg
        (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
          windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω))]
  have havg_le : ‖(k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex
      (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
        windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω))
      (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
        windowSum 2 (welchWindow 2 witnessWelchTaper) 0 • toComplexVec (μhat i ω))‖ ≤ 144 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    calc (k : ℝ)⁻¹ * ‖∑ i ∈ Finset.range k, outerComplex _ _‖
        ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, ‖outerComplex _ _‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
      _ ≤ (k : ℝ)⁻¹ * ∑ _i ∈ Finset.range k, (144 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
            (inv_nonneg.mpr hk_pos.le)
      _ = 144 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hk_pos.ne', one_mul]
  exact (norm_sub_le _ _).trans (add_le_add havg_le le_rfl)

private lemma memLp_witnessBatchError {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) :
    MemLp (fun ω ↦
      batchSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess 0) p counterexampleMeasure := by
  have hsm_run : StronglyMeasurable (runningMean 2 1 witnessStatProcess k) := by
    rw [show runningMean 2 1 witnessStatProcess k = fun ω ↦
        (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, segmentMean 2 1 witnessStatProcess i ω from
      funext (runningMean_def 2 1 witnessStatProcess k)]
    exact (Finset.stronglyMeasurable_fun_sum (Finset.range k) fun i _ ↦
      stronglyMeasurable_segmentMean i).const_smul (k : ℝ)⁻¹
  have heq : (fun ω ↦
      batchSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess 0) =
    fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
        outerComplex
          (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
            windowSum 2 (welchWindow 2 witnessWelchTaper) 0 •
              toComplexVec (runningMean 2 1 witnessStatProcess k ω))
          (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
            windowSum 2 (welchWindow 2 witnessWelchTaper) 0 •
              toComplexVec (runningMean 2 1 witnessStatProcess k ω)) -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess 0 :=
    funext fun ω ↦ by rw [batchSpectrumEst_def]
  rw [heq]
  exact memLp_witnessAvgError hk p (fun _ ↦ runningMean 2 1 witnessStatProcess k)
    (fun _ ↦ hsm_run) (fun _ ω ↦ norm_runningMean_le_three hk ω)

private lemma memLp_witnessOnlineError {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) :
    MemLp (fun ω ↦
      onlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess 0) p counterexampleMeasure := by
  have hsm_on : ∀ i, StronglyMeasurable (onlineMeanEst 2 1 witnessStatProcess i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      rw [show onlineMeanEst 2 1 witnessStatProcess 0 = fun _ ↦ 0 from
        funext (onlineMeanEst_zero 2 1 _)]
      exact stronglyMeasurable_const
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
      rw [show onlineMeanEst 2 1 witnessStatProcess i = runningMean 2 1 witnessStatProcess i from
          funext (onlineMeanEst_eq_runningMean 2 1 witnessStatProcess hi1),
        show runningMean 2 1 witnessStatProcess i = fun ω ↦
          (i : ℝ)⁻¹ • ∑ j ∈ Finset.range i, segmentMean 2 1 witnessStatProcess j ω from
          funext (runningMean_def 2 1 witnessStatProcess i)]
      exact (Finset.stronglyMeasurable_fun_sum (Finset.range i) fun j _ ↦
        stronglyMeasurable_segmentMean j).const_smul (i : ℝ)⁻¹
  have hnorm_on : ∀ i ω, ‖onlineMeanEst 2 1 witnessStatProcess i ω‖ ≤ 3 := fun i ω ↦ by
    by_cases hi : i = 0
    · subst hi; rw [onlineMeanEst_zero, norm_zero]; norm_num
    · rw [onlineMeanEst_eq_runningMean 2 1 witnessStatProcess (Nat.one_le_iff_ne_zero.mpr hi) ω]
      exact norm_runningMean_le_three (Nat.one_le_iff_ne_zero.mpr hi) ω
  have heq : (fun ω ↦
      onlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess 0) =
    fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
        outerComplex
          (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
            windowSum 2 (welchWindow 2 witnessWelchTaper) 0 •
              toComplexVec (onlineMeanEst 2 1 witnessStatProcess i ω))
          (segmentFourier 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω -
            windowSum 2 (welchWindow 2 witnessWelchTaper) 0 •
              toComplexVec (onlineMeanEst 2 1 witnessStatProcess i ω)) -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess 0 :=
    funext fun ω ↦ by rw [onlineSpectrumEst_eq_avg 2 1 _ _ hk 0 ω]
  rw [heq]
  exact memLp_witnessAvgError hk p (onlineMeanEst 2 1 witnessStatProcess) hsm_on hnorm_on

private lemma witness_const_bounds_le {q : ℝ≥0} (hq : 1 ≤ q) :
    (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q)) ^ 3 *
        constC2 counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * q)) +
      2 * constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q) *
        constMeanC counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * q) +
      (constMeanC counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * q)) ^ 2 ≤
      300000 * (q : ℝ) ^ 2) ∧
    constOnlineB counterexampleMeasure witnessFuture witnessStatProcess 2 1 q ≤
      300000 * (q : ℝ) ^ 2 ∧
    ((momentBound counterexampleMeasure witnessStatProcess (4 * q)) ^ 2 +
      2 * constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q) *
        momentBound counterexampleMeasure witnessStatProcess (4 * q)) ≤ 500 * (q : ℝ) ^ 2 := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := q.coe_nonneg
  have hge1 : (1 : ℝ≥0) ≤ 2 * (2 * q) := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 * (2 * (q : ℝ)))
  have hM := momentBound_witnessStatProcess_le_three hge1
  have hG : mixingSum counterexampleMeasure witnessFuture witnessStatProcess (2 * (2 * q)) ≤ 12 :=
    mixingSum_witnessStatProcess_le_twelve hge1
  have hc1 : constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q) ≤
      68 * Real.sqrt (q : ℝ) := by
    have hcoef_le : 2 * ((2 * q : ℝ≥0) : ℝ) - 1 ≤ 8 * (q : ℝ) := by push_cast; linarith
    have hrad : (2 * ((2 * q : ℝ≥0) : ℝ) - 1) *
        momentBound counterexampleMeasure witnessStatProcess (2 * (2 * q)) *
        mixingSum counterexampleMeasure witnessFuture witnessStatProcess (2 * (2 * q)) ≤
        (17 * Real.sqrt (q : ℝ)) ^ 2 := by
      have h1 := mul_le_mul
        (mul_le_mul hcoef_le hM (momentBound_nonneg _ _ _) (by positivity))
        hG (mixingSum_nonneg _ _ _ _) (by positivity)
      calc _ ≤ (8 * (q : ℝ)) * 3 * 12 := h1
        _ ≤ 289 * (q : ℝ) := by linarith
        _ = (17 * Real.sqrt (q : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq_nn]; norm_num
    rw [constC1_def]
    calc 4 * Real.sqrt _ ≤ 4 * Real.sqrt ((17 * Real.sqrt (q : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
      _ = 68 * Real.sqrt (q : ℝ) := by
          rw [Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg (q : ℝ)))]; ring
  have hc1_nn : 0 ≤ constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q) :=
    by rw [constC1_def]; positivity
  have hc2 : constC2 counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * q) ≤
      296 * Real.sqrt (q : ℝ) := by
    have h1sq : 1 ≤ Real.sqrt (q : ℝ) := Real.one_le_sqrt.mpr hqR
    rw [constC2_def, show (((2 - 1) / 1 : ℕ) + 1 : ℝ) = 2 by norm_num]; linarith
  have hc2_nn : 0 ≤ constC2 counterexampleMeasure witnessFuture witnessStatProcess 2 1
      (2 * q) := by
    rw [constC2_def]
    exact add_nonneg (mul_nonneg (by positivity) hc1_nn)
      (mul_nonneg (by positivity) (mixingSum_nonneg _ _ _ _))
  have hcmean : constMeanC counterexampleMeasure witnessFuture witnessStatProcess 2 1
      (2 * q) ≤ 136 * Real.sqrt (q : ℝ) := by
    rw [constMeanC_def, show (((2 - 1) / 1 : ℕ) + 1 : ℝ) = 2 by norm_num]; linarith
  have hcm_nn : 0 ≤ constMeanC counterexampleMeasure witnessFuture witnessStatProcess
      2 1 (2 * q) := by rw [constMeanC_def]; exact mul_nonneg hc1_nn (by positivity)
  have hsqrt : 4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
      (constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q)) ^ 3 *
      constC2 counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * q)) ≤
      200000 * (q : ℝ) ^ 2 := by
    have hq3_le_q4 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := by
      calc (q : ℝ) ^ 3 = (q : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (q : ℝ) ^ 3 * (q : ℝ) := mul_le_mul_of_nonneg_left hqR (pow_nonneg hq_nn 3)
        _ = (q : ℝ) ^ 4 := by ring
    have hprod_le : 6 * (2 * (q : ℝ) - 1) *
        (constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q)) ^ 3 *
        constC2 counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * q) ≤
        (50000 * (q : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul (by linarith : 6 * (2 * (q : ℝ) - 1) ≤ 24 * (q : ℝ))
        (pow_le_pow_left₀ hc1_nn hc1 3) (pow_nonneg hc1_nn 3) (by positivity)
      have h2 := mul_le_mul h1 hc2 hc2_nn (by positivity)
      have hsq4 : (q : ℝ) * (Real.sqrt (q : ℝ)) ^ 3 * Real.sqrt (q : ℝ) = (q : ℝ) ^ 3 := by
        have : (Real.sqrt (q : ℝ)) ^ 3 * Real.sqrt (q : ℝ) = (Real.sqrt (q : ℝ) ^ 2) ^ 2 := by
          ring
        rw [mul_assoc, this, Real.sq_sqrt hq_nn]; ring
      calc _ ≤ (24 * (q : ℝ)) * (68 * Real.sqrt (q : ℝ)) ^ 3 * (296 * Real.sqrt (q : ℝ)) := h2
        _ = (24 * 68 ^ 3 * 296) * (q : ℝ) ^ 3 := by rw [← hsq4]; ring
        _ ≤ 50000 ^ 2 * (q : ℝ) ^ 4 :=
          mul_le_mul (by norm_num) hq3_le_q4 (by positivity) (by norm_num)
        _ = (50000 * (q : ℝ) ^ 2) ^ 2 := by ring
    calc 4 * Real.sqrt _ ≤ 4 * Real.sqrt ((50000 * (q : ℝ) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) (by norm_num)
      _ = 200000 * (q : ℝ) ^ 2 := by
          rw [Real.sqrt_sq (mul_nonneg (by norm_num) (sq_nonneg (q : ℝ)))]; ring
  have hc1cm : constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q) *
      constMeanC counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * q) ≤
      9248 * (q : ℝ) ^ 2 := by
    calc _ ≤ (68 * Real.sqrt (q : ℝ)) * (136 * Real.sqrt (q : ℝ)) :=
      mul_le_mul hc1 hcmean hcm_nn (by positivity)
      _ = 9248 * (Real.sqrt (q : ℝ)) ^ 2 := by ring
      _ = 9248 * (q : ℝ) := by rw [Real.sq_sqrt hq_nn]
      _ ≤ 9248 * (q : ℝ) ^ 2 := by nlinarith
  have hcm2 : (constMeanC counterexampleMeasure witnessFuture witnessStatProcess 2 1
      (2 * q)) ^ 2 ≤ 18496 * (q : ℝ) ^ 2 := by
    calc _ ≤ (136 * Real.sqrt (q : ℝ)) ^ 2 := pow_le_pow_left₀ hcm_nn hcmean 2
      _ = 18496 * (Real.sqrt (q : ℝ)) ^ 2 := by ring
      _ = 18496 * (q : ℝ) := by rw [Real.sq_sqrt hq_nn]
      _ ≤ 18496 * (q : ℝ) ^ 2 := by nlinarith
  have hM4q : momentBound counterexampleMeasure witnessStatProcess (4 * q) ≤ 3 :=
    momentBound_witnessStatProcess_le_three (p := 4 * q)
      (by exact_mod_cast (by linarith : (1 : ℝ) ≤ 4 * (q : ℝ)))
  have hA2_cross : constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * q) *
      momentBound counterexampleMeasure witnessStatProcess (4 * q) ≤ 204 * (q : ℝ) ^ 2 := by
    have hsqrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      have : Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hq_nn] at this
    calc _ ≤ (68 * Real.sqrt (q : ℝ)) * 3 :=
      mul_le_mul hc1 hM4q (momentBound_nonneg _ _ _) (by positivity)
      _ ≤ 204 * (q : ℝ) := by linarith
      _ ≤ 204 * (q : ℝ) ^ 2 := by nlinarith
  have hM4q2 : (momentBound counterexampleMeasure witnessStatProcess (4 * q)) ^ 2 ≤ 9 := by
    calc _ ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (momentBound_nonneg _ _ _) hM4q 2
      _ = 9 := by norm_num
  exact ⟨by nlinarith [sq_nonneg (q : ℝ)], by rw [constOnlineB_def]; nlinarith [sq_nonneg (q : ℝ)],
    by nlinarith [sq_nonneg (q : ℝ)]⟩

end HighProbHelpers

section NonVacuityWitnesses

/-- Unconditional joint-hypothesis non-vacuity witness for `theorem_L_mixing_sum`
(`thm:L_mixing_sum`) on `EuclideanSpace ℂ (Fin 2)` over `counterexampleMeasure`. -/
theorem nonvacuity_theorem_L_mixing_sum :
    IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture
      witnessZeroMeanVec ∧
    (∀ k : ℕ, ∫ ω, witnessZeroMeanVec k ω ∂counterexampleMeasure = 0) ∧
    witnessZeroMeanVec 0 ≠ 0 ∧
    (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range 2,
        (if k = 0 then (1 : ℂ) else Complex.I) • witnessZeroMeanVec k ω)
      ((2 * 2 : ℝ≥0) : ℝ≥0∞) counterexampleMeasure).toReal ≤
      2 * Real.sqrt (2 * (2 * 2 - 1 : ℝ) *
        momentBound counterexampleMeasure witnessZeroMeanVec (2 * 2) *
        mixingSum counterexampleMeasure witnessFuture witnessZeroMeanVec (2 * 2) *
        ∑ k ∈ Finset.range 2, ‖if k = 0 then (1 : ℂ) else Complex.I‖ ^ 2) := by
  have hmix : IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture
      witnessZeroMeanVec := by
    rw [show witnessZeroMeanVec = fun k ω ↦ (0 : EuclideanSpace ℂ (Fin 2)) +
        counterexampleEps k ω • toComplexVec (WithLp.toLp 2 ![1, 0]) +
        counterexampleEps (k + 1) ω • toComplexVec (WithLp.toLp 2 ![0, 1]) from
      funext witnessZeroMeanVec_eq_affine]
    exact isDiscreteLMixing_affine_epsPair _ _ _
  have hzero : ∀ k : ℕ, ∫ ω, witnessZeroMeanVec k ω ∂counterexampleMeasure = 0 := fun k ↦ by
    rw [witnessZeroMeanVec_eq_affine k]; exact integral_affine_epsPair _ _ _ k
  have hne : witnessZeroMeanVec 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : (ℕ → Bool) → EuclideanSpace ℂ (Fin 2) ↦ f (fun _ ↦ true) 0) h
    simp [witnessZeroMeanVec_def, counterexampleEps_def] at h0
  have hsum := theorem_L_mixing_sum hmix hzero (fun k ↦ if k = 0 then 1 else Complex.I) 2 2
    (by norm_num)
  rw [NNReal.coe_ofNat] at hsum
  exact ⟨hmix, hzero, hne, hsum⟩

/-- Unconditional joint-hypothesis non-vacuity witness for `theorem_L_mixing_sum_matrix`
(`thm:L_mixing_sum`) on `Matrix (Fin 2) (Fin 2) ℂ` over `counterexampleMeasure`. -/
theorem nonvacuity_theorem_L_mixing_sum_matrix :
    IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture
      witnessZeroMeanMat ∧
    (∀ k : ℕ, ∫ ω, witnessZeroMeanMat k ω ∂counterexampleMeasure = 0) ∧
    witnessZeroMeanMat 0 ≠ 0 ∧
    (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range 2,
        (if k = 0 then (1 : ℂ) else Complex.I) • witnessZeroMeanMat k ω)
      ((2 * 2 : ℝ≥0) : ℝ≥0∞) counterexampleMeasure).toReal ≤
      2 * Real.sqrt (2 * (2 * 2 - 1 : ℝ) *
        momentBound counterexampleMeasure witnessZeroMeanMat (2 * 2) *
        mixingSum counterexampleMeasure witnessFuture witnessZeroMeanMat (2 * 2) *
        ∑ k ∈ Finset.range 2, ‖if k = 0 then (1 : ℂ) else Complex.I‖ ^ 2) := by
  have hmix : IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture
      witnessZeroMeanMat := by
    rw [show witnessZeroMeanMat = fun k ω ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ) +
        counterexampleEps k ω • Matrix.diagonal ![(1 : ℂ), 0] +
        counterexampleEps (k + 1) ω • Matrix.diagonal ![0, (1 : ℂ)] from
      funext witnessZeroMeanMat_eq_affine]
    exact isDiscreteLMixing_affine_epsPair _ _ _
  have hzero : ∀ k : ℕ, ∫ ω, witnessZeroMeanMat k ω ∂counterexampleMeasure = 0 := fun k ↦ by
    rw [witnessZeroMeanMat_eq_affine k]; exact integral_affine_epsPair _ _ _ k
  have hne : witnessZeroMeanMat 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : (ℕ → Bool) → Matrix (Fin 2) (Fin 2) ℂ ↦ f (fun _ ↦ true) 0 0) h
    simp [witnessZeroMeanMat_def, counterexampleEps_def] at h0
  have hsum := theorem_L_mixing_sum_matrix hmix hzero
    (fun k ↦ if k = 0 then 1 else Complex.I) 2 2 (by norm_num)
  rw [NNReal.coe_ofNat] at hsum
  exact ⟨hmix, hzero, hne, hsum⟩

/-- Unconditional joint-hypothesis non-vacuity witness (`n = 2`, `M = 2`, `K = 1`, `k = 2`,
`q = 2`, `s = 0`, nonzero mean, strict window overlap $1 \le K < M$) instantiating Lemma 1,
Lemma 2, Theorem 2, Theorem 3, and Proposition 1 (Bartlett and repaired Welch). -/
theorem nonvacuity_estimators_and_bias :
    IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture
      witnessStatProcess ∧
    IsSecondOrderStationary counterexampleMeasure witnessStatProcess ∧
    processMean counterexampleMeasure witnessStatProcess ≠ 0 ∧
    IsValidWindow 2 1 (welchWindow 2 witnessWelchTaper) ∧
    IsValidWindow 2 2 (bartlettWindow 2) ∧
    witnessWelchTaper ≠ 0 ∧
    (IsDiscreteLMixing counterexampleMeasure (segmentPast witnessPast 2 1)
      (segmentFuture witnessFuture 2 1)
      (fun i ω ↦ centeredSegmentFourier counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω) ∧
    IsDiscreteLMixing counterexampleMeasure (segmentPast witnessPast 2 1)
      (segmentFuture witnessFuture 2 1)
      (fun i ω ↦ outerComplex
        (centeredSegmentFourier counterexampleMeasure 2 1
          (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω)
        (centeredSegmentFourier counterexampleMeasure 2 1
          (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω)) ∧
    momentBound counterexampleMeasure (fun i ω ↦ centeredSegmentFourier counterexampleMeasure 2 1
      (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω) (2 * 2) ≤
      constC1 counterexampleMeasure witnessFuture witnessStatProcess 2 ∧
    mixingSum counterexampleMeasure (segmentFuture witnessFuture 2 1)
      (fun i ω ↦ centeredSegmentFourier counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω) (2 * 2) ≤
      constC2 counterexampleMeasure witnessFuture witnessStatProcess 2 1 2 ∧
    momentBound counterexampleMeasure (fun i ω ↦ outerComplex
      (centeredSegmentFourier counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω)
      (centeredSegmentFourier counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω)) (2 * 2) ≤
      (constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * 2)) ^ 2 ∧
    mixingSum counterexampleMeasure (segmentFuture witnessFuture 2 1)
      (fun i ω ↦ outerComplex
        (centeredSegmentFourier counterexampleMeasure 2 1
          (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω)
        (centeredSegmentFourier counterexampleMeasure 2 1
          (welchWindow 2 witnessWelchTaper) witnessStatProcess i 0 ω)) (2 * 2) ≤
      6 * constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * 2) *
        constC2 counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * 2)) ∧
    (eLpNorm (fun ω ↦ onlineMeanEst 2 1 witnessStatProcess 2 ω -
        processMean counterexampleMeasure witnessStatProcess)
      ((2 * 2 : ℝ≥0) : ℝ≥0∞) counterexampleMeasure).toReal ≤
      constMeanC counterexampleMeasure witnessFuture witnessStatProcess 2 1 2 /
        (Real.sqrt 2 * Real.sqrt 2) ∧
    (eLpNorm (fun ω ↦
        batchSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess 2 0 ω -
        expectedSegmentSpectrum counterexampleMeasure 2 1
          (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
      (2 : ℝ≥0∞) counterexampleMeasure).toReal ≤
      (4 * Real.sqrt (6 * (2 * 2 - 1 : ℝ) *
        (constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * 2)) ^ 3 *
        constC2 counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * 2)) +
        2 * constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * 2) *
          constMeanC counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * 2) +
        (constMeanC counterexampleMeasure witnessFuture witnessStatProcess 2 1
          (2 * 2)) ^ 2) / Real.sqrt 2 ∧
    (eLpNorm (fun ω ↦
        onlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess 2 0 ω -
        expectedSegmentSpectrum counterexampleMeasure 2 1
          (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
      (2 : ℝ≥0∞) counterexampleMeasure).toReal ≤
      constOnlineB counterexampleMeasure witnessFuture witnessStatProcess 2 1 2 /
          Real.sqrt 2 +
        ((momentBound counterexampleMeasure witnessStatProcess (4 * 2)) ^ 2 +
          2 * constC1 counterexampleMeasure witnessFuture witnessStatProcess (2 * 2) *
            momentBound counterexampleMeasure witnessStatProcess (4 * 2)) *
          ((2 : ℝ) / (2 : ℝ)) ∧
    ‖powerSpectralDensity counterexampleMeasure witnessStatProcess 0 -
        expectedSegmentSpectrum counterexampleMeasure 2 2 (bartlettWindow 2)
          witnessStatProcess 0‖ ≤
      2 * momentBound counterexampleMeasure witnessStatProcess 2 *
        (∑' j : ℤ, if (2 : ℕ) ≤ j.natAbs then
          mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 j.natAbs
        else 0) +
      (2 * momentBound counterexampleMeasure witnessStatProcess 2 / 2) *
        ∑ j ∈ Finset.Ioo (-(2 : ℤ)) (2 : ℤ),
          (j.natAbs : ℝ) *
            mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 j.natAbs ∧
    ‖powerSpectralDensity counterexampleMeasure witnessStatProcess 0 -
        expectedSegmentSpectrum counterexampleMeasure 2 1
          (welchWindow 2 witnessWelchTaper) witnessStatProcess 0‖ ≤
      2 * momentBound counterexampleMeasure witnessStatProcess 2 *
        (∑' j : ℤ, if (2 : ℕ) ≤ j.natAbs then
          mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 j.natAbs
        else 0) +
      2 * momentBound counterexampleMeasure witnessStatProcess 2 *
        ∑ j ∈ Finset.Ioo (-(2 : ℤ)) (2 : ℤ),
          mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 j.natAbs *
            (1 - ∑ i ∈ Finset.Ico j.natAbs 2,
              (if h1 : i - j.natAbs < 2 then witnessWelchTaper ⟨i - j.natAbs, h1⟩ else 0) *
                (if h2 : i < 2 then witnessWelchTaper ⟨i, h2⟩ else 0) /
                  ‖witnessWelchTaper‖ ^ 2) ∧
    ‖(Matrix.toEuclideanLin
        (powerSpectralDensity counterexampleMeasure witnessStatProcess 0 -
          expectedSegmentSpectrum counterexampleMeasure 2 1
            (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)).toContinuousLinearMap‖ ≤
      2 * momentBound counterexampleMeasure witnessStatProcess 2 *
        (∑' j : ℤ, if (2 : ℕ) ≤ j.natAbs then
          mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 j.natAbs
        else 0) +
      2 * momentBound counterexampleMeasure witnessStatProcess 2 *
        ∑ j ∈ Finset.Ioo (-(2 : ℤ)) (2 : ℤ),
          mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 j.natAbs *
            (1 - ∑ i ∈ Finset.Ico j.natAbs 2,
              (if h1 : i - j.natAbs < 2 then witnessWelchTaper ⟨i - j.natAbs, h1⟩ else 0) *
                (if h2 : i < 2 then witnessWelchTaper ⟨i, h2⟩ else 0) /
                  ‖witnessWelchTaper‖ ^ 2) := by
  have hmix := isDiscreteLMixing_witnessStatProcess
  have hstat := isSecondOrderStationary_witnessStatProcess
  have hmean_ne : processMean counterexampleMeasure witnessStatProcess ≠ 0 := by
    have hpm : processMean counterexampleMeasure witnessStatProcess = WithLp.toLp 2 ![1, 1] := by
      rw [processMean_def, witnessStatProcess_eq_affine 0]; exact integral_affine_epsPair _ _ _ 0
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hpm.symm.trans h)
    simp at h0
  have hw_welch := isValidWindow_welch le_rfl (by norm_num) witnessWelchTaper_ne_zero
  have hw_bart := isValidWindow_bartlett (by norm_num : 1 ≤ 2)
  have hmean_err := lemma_mean_estimate_error hmix hstat (M := 2) (K := 1) (k := 2) (q := 2)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hbatch := theorem_main_batch hmix hstat hw_welch (k := 2) (q := 2)
    (by norm_num) (by norm_num) 0
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at hbatch
  have honline := theorem_main_online hmix hstat hw_welch (k := 2) (q := 2)
    le_rfl (by norm_num) 0
  simp only [ENNReal.coe_ofNat] at honline
  refine ⟨hmix, hstat, hmean_ne, hw_welch, hw_bart, witnessWelchTaper_ne_zero,
    lemma_L_mixing_constant_collection hmix hstat hw_welch (q := 2) (by norm_num) 0,
    hmean_err, hbatch, honline,
    proposition_bias_bartlett hmix hstat (by norm_num) le_rfl 0,
    proposition_bias_welch_repaired hmix hstat witnessWelchTaper witnessWelchTaper_ne_zero le_rfl 0,
    proposition_bias_welch_repaired_opNorm hmix hstat witnessWelchTaper
      witnessWelchTaper_ne_zero le_rfl 0⟩

/-- Unconditional joint-hypothesis non-vacuity witness for `theorem_highProb_batch`,
`theorem_highProb_online`, and `theorem_highProb_of_theorem_main_online` (`thm:highProb`): exhibits
concrete `a₁ > 0`, `a₂ > 0` with `r = 2` verifying uniform `MemLp` and polynomial $L^q$-moment
growth for all $k \ge 2$ and real $q \ge 1$ directly via `theorem_main_batch` and
`theorem_main_online`, and instantiates both tail bounds at $k = 2$, $\nu = 1/2$. -/
theorem nonvacuity_theorem_highProb :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ (0 : ℝ) < 2 ∧
      (∀ k : ℕ, 2 ≤ k → ∀ q : ℝ, 1 ≤ q →
        MemLp (fun ω ↦
            batchSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
            expectedSegmentSpectrum counterexampleMeasure 2 1
              (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
          (ENNReal.ofReal q) counterexampleMeasure ∧
        (eLpNorm (fun ω ↦
            batchSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
            expectedSegmentSpectrum counterexampleMeasure 2 1
              (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
          (ENNReal.ofReal q) counterexampleMeasure).toReal ≤
          (a₁ / Real.sqrt k) * q ^ (2 : ℝ)) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ q : ℝ, 1 ≤ q →
        MemLp (fun ω ↦
            onlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
            expectedSegmentSpectrum counterexampleMeasure 2 1
              (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
          (ENNReal.ofReal q) counterexampleMeasure ∧
        (eLpNorm (fun ω ↦
            onlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
            expectedSegmentSpectrum counterexampleMeasure 2 1
              (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
          (ENNReal.ofReal q) counterexampleMeasure).toReal ≤
          (a₁ / Real.sqrt k + a₂ * ((2 : ℝ) / (k : ℝ))) * q ^ (2 : ℝ)) ∧
      counterexampleMeasure.real {ω | (a₁ / Real.sqrt 2) * Real.exp 2 *
          max 1 ((Real.log ((1 / 2 : ℝ)⁻¹)) ^ (2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) <
        ‖batchSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess 2 0 ω -
          expectedSegmentSpectrum counterexampleMeasure 2 1
            (welchWindow 2 witnessWelchTaper) witnessStatProcess 0‖} ≤ 1 / 2 ∧
      counterexampleMeasure.real {ω | (a₁ / Real.sqrt 2 + a₂ * ((2 : ℝ) / (2 : ℝ))) *
          Real.exp 2 * max 1 ((Real.log ((1 / 2 : ℝ)⁻¹)) ^ (2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) <
        ‖onlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess 2 0 ω -
          expectedSegmentSpectrum counterexampleMeasure 2 1
            (welchWindow 2 witnessWelchTaper) witnessStatProcess 0‖} ≤ 1 / 2 := by
  have hmix := isDiscreteLMixing_witnessStatProcess
  have hstat := isSecondOrderStationary_witnessStatProcess
  have hw_welch := isValidWindow_welch le_rfl (by norm_num) witnessWelchTaper_ne_zero
  have hbatch_growth : ∀ k : ℕ, 2 ≤ k → ∀ q : ℝ, 1 ≤ q →
      MemLp (fun ω ↦
          batchSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
          expectedSegmentSpectrum counterexampleMeasure 2 1
            (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
        (ENNReal.ofReal q) counterexampleMeasure ∧
      (eLpNorm (fun ω ↦
          batchSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
          expectedSegmentSpectrum counterexampleMeasure 2 1
            (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
        (ENNReal.ofReal q) counterexampleMeasure).toReal ≤
        ((300000 : ℝ) / Real.sqrt k) * q ^ (2 : ℝ) := by
    intro k hk q hq
    have hk1 : 1 ≤ k := by omega
    have hq0 : 0 ≤ q := zero_le_one.trans hq
    have hqnn : (1 : ℝ≥0) ≤ q.toNNReal := Real.one_le_toNNReal.mpr hq
    have hq_coe : (q.toNNReal : ℝ) = q := Real.coe_toNNReal q hq0
    have hq_ofReal : ENNReal.ofReal q = (q.toNNReal : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, hq_coe]
    refine ⟨memLp_witnessBatchError hk1 (ENNReal.ofReal q), ?_⟩
    rw [hq_ofReal]
    have hconsts := (witness_const_bounds_le hqnn).1
    calc (eLpNorm _ (q.toNNReal : ℝ≥0∞) counterexampleMeasure).toReal
        ≤ _ / Real.sqrt k := theorem_main_batch hmix hstat hw_welch hk1 hqnn 0
      _ ≤ (300000 * (q.toNNReal : ℝ) ^ 2) / Real.sqrt k :=
          div_le_div_of_nonneg_right hconsts (Real.sqrt_nonneg k)
      _ = ((300000 : ℝ) / Real.sqrt k) * q ^ (2 : ℝ) := by rw [hq_coe, Real.rpow_two]; ring
  have honline_growth : ∀ k : ℕ, 2 ≤ k → ∀ q : ℝ, 1 ≤ q →
      MemLp (fun ω ↦
          onlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
          expectedSegmentSpectrum counterexampleMeasure 2 1
            (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
        (ENNReal.ofReal q) counterexampleMeasure ∧
      (eLpNorm (fun ω ↦
          onlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess k 0 ω -
          expectedSegmentSpectrum counterexampleMeasure 2 1
            (welchWindow 2 witnessWelchTaper) witnessStatProcess 0)
        (ENNReal.ofReal q) counterexampleMeasure).toReal ≤
        ((300000 : ℝ) / Real.sqrt k + (500 : ℝ) * ((2 : ℝ) / (k : ℝ))) * q ^ (2 : ℝ) := by
    intro k hk q hq
    have hk1 : 1 ≤ k := by omega
    have hq0 : 0 ≤ q := zero_le_one.trans hq
    have hqnn : (1 : ℝ≥0) ≤ q.toNNReal := Real.one_le_toNNReal.mpr hq
    have hq_coe : (q.toNNReal : ℝ) = q := Real.coe_toNNReal q hq0
    have hq_ofReal : ENNReal.ofReal q = (q.toNNReal : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, hq_coe]
    refine ⟨memLp_witnessOnlineError hk1 (ENNReal.ofReal q), ?_⟩
    rw [hq_ofReal]
    have hconsts := (witness_const_bounds_le hqnn).2
    calc (eLpNorm _ (q.toNNReal : ℝ≥0∞) counterexampleMeasure).toReal
        ≤ _ := theorem_main_online hmix hstat hw_welch hk hqnn 0
      _ ≤ (300000 * (q.toNNReal : ℝ) ^ 2) / Real.sqrt k +
            (500 * (q.toNNReal : ℝ) ^ 2) * ((2 : ℝ) / (k : ℝ)) :=
          add_le_add (div_le_div_of_nonneg_right hconsts.1 (Real.sqrt_nonneg k))
            (mul_le_mul_of_nonneg_right hconsts.2 (by positivity))
      _ = ((300000 : ℝ) / Real.sqrt k + (500 : ℝ) * ((2 : ℝ) / (k : ℝ))) * q ^ (2 : ℝ) := by
          rw [hq_coe, Real.rpow_two]; ring
  refine ⟨300000, 500, by norm_num, by norm_num, by norm_num, hbatch_growth, honline_growth, ?_, ?_⟩
  · exact theorem_highProb_batch witnessStatProcess 2 1 2 (welchWindow 2 witnessWelchTaper) 0
      (by norm_num) (hbatch_growth 2 le_rfl) (by norm_num) (by norm_num)
  · exact theorem_highProb_of_theorem_main_online hmix hstat hw_welch le_rfl 0 (by norm_num)
      (fun q hq ↦ by
        have hconsts := (witness_const_bounds_le hq).2
        calc _ ≤ (300000 * (q : ℝ) ^ 2) / Real.sqrt 2 +
              (500 * (q : ℝ) ^ 2) * ((2 : ℝ) / (2 : ℝ)) :=
            add_le_add (div_le_div_of_nonneg_right hconsts.1 (Real.sqrt_nonneg 2))
              (mul_le_mul_of_nonneg_right hconsts.2 (by positivity))
          _ = ((300000 : ℝ) / Real.sqrt 2 + (500 : ℝ) * ((2 : ℝ) / (2 : ℝ))) *
              (q : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring)
      (by norm_num) (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2504_00217
