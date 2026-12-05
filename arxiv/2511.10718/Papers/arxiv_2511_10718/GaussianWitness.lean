module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bracale, Moulinath Banerjee, Cong
   Shi, Yuekai Sun, "Online Price Competition under Generalized Linear Demands",
   arXiv:2511.10718 (v1), https://arxiv.org/abs/2511.10718. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10718.Contraction
public import Papers.arxiv_2511_10718.Defs
public import Papers.arxiv_2511_10718.GameAndNoise
public import Papers.arxiv_2511_10718.Regret
public import Papers.arxiv_2511_10718.RegretBounds

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Linear-Gaussian Duopoly and Theorem 4.1 Non-Vacuity Witness (Example 2.2)

This module constructs the concrete two-seller linear-regression / Gaussian duopoly from
Example 2.2 (`main.tex:240`) on $\mathcal{P} = [1, 3]^2$ with intercept $\alpha_{i,0} = 8$ and
true sensitivity vectors $\boldsymbol{\theta}_{1,0} = (-2, 1/4)$,
$\boldsymbol{\theta}_{2,0} = (1/4, -2)$:
1. **Structural assumptions and Nash equilibrium**: `duopolyParamSpace` (`BoundedParamSpace 2`),
   `duopolySmoothLink` (`SmoothLink 2` on the exact single-index domains $\mathcal{U}_i$),
   `duopolyGame` (`StrongConcaveContractionGame 2` with $\xi_i = 4$, interior best responses
   `duopolyGame_interior`, and $L_{\boldsymbol{\Gamma}} = 1/16$), and unique constrained Nash
   equilibrium $(32/15, 32/15)$ (`duopoly_isNashEquilibrium`).
2. **Gaussian `CanonicalExpFamilyModel` and Theorem 4.1 witness**: infinite product Gaussian
   probability model `gaussianExpFamilyModel` with variance $1$ and conditional mean
   $8 + \langle \boldsymbol{\theta}_{i,0}, \mathbf{p}^{(t+1)} \rangle$, closed-form `PML-GLUCB`
   estimators (`gaussianThetaHat`, `gaussianThetaTilde`) and trajectory verification
   (`gaussian_isPMLGLUCBTrajectory`) at $(T = 2, \lambda = 18, \gamma = 200)$, simultaneously
   applying `theorem_regret_pml_glucb` and the variation-explicit unconditional rate
   $C_0' + C_1'\bigl(N^2 \sqrt{T} \log T + \sqrt{(N \log T)/\lambda}\,\mathbb{E}[\sum_{t,j}
   |p_j^{(t+1)} - p_j^{(t)}|]\bigr)$ of `theorem_regret_pml_glucb_unconditional`
   (`gaussian_duopoly_regret_and_nash_witness`).

## Main declarations

- `Papers.arxiv_2511_10718.duopolyPMin`, `Papers.arxiv_2511_10718.duopolyPMax`,
  `Papers.arxiv_2511_10718.duopolyThetaTrue`, `Papers.arxiv_2511_10718.duopolyMu`,
  `Papers.arxiv_2511_10718.duopolyGamma`, `Papers.arxiv_2511_10718.duopolyParamSpace`,
  `Papers.arxiv_2511_10718.duopolySmoothLink`, `Papers.arxiv_2511_10718.duopolyGame`,
  `Papers.arxiv_2511_10718.duopolyGame_interior`,
  `Papers.arxiv_2511_10718.duopoly_isNashEquilibrium`.
- `Papers.arxiv_2511_10718.gaussianOmegaMeasure`,
  `Papers.arxiv_2511_10718.gaussianHistFilt`,
  `Papers.arxiv_2511_10718.gaussianExpFamilyModel`,
  `Papers.arxiv_2511_10718.gaussianThetaHat`,
  `Papers.arxiv_2511_10718.gaussianThetaTilde`,
  `Papers.arxiv_2511_10718.gaussian_isPMLGLUCBTrajectory`,
  `Papers.arxiv_2511_10718.gaussian_duopoly_regret_and_nash_witness`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_10718

/-! ### 1. Linear-Demand Duopoly Parameters, Game, and Nash Equilibrium -/

section DuopolyGameSetup

/-- Lower price limits $\underline{\mathbf{p}} = (1, 1)$ for the two-seller duopoly witness. -/
def duopolyPMin : Fin 2 → ℝ := ![1, 1]

/-- Upper price limits $\bar{\mathbf{p}} = (3, 3)$ for the two-seller duopoly witness. -/
def duopolyPMax : Fin 2 → ℝ := ![3, 3]

@[simp] lemma duopolyPMin_eq : duopolyPMin = ![1, 1] := by rfl
@[simp] lemma duopolyPMax_eq : duopolyPMax = ![3, 3] := by rfl

/-- True parameter vectors $\boldsymbol{\theta}_{1,0} = (-2, 1/4)$ and $\boldsymbol{\theta}_{2,0}
= (1/4, -2)$ for the two-seller duopoly witness. -/
noncomputable def duopolyThetaTrue : Fin 2 → (Fin 2 → ℝ) :=
  fun i j ↦ if j = i then (-2 : ℝ) else (1 / 4 : ℝ)

@[simp] lemma duopolyThetaTrue_apply (i j : Fin 2) :
    duopolyThetaTrue i j = if j = i then (-2 : ℝ) else (1 / 4 : ℝ) := by rfl

/-- Linear inverse link $\mu_i(u) = 8 + u$ for the two-seller duopoly witness. -/
def duopolyMu : Fin 2 → ℝ → ℝ :=
  fun _ ↦ linearLink 8

/-- Interior best-response map $\Gamma_i(\mathbf{p}_{-i}) = 2 + \frac{1}{16} p_{-i}$ for the
two-seller duopoly witness. -/
noncomputable def duopolyGamma : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun i p ↦ if i = 0 then 2 + (1 / 16 : ℝ) * p 1 else 2 + (1 / 16 : ℝ) * p 0

/-- Concrete `BoundedParamSpace 2` witness with $\underline{\beta}_i = \bar{\beta}_i = 2$,
$\Theta_i = \{\boldsymbol{\theta}_{i,0}\}$, and $B_{\theta_i} = 3$. -/
noncomputable def duopolyParamSpace : BoundedParamSpace 2 where
  betaMin := ![2, 2]
  betaMax := ![2, 2]
  thetaSet := fun i ↦ {duopolyThetaTrue i}
  thetaTrue := duopolyThetaTrue
  thetaBound := ![3, 3]
  betaMin_pos := fun i ↦ by fin_cases i <;> simp
  betaMin_le_betaMax := fun i ↦ by fin_cases i <;> simp
  thetaSet_compact := fun _ ↦ isCompact_singleton
  thetaSet_convex := fun i ↦ convex_singleton (duopolyThetaTrue i)
  thetaTrue_mem := fun i ↦ Set.mem_singleton (duopolyThetaTrue i)
  own_sensitivity_mem := fun i θ hθ ↦ by
    rw [Set.mem_singleton_iff.mp hθ]; fin_cases i <;> simp [duopolyThetaTrue]
  thetaBound_pos := fun i ↦ by fin_cases i <;> simp
  thetaBound_spec := fun i θ hθ ↦ by
    rw [Set.mem_singleton_iff.mp hθ, euclNorm_eq_sqrt_sum_sq, Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, duopolyThetaTrue, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.succ_ne_self]
      exact (Real.sqrt_le_sqrt (by norm_num : _ ≤ (3 : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        duopolyThetaTrue, ↓reduceIte]
      exact (Real.sqrt_le_sqrt (by norm_num : _ ≤ (3 : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))

@[simp] lemma duopolyParamSpace_thetaTrue :
    duopolyParamSpace.thetaTrue = duopolyThetaTrue := by rfl
@[simp] lemma duopolyParamSpace_thetaBound :
    duopolyParamSpace.thetaBound = ![3, 3] := by rfl

/-- Concrete `SmoothLink 2` witness on the exact single-index domains $\mathcal{U}_i$ of the
two-seller duopoly. -/
noncomputable def duopolySmoothLink :
    SmoothLink 2 (fun i ↦ indexInterval (duopolyParamSpace.thetaSet i)
      (jointPriceSet duopolyPMin duopolyPMax)) :=
  linearSmoothLink (fun _ ↦ (8 : ℝ)) (fun _ ↦ (8 : ℝ))
    (fun _ ↦ by norm_num)
    (fun i u hu ↦ by
      obtain ⟨hlo, hhi⟩ := mem_indexInterval_iff.mp hu
      have hne : ((fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ innerVec x.1 x.2) ''
          (duopolyParamSpace.thetaSet i ×ˢ jointPriceSet duopolyPMin duopolyPMax)).Nonempty :=
        ((duopolyParamSpace.thetaSet_nonempty i).prod
          (jointPriceSet_nonempty fun j ↦ by
            fin_cases j <;> simp)).image _
      have hmin_ge : (-23 / 4 : ℝ) ≤
          indexMin (duopolyParamSpace.thetaSet i) (jointPriceSet duopolyPMin duopolyPMax) := by
        rw [indexMin_def]; refine le_csInf hne ?_
        rintro _ ⟨⟨θ, p⟩, ⟨hθ, hp⟩, rfl⟩
        dsimp only at hθ hp ⊢
        rw [Set.mem_singleton_iff.mp hθ, innerVec_def, Fin.sum_univ_two]
        have hp0 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 0)
        have hp1 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 1)
        simp only [duopolyPMin_eq, duopolyPMax_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hp0 hp1
        fin_cases i <;> simp [duopolyThetaTrue] <;> linarith
      have hmax_le :
          indexMax (duopolyParamSpace.thetaSet i) (jointPriceSet duopolyPMin duopolyPMax) ≤
            (-5 / 4 : ℝ) := by
        rw [indexMax_def]; refine csSup_le hne ?_
        rintro _ ⟨⟨θ, p⟩, ⟨hθ, hp⟩, rfl⟩
        dsimp only at hθ hp ⊢
        rw [Set.mem_singleton_iff.mp hθ, innerVec_def, Fin.sum_univ_two]
        have hp0 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 0)
        have hp1 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 1)
        simp only [duopolyPMin_eq, duopolyPMax_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hp0 hp1
        fin_cases i <;> simp [duopolyThetaTrue] <;> linarith
      simp only [linearLink_def]; constructor <;> linarith)

@[simp] lemma duopolySmoothLink_cumulant :
    duopolySmoothLink.cumulant = fun _ ↦ linearCumulant 8 := by
  unfold duopolySmoothLink; simp
@[simp] lemma duopolySmoothLink_mu :
    duopolySmoothLink.mu = duopolyMu := by
  unfold duopolySmoothLink; simp; rfl
@[simp] lemma duopolySmoothLink_cMu :
    duopolySmoothLink.cMu = fun _ ↦ 1 := by
  unfold duopolySmoothLink; simp
@[simp] lemma duopolySmoothLink_lMu :
    duopolySmoothLink.lMu = fun _ ↦ 1 := by
  unfold duopolySmoothLink; simp

/-- Exact quadratic expansion of unilateral revenue in the two-seller duopoly witness. -/
private lemma duopoly_unilateralRevenue_eq (i : Fin 2) (p : Fin 2 → ℝ) (x : ℝ) :
    unilateralRevenue duopolyMu duopolyThetaTrue i p x =
      -2 * x ^ 2 + (8 + (1 / 4 : ℝ) * (if i = 0 then p 1 else p 0)) * x := by
  rw [unilateralRevenue_def, expectedRevenue_def, innerVec_def, Fin.sum_univ_two]
  fin_cases i <;> simp [duopolyMu, duopolyThetaTrue, linearLink_def] <;> ring

/-- Concrete `StrongConcaveContractionGame 2` witness with strong concavity modulus $\xi_i = 4$
and best-response contraction factor $L_{\boldsymbol{\Gamma}} = 1 / 16$. -/
noncomputable def duopolyGame :
    StrongConcaveContractionGame 2 duopolyPMin duopolyPMax duopolyMu duopolyThetaTrue where
  xi := ![4, 4]
  gamma := duopolyGamma
  contractionConst := 1 / 16
  xi_pos := fun i ↦ by fin_cases i <;> simp
  rev_strongConcave := fun i p _ ↦ by
    refine ⟨priceSet_convex duopolyPMin duopolyPMax i, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul, duopoly_unilateralRevenue_eq]
    have hxi : (![4, 4] : Fin 2 → ℝ) i = 4 := by fin_cases i <;> rfl
    rw [hxi, Real.norm_eq_abs, sq_abs]
    obtain rfl := eq_sub_of_add_eq hab
    apply le_of_eq; ring
  gamma_isBestResponse := isBestResponseMap_iff.mpr fun i p hp ↦ by
    rw [GameTheory.isBestResponseOn_iff]
    have hp0 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 0)
    have hp1 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 1)
    simp only [duopolyPMin_eq, duopolyPMax_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hp0 hp1
    refine ⟨?_, fun z _ ↦ ?_⟩
    · rw [mem_priceSet_iff]
      fin_cases i <;> simp [duopolyGamma] <;> constructor <;> linarith
    · rw [← unilateralRevenue_def, ← unilateralRevenue_def,
        duopoly_unilateralRevenue_eq, duopoly_unilateralRevenue_eq]
      fin_cases i <;> simp [duopolyGamma] <;>
        nlinarith [sq_nonneg (z - (2 + (1 / 16 : ℝ) * p 1)),
          sq_nonneg (z - (2 + (1 / 16 : ℝ) * p 0))]
  contractionConst_nonneg := by norm_num
  contractionConst_lt_one := by norm_num
  gamma_contraction := fun p _ p' _ ↦ by
    rw [euclNorm_eq_sqrt_sum_sq, euclNorm_eq_sqrt_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [jointBestResponse_apply, duopolyGamma, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]
    have hsq :
        ((2 + (1 / 16 : ℝ) * p 1 - (2 + (1 / 16 : ℝ) * p' 1)) ^ 2 +
          (2 + (1 / 16 : ℝ) * p 0 - (2 + (1 / 16 : ℝ) * p' 0)) ^ 2) =
        (1 / 16 : ℝ) ^ 2 * ((p 0 - p' 0) ^ 2 + (p 1 - p' 1) ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]

@[simp] lemma duopolyGame_gamma : duopolyGame.gamma = duopolyGamma := by rfl

/-- Interiority of every best response in `duopolyGame` across the joint price box. -/
lemma duopolyGame_interior :
    ∀ p ∈ jointPriceSet duopolyPMin duopolyPMax, ∀ i : Fin 2,
      duopolyGame.gamma i p ∈ Set.Ioo (duopolyPMin i) (duopolyPMax i) := by
  intro p hp i
  have hp0 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 0)
  have hp1 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 1)
  simp only [duopolyPMin_eq, duopolyPMax_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hp0 hp1
  fin_cases i <;> simp [duopolyGamma, Set.mem_Ioo] <;> constructor <;> linarith

/-- Verification that the symmetric price profile $(32 / 15, 32 / 15)$ is the unique constrained
pure Nash equilibrium of the two-seller duopoly witness. -/
theorem duopoly_isNashEquilibrium :
    GameTheory.IsNashEquilibriumOn (priceSet duopolyPMin duopolyPMax)
      (expectedRevenue duopolyMu duopolyThetaTrue) (fun _ : Fin 2 ↦ (32 / 15 : ℝ)) := by
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  intro i
  have hmem : (fun _ : Fin 2 ↦ (32 / 15 : ℝ)) ∈ jointPriceSet duopolyPMin duopolyPMax := by
    rw [mem_jointPriceSet_iff]
    intro j; rw [mem_priceSet_iff]
    fin_cases j <;> simp <;> constructor <;> norm_num
  have hbr := isBestResponseMap_iff.mp duopolyGame.gamma_isBestResponse i (fun _ ↦ 32 / 15) hmem
  have hfix : duopolyGame.gamma i (fun _ ↦ 32 / 15) = 32 / 15 := by
    fin_cases i <;> simp [duopolyGamma] <;> norm_num
  rwa [hfix] at hbr

end DuopolyGameSetup

/-! ### 2. Example 2.2 Gaussian Exponential-Family Model and Theorem 4.1 Witness -/

section GaussianModelWitness

/-- Infinite product unit-variance Gaussian demand measure on `(ℕ → Fin 2 → ℝ)` with mean
$8 + \langle \boldsymbol{\theta}_{i,0}, (3, 3) \rangle = 11 / 4$. -/
noncomputable def gaussianOmegaMeasure : Measure (ℕ → Fin 2 → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal (11 / 4 : ℝ) 1

private lemma isProbabilityMeasure_gaussianOmega :
    IsProbabilityMeasure gaussianOmegaMeasure :=
  Measure.instIsProbabilityMeasureForallInfinitePi _

private lemma gaussian_demand_stronglyMeasurable (i : Fin 2) (s : ℕ) :
    StronglyMeasurable (fun ω : ℕ → Fin 2 → ℝ ↦ ω s i) :=
  ((continuous_apply i).comp (continuous_apply s)).stronglyMeasurable

/-- Natural filtration generated by seller $i$'s realized continuous Gaussian demands. -/
noncomputable def gaussianHistFilt (i : Fin 2) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 → ℝ)) :=
  Filtration.natural (fun s ω ↦ ω s i) (gaussian_demand_stronglyMeasurable i)

private lemma gaussian_carrier_integrand_eq (w y : ℝ) :
    Real.exp (y * w - linearCumulant 8 w +
        (-(y - 8) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi)))) =
      ProbabilityTheory.gaussianPDFReal (8 + w) 1 y := by
  rw [linearCumulant_def, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp :
      y * w - (8 * w + w ^ 2 / 2) + (-(y - 8) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi))) =
        (-Real.log (Real.sqrt (2 * Real.pi))) + (-(y - (8 + w)) ^ 2 / 2) := by ring
  rw [hexp, Real.exp_add, Real.exp_neg, Real.exp_log hsqrt]

private lemma gaussian_expFamilyMeasure_eq (w : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ProbabilityTheory.expFamilyMeasure volume
        (fun y ↦ Real.exp (-(y - 8) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi))))
        (fun y (_ : Fin 1) ↦ y) (fun _ ↦ w) S =
      ProbabilityTheory.gaussianReal (8 + w) 1 S := by
  let a : ℝ → ℝ := fun y ↦ Real.exp (-(y - 8) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi)))
  let T : ℝ → Fin 1 → ℝ := fun y _ ↦ y
  have hfun : ProbabilityTheory.expFamilyIntegrand a T (fun _ ↦ w) =
      fun y ↦ Real.exp (linearCumulant 8 w) * ProbabilityTheory.gaussianPDFReal (8 + w) 1 y :=
    funext fun y ↦ by
      rw [ProbabilityTheory.expFamilyIntegrand_apply, Fin.sum_univ_one]
      dsimp only [a, T]
      rw [← gaussian_carrier_integrand_eq w y, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
  have hZ : ProbabilityTheory.partitionFn volume a T (fun _ ↦ w) =
      Real.exp (linearCumulant 8 w) := by
    rw [ProbabilityTheory.partitionFn_apply, hfun, integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one (8 + w) one_ne_zero, mul_one]
  have hpdf : ∀ y : ℝ, ProbabilityTheory.expFamilyPDFReal volume a T (fun _ ↦ w) y =
      ProbabilityTheory.gaussianPDFReal (8 + w) 1 y := fun y ↦ by
    rw [ProbabilityTheory.expFamilyPDFReal_apply, ProbabilityTheory.logPartition_apply, hZ,
      Real.log_exp, ← gaussian_carrier_integrand_eq w y]
    dsimp only [a, T]
    rw [Fin.sum_univ_one, ← Real.exp_add]
    congr 1; ring
  rw [ProbabilityTheory.expFamilyMeasure_def, withDensity_apply _ hS,
    ProbabilityTheory.gaussianReal_apply (8 + w) one_ne_zero S,
    ProbabilityTheory.gaussianPDF_def]
  exact setLIntegral_congr_fun hS fun y _ ↦ congrArg ENNReal.ofReal (hpdf y)

/-- Concrete Example 2.2 Gaussian `CanonicalExpFamilyModel` on `(ℕ → Fin 2 → ℝ)` with reference
Lebesgue measure, Gaussian carrier log-density, and constant posted price profile
$\mathbf{p}^{(t)} = (3, 3)$. -/
noncomputable def gaussianExpFamilyModel :
    CanonicalExpFamilyModel 2
      (inferInstance : MeasurableSpace (ℕ → Fin 2 → ℝ))
      gaussianOmegaMeasure duopolySmoothLink.cumulant duopolyThetaTrue where
  histFilt := gaussianHistFilt
  augFilt := gaussianHistFilt
  price := fun _ _ ↦ ![3, 3]
  demand := fun s i ω ↦ ω s i
  refMeas := fun _ ↦ volume
  carrierLogDensity := fun _ y ↦ -(y - 8) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi))
  hist_le_aug := fun _ _ ↦ le_rfl
  aug_le_hist_succ := fun i t ↦ (gaussianHistFilt i).mono (Nat.le_succ t)
  price_zero_measurable := stronglyMeasurable_const
  price_succ_measurable := fun _ _ ↦ stronglyMeasurable_const
  demand_succ_measurable := fun i t ↦
    MeasureTheory.Filtration.stronglyAdapted_natural
      (gaussian_demand_stronglyMeasurable i) (t + 1)
  refMeas_sigmaFinite := fun _ ↦ inferInstance
  carrierLogDensity_measurable := fun _ ↦ by fun_prop
  expFamily_integrable := fun _ w ↦ by
    simpa only [duopolySmoothLink_cumulant, gaussian_carrier_integrand_eq] using
      ProbabilityTheory.integrable_gaussianPDFReal (8 + w) 1
  expFamily_normalizing := fun _ w ↦ by
    simpa only [duopolySmoothLink_cumulant, gaussian_carrier_integrand_eq] using
      ProbabilityTheory.integral_gaussianPDFReal_eq_one (8 + w) one_ne_zero
  condLaw_eq_expFamilyMeasure := fun i t A hA S hS ↦ by
    have : IsProbabilityMeasure gaussianOmegaMeasure := isProbabilityMeasure_gaussianOmega
    let u : ℕ → (ℕ → Fin 2 → ℝ) → ℝ := fun s ω ↦ ω s i
    have hind_inf : iIndepFun u gaussianOmegaMeasure :=
      iIndepFun_infinitePi fun _ ↦ measurable_pi_apply i
    have hind : Indep (MeasurableSpace.comap (u (t + 1)) inferInstance)
        (gaussianHistFilt i t) gaussianOmegaMeasure :=
      hind_inf.indep_comap_natural_of_lt (gaussian_demand_stronglyMeasurable i)
        (Nat.lt_succ_self t)
    have hpre_meas : MeasurableSet[MeasurableSpace.comap (u (t + 1)) inferInstance]
        (u (t + 1) ⁻¹' S) := ⟨S, hS, rfl⟩
    have hind_eq := (ProbabilityTheory.Indep_iff _ _ _).mp hind (u (t + 1) ⁻¹' S) A hpre_meas hA
    have hmp : MeasurePreserving (fun ω : ℕ → Fin 2 → ℝ ↦ ω (t + 1) i)
        gaussianOmegaMeasure (gaussianReal (11 / 4 : ℝ) 1) :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal (11 / 4 : ℝ) 1) i).comp
        (measurePreserving_eval_infinitePi
          (fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal (11 / 4 : ℝ) 1) (t + 1))
    have hq_meas : gaussianOmegaMeasure (u (t + 1) ⁻¹' S) = gaussianReal (11 / 4 : ℝ) 1 S :=
      hmp.measure_preimage hS.nullMeasurableSet
    have hw : innerVec (duopolyThetaTrue i) (![3, 3] : Fin 2 → ℝ) = -21 / 4 := by
      rw [innerVec_def, Fin.sum_univ_two]; fin_cases i <;> simp <;> norm_num
    have h8w : (8 : ℝ) + (-21 / 4) = 11 / 4 := by norm_num
    change gaussianOmegaMeasure (A ∩ u (t + 1) ⁻¹' S) = _
    rw [Set.inter_comm] at hind_eq
    rw [hind_eq, hq_meas]
    simp only [hw, gaussian_expFamilyMeasure_eq (-21 / 4) hS, h8w, setLIntegral_const]

private lemma gaussianExpFamilyModel_price (t : ℕ) (ω : ℕ → Fin 2 → ℝ) :
    gaussianExpFamilyModel.price t ω = ![3, 3] := rfl

/-- Closed-form penalized MLE $\widehat{\boldsymbol{\theta}}_i^{(t)}$ for the two-seller
Gaussian duopoly witness at $(T = 2, \lambda = 18)$. -/
noncomputable def gaussianThetaHat :
    ℕ → (ℕ → Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ)
  | 2, ω, i => fun _ ↦ (ω 1 i - 8) / 12
  | _, _, _ => 0

/-- Euclidean-ball projection $\widetilde{\boldsymbol{\theta}}_i^{(t)}$ of `gaussianThetaHat`
onto $\{\boldsymbol{\theta} : \lVert \boldsymbol{\theta} \rVert_2 \le 3\}$. -/
noncomputable def gaussianThetaTilde :
    ℕ → (ℕ → Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ)
  | 2, ω, i => fun _ ↦ max (-(3 / Real.sqrt 2)) (min (3 / Real.sqrt 2) ((ω 1 i - 8) / 12))
  | _, _, _ => 0

private lemma gaussian_design1_inv :
    (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1)⁻¹ =
      (1 / 72 : ℝ) • Matrix.of ![![3, -1], ![-1, 3]] := by
  have hV : designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1 =
      Matrix.of ![![27, 9], ![9, 27]] := by
    rw [designMatrix_def]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
  rw [hV]; refine Matrix.inv_eq_right_inv ?_
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply] <;> norm_num

private lemma gaussian_invMatNorm_design1_sq (x y : ℝ) :
    invMatNorm (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1) ![x, y] ^ 2 =
      ((x + y) ^ 2 + 2 * (x - y) ^ 2) / 72 := by
  have hV := designMatrix_posDef (fun _ ↦ (![3, 3] : Fin 2 → ℝ))
    (by norm_num : (0 : ℝ) < 18) zero_lt_one 1
  rw [invMatNorm_sq hV, gaussian_design1_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Verification that the constant posted price trajectory $\mathbf{p}^{(t)} = (3, 3)$ together
with `gaussianThetaHat` and `gaussianThetaTilde` forms a valid `PML-GLUCB` trajectory at
$(T = 2, \lambda = 18, \delta = 2^{-200})$. -/
theorem gaussian_isPMLGLUCBTrajectory (ω : ℕ → Fin 2 → ℝ) :
    IsPMLGLUCBTrajectory duopolyPMin duopolyPMax duopolySmoothLink.mu
      duopolyParamSpace.thetaBound duopolySmoothLink.cMu duopolySmoothLink.lMu
      18 ((2 : ℝ) ^ (-200 : ℝ)) 2
      (fun t ↦ gaussianExpFamilyModel.price t ω)
      (fun t i ↦ gaussianExpFamilyModel.demand t i ω)
      (gaussianThetaHat · ω) (gaussianThetaTilde · ω) := by
  refine (isPMLGLUCBTrajectory_iff).mpr ⟨fun t ↦ mem_jointPriceSet_iff.mpr fun j ↦ by
    rw [gaussianExpFamilyModel_price t ω]
    fin_cases j <;> simp,
    fun t ht i ↦ ?_⟩
  have ht_cases : t = 1 ∨ t = 2 := by
    have ht' := Finset.mem_Icc.mp ht
    omega
  have hrho_ge : (28 : ℝ) ≤ rhoScaled 2 2 1 1 1 3 (priceNormBound duopolyPMax) 18
      ((2 : ℝ) ^ (-200 : ℝ)) := by
    rw [rhoScaled_def, confRadiusScaled_def]
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, one_mul, Real.sqrt_one]
    have hlog1 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ (-200 : ℝ) = (2 : ℝ) ^ (201 : ℕ) := by
      rw [Real.rpow_neg (by norm_num), div_inv_eq_mul]
      norm_num
    have hlog_pos : 0 ≤ (2 : ℝ) * Real.log (1 + priceNormBound duopolyPMax ^ 2 / (2 * 18)) :=
      mul_nonneg zero_le_two (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    have hconf_ge : (14 : ℝ) ≤ Real.sqrt (2 * Real.log ((2 : ℝ) / (2 : ℝ) ^ (-200 : ℝ)) +
        2 * Real.log (1 + priceNormBound duopolyPMax ^ 2 / (2 * 18))) := by
      rw [hdiv, Real.log_pow]
      have hsq : (14 : ℝ) ^ 2 ≤ 2 * (↑(201 : ℕ) * Real.log 2) +
          2 * Real.log (1 + priceNormBound duopolyPMax ^ 2 / (2 * 18)) := by
        nlinarith [hlog1, hlog_pos]
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    nlinarith [Real.sqrt_nonneg (18 : ℝ)]
  rcases ht_cases with rfl | rfl
  · refine ⟨?_, ?_, fun x hx ↦ ?_⟩
    · rw [isPenalizedMLE_iff]; ext k
      simp [gaussianThetaHat, surrogateMap_apply]
    · rw [isProjectedEstimator_iff]; refine ⟨?_, fun _ _ ↦ ?_⟩
      · have htb : duopolyParamSpace.thetaBound i = 3 := by fin_cases i <;> simp
        rw [htb, euclNorm_eq_sqrt_sum_sq]; simp [gaussianThetaTilde]
      · simp only [gaussianThetaHat, gaussianThetaTilde, Nat.sub_self, surrogateMap_apply,
          Finset.Icc_eq_empty_of_lt (by norm_num : 1 > 0), Finset.sum_empty, mul_zero,
          Pi.zero_apply, zero_add, sub_zero]
        rw [show (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 from rfl, invMatNorm_zero]
        exact invMatNorm_nonneg _ _
    · rw [ucbIndexScaled_def, ucbIndexScaled_def, ucbBonusScaled_def, ucbBonusScaled_def]
      have hx' : x ∈ Set.Icc (1 : ℝ) 3 := by fin_cases i <;> simpa [priceSet_def] using hx
      have hplug : pluginRevenue (duopolySmoothLink.mu i) (gaussianThetaTilde 1 ω i) i
            (gaussianExpFamilyModel.price 0 ω) x ≤
          pluginRevenue (duopolySmoothLink.mu i) (gaussianThetaTilde 1 ω i) i
            (gaussianExpFamilyModel.price 0 ω) 3 := by
        simp only [pluginRevenue_def, gaussianThetaTilde, duopolySmoothLink_mu, duopolyMu,
          linearLink_def, innerVec_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        linarith [hx'.2]
      have hupd_norm :
          invMatNorm (designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
              (duopolySmoothLink.cMu i) 0)
            (Function.update (gaussianExpFamilyModel.price 0 ω) i x) ≤
          invMatNorm (designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
              (duopolySmoothLink.cMu i) 0)
            (Function.update (gaussianExpFamilyModel.price 0 ω) i 3) := by
        have hV0_inv : (designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
            (duopolySmoothLink.cMu i) 0)⁻¹ =
            (1 / 18 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          have hV0 : designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
              (duopolySmoothLink.cMu i) 0 = (18 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            simp [designMatrix_def]
          rw [hV0]; refine Matrix.inv_eq_right_inv ?_
          ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
        rw [invMatNorm_def, invMatNorm_def, hV0_inv]
        apply Real.sqrt_le_sqrt
        simp only [gaussianExpFamilyModel_price, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Matrix.one_mulVec]
        fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> nlinarith [hx'.1, hx'.2]
      have hrho_nn : 0 ≤ rhoScaled 2 2 0 (duopolySmoothLink.lMu i) (duopolySmoothLink.cMu i)
          (duopolyParamSpace.thetaBound i) (priceNormBound duopolyPMax) 18
          ((2 : ℝ) ^ (-200 : ℝ)) :=
        rhoScaled_nonneg (duopolySmoothLink.lMu_pos i).le (duopolySmoothLink.cMu_pos i)
          (duopolyParamSpace.thetaBound_pos i).le 2 0
      have hbon_le :
          rhoScaled 2 2 0 (duopolySmoothLink.lMu i) (duopolySmoothLink.cMu i)
              (duopolyParamSpace.thetaBound i) (priceNormBound duopolyPMax) 18
              ((2 : ℝ) ^ (-200 : ℝ)) * x *
            invMatNorm (designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
              (duopolySmoothLink.cMu i) 0)
              (Function.update (gaussianExpFamilyModel.price 0 ω) i x) ≤
          rhoScaled 2 2 0 (duopolySmoothLink.lMu i) (duopolySmoothLink.cMu i)
              (duopolyParamSpace.thetaBound i) (priceNormBound duopolyPMax) 18
              ((2 : ℝ) ^ (-200 : ℝ)) * 3 *
            invMatNorm (designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
              (duopolySmoothLink.cMu i) 0)
              (Function.update (gaussianExpFamilyModel.price 0 ω) i 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx'.2 hrho_nn) hupd_norm
          (invMatNorm_nonneg _ _) (mul_nonneg hrho_nn (by norm_num))
      have hp1 : gaussianExpFamilyModel.price 1 ω i = 3 := by
        rw [gaussianExpFamilyModel_price]; fin_cases i <;> rfl
      rw [hp1]
      exact add_le_add hplug hbon_le
  · set a : ℝ := (ω 1 i - 8) / 12
    set cap : ℝ := 3 / Real.sqrt 2
    set b : ℝ := max (-cap) (min cap a)
    have hcap_pos : 0 < cap := by positivity
    have hb_abs : |b| ≤ cap := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hb_sq : b ^ 2 ≤ 9 / 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg b) hb_abs 2
      rw [sq_abs] at h2
      refine h2.trans_eq ?_
      dsimp only [cap]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hb_eq : gaussianThetaTilde 2 ω i = fun _ ↦ b := rfl
    refine ⟨?_, ?_, fun x hx ↦ ?_⟩
    · rw [isPenalizedMLE_iff]; ext k
      simp only [Finset.Icc_self, Finset.sum_singleton, surrogateMap_apply,
        gaussianThetaHat, duopolySmoothLink_mu, duopolyMu, linearLink_def,
        gaussianExpFamilyModel]
      have hinner : innerVec (![3, 3] : Fin 2 → ℝ) (fun _ ↦ a) = 6 * a := by
        rw [innerVec_def, Fin.sum_univ_two]; simp; ring
      have hpk : (![3, 3] : Fin 2 → ℝ) k = 3 := by fin_cases k <;> rfl
      rw [hinner, hpk]
      dsimp only [a]; ring
    · rw [isProjectedEstimator_iff]; refine ⟨?_, fun θ hθ ↦ ?_⟩
      · have htb : duopolyParamSpace.thetaBound i = 3 := by fin_cases i <;> simp
        rw [htb, euclNorm_eq_sqrt_sum_sq, Fin.sum_univ_two, hb_eq]
        exact (Real.sqrt_le_sqrt (by linarith [hb_sq] : b ^ 2 + b ^ 2 ≤ 3 ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num))
      · have hV1 : designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
            (duopolySmoothLink.cMu i) (2 - 1) =
            designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1 := by
          simp [gaussianExpFamilyModel_price]
        rw [hV1]
        have hdiff_form : ∀ v : Fin 2 → ℝ,
            (fun k ↦ surrogateMap (duopolySmoothLink.mu i)
                (fun s ↦ gaussianExpFamilyModel.price s ω) 18 (2 - 1) (gaussianThetaHat 2 ω i) k -
              surrogateMap (duopolySmoothLink.mu i)
                (fun s ↦ gaussianExpFamilyModel.price s ω) 18 (2 - 1) v k) =
            ![18 * (2 * a - (v 0 + v 1)) - 9 * (v 0 - v 1),
              18 * (2 * a - (v 0 + v 1)) + 9 * (v 0 - v 1)] := fun v ↦ by
          ext k
          simp only [Finset.Icc_self, Finset.sum_singleton, surrogateMap_apply,
            duopolySmoothLink_mu, duopolyMu, linearLink_def, gaussianExpFamilyModel_price,
            gaussianThetaHat, innerVec_def, Fin.sum_univ_two]
          fin_cases k <;> simp <;> dsimp only [a] <;> ring
        have hnorm_formula : ∀ v : Fin 2 → ℝ,
            invMatNorm (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1)
                (fun k ↦ surrogateMap (duopolySmoothLink.mu i)
                    (fun s ↦ gaussianExpFamilyModel.price s ω) 18 (2 - 1)
                    (gaussianThetaHat 2 ω i) k -
                  surrogateMap (duopolySmoothLink.mu i)
                    (fun s ↦ gaussianExpFamilyModel.price s ω) 18 (2 - 1) v k) ^ 2 =
              18 * (2 * a - (v 0 + v 1)) ^ 2 + 9 * (v 0 - v 1) ^ 2 := fun v ↦ by
          rw [hdiff_form v, gaussian_invMatNorm_design1_sq]; ring
        have htb : duopolyParamSpace.thetaBound i = 3 := by fin_cases i <;> simp
        have hθ_sum_sq : θ 0 ^ 2 + θ 1 ^ 2 ≤ 9 := by
          rw [htb, euclNorm_eq_sqrt_sum_sq, Fin.sum_univ_two] at hθ
          have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hθ 2
          rw [Real.sq_sqrt (by positivity)] at h2
          linarith
        have havg_abs : |(θ 0 + θ 1) / 2| ≤ cap := by
          have hsq1 : (θ 0 + θ 1) ^ 2 ≤ 18 := by nlinarith [sq_nonneg (θ 0 - θ 1)]
          have hdiv_sq : ((θ 0 + θ 1) / 2) ^ 2 ≤ cap ^ 2 := by
            dsimp only [cap]; rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; linarith
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hcap_pos.le]
          exact Real.sqrt_le_sqrt hdiv_sq
        have hclosest : (a - b) ^ 2 ≤ (a - (θ 0 + θ 1) / 2) ^ 2 := by
          obtain ⟨hm_lo, hm_hi⟩ := abs_le.mp havg_abs
          rw [← sq_abs (a - b), ← sq_abs (a - (θ 0 + θ 1) / 2)]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          dsimp only [b]
          rcases le_total a (-cap) with ha1 | ha1
          · rw [min_eq_right (by linarith), max_eq_left ha1, abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith)]
            linarith
          · rcases le_total a cap with ha2 | ha2
            · rw [min_eq_right ha2, max_eq_right ha1, sub_self, abs_zero]
              exact abs_nonneg _
            · rw [min_eq_left ha2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
                abs_of_nonneg (by linarith)]
              linarith
        have hcmp :
            invMatNorm (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1)
                (fun k ↦ surrogateMap (duopolySmoothLink.mu i)
                    (fun s ↦ gaussianExpFamilyModel.price s ω) 18 (2 - 1)
                    (gaussianThetaHat 2 ω i) k -
                  surrogateMap (duopolySmoothLink.mu i)
                    (fun s ↦ gaussianExpFamilyModel.price s ω) 18 (2 - 1)
                    (gaussianThetaTilde 2 ω i) k) ^ 2 ≤
            invMatNorm (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1)
                (fun k ↦ surrogateMap (duopolySmoothLink.mu i)
                    (fun s ↦ gaussianExpFamilyModel.price s ω) 18 (2 - 1)
                    (gaussianThetaHat 2 ω i) k -
                  surrogateMap (duopolySmoothLink.mu i)
                    (fun s ↦ gaussianExpFamilyModel.price s ω) 18 (2 - 1) θ k) ^ 2 := by
          rw [hnorm_formula (gaussianThetaTilde 2 ω i), hnorm_formula θ, hb_eq]
          have h1 : (2 * a - (b + b)) ^ 2 = 4 * (a - b) ^ 2 := by ring
          have h2 : (2 * a - (θ 0 + θ 1)) ^ 2 = 4 * (a - (θ 0 + θ 1) / 2) ^ 2 := by ring
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero]
          rw [h1, h2]
          nlinarith [sq_nonneg (θ 0 - θ 1)]
        exact (pow_le_pow_iff_left₀ (invMatNorm_nonneg _ _) (invMatNorm_nonneg _ _)
          two_ne_zero).mp hcmp
    · rw [ucbIndexScaled_def, ucbIndexScaled_def, ucbBonusScaled_def, ucbBonusScaled_def]
      have hx' : x ∈ Set.Icc (1 : ℝ) 3 := by fin_cases i <;> simpa [priceSet_def] using hx
      have hplug_diff :
          pluginRevenue (duopolySmoothLink.mu i) (gaussianThetaTilde 2 ω i) i
              (gaussianExpFamilyModel.price 1 ω) x -
            pluginRevenue (duopolySmoothLink.mu i) (gaussianThetaTilde 2 ω i) i
              (gaussianExpFamilyModel.price 1 ω) 3 ≤ 12 * (3 - x) := by
        simp only [pluginRevenue_def, hb_eq, duopolySmoothLink_mu, duopolyMu,
          linearLink_def, gaussianExpFamilyModel_price]
        have hu_x : innerVec (Function.update (![3, 3] : Fin 2 → ℝ) i x) (fun _ ↦ b) =
            (x + 3) * b := by
          rw [innerVec_def, Fin.sum_univ_two]; fin_cases i <;> simp <;> ring
        have hu_3 : innerVec (Function.update (![3, 3] : Fin 2 → ℝ) i 3) (fun _ ↦ b) =
            6 * b := by
          rw [innerVec_def, Fin.sum_univ_two]; fin_cases i <;> simp <;> ring
        rw [hu_x, hu_3]
        have hfac : x * (8 + (x + 3) * b) - 3 * (8 + 6 * b) = -(3 - x) * (8 + (x + 6) * b) := by
          ring
        have hxb_sq : ((x + 6) * b) ^ 2 ≤ 20 ^ 2 := by
          have hx9 : (x + 6) ^ 2 ≤ 81 := by nlinarith [hx'.1, hx'.2]
          nlinarith [hb_sq, sq_nonneg (x + 6)]
        have hxb_ge : -20 ≤ (x + 6) * b := by nlinarith [hxb_sq]
        have hcoef : -(8 + (x + 6) * b) ≤ 12 := by linarith
        rw [hfac]
        nlinarith [hx'.2]
      have hV1 : designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
          (duopolySmoothLink.cMu i) 1 =
          designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1 := by
        simp [gaussianExpFamilyModel_price]
      have hnorm_val : ∀ z : ℝ,
          invMatNorm (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1)
              (Function.update (![3, 3] : Fin 2 → ℝ) i z) =
            Real.sqrt (((z - 1) ^ 2 + 8) / 24) := fun z ↦ by
        rw [← Real.sqrt_sq (invMatNorm_nonneg _ _)]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · have hvec0 : Function.update (![3, 3] : Fin 2 → ℝ) 0 z = ![z, 3] := by
            ext k; fin_cases k <;> simp
          rw [hvec0, gaussian_invMatNorm_design1_sq z 3]
          congr 1; ring
        · have hvec1 : Function.update (![3, 3] : Fin 2 → ℝ) 1 z = ![3, z] := by
            ext k; fin_cases k <;> simp
          rw [hvec1, gaussian_invMatNorm_design1_sq 3 z]
          congr 1; ring
      have hstep_diff :
          1 / 2 * (3 - x) ≤
            3 * invMatNorm (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1)
                (Function.update (![3, 3] : Fin 2 → ℝ) i 3) -
              x * invMatNorm (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1)
                (Function.update (![3, 3] : Fin 2 → ℝ) i x) := by
        rw [hnorm_val 3, hnorm_val x]
        have h3_ge : (1 / 2 : ℝ) ≤ Real.sqrt (((3 - 1 : ℝ) ^ 2 + 8) / 24) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have h_le : Real.sqrt (((x - 1) ^ 2 + 8) / 24) ≤
            Real.sqrt (((3 - 1 : ℝ) ^ 2 + 8) / 24) := by
          refine Real.sqrt_le_sqrt ?_
          nlinarith [hx'.1, hx'.2]
        have hx_nn : 0 ≤ x := by linarith [hx'.1]
        have h3x : 0 ≤ 3 - x := by linarith [hx'.2]
        nlinarith
      have hrho_eq :
          rhoScaled 2 2 1 (duopolySmoothLink.lMu i) (duopolySmoothLink.cMu i)
              (duopolyParamSpace.thetaBound i) (priceNormBound duopolyPMax) 18
              ((2 : ℝ) ^ (-200 : ℝ)) =
            rhoScaled 2 2 1 1 1 3 (priceNormBound duopolyPMax) 18 ((2 : ℝ) ^ (-200 : ℝ)) := by
        fin_cases i <;> simp
      have hbon_diff :
          14 * (3 - x) ≤
            rhoScaled 2 2 1 (duopolySmoothLink.lMu i) (duopolySmoothLink.cMu i)
                (duopolyParamSpace.thetaBound i) (priceNormBound duopolyPMax) 18
                ((2 : ℝ) ^ (-200 : ℝ)) * 3 *
              invMatNorm (designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
                (duopolySmoothLink.cMu i) 1)
                (Function.update (gaussianExpFamilyModel.price 1 ω) i 3) -
            rhoScaled 2 2 1 (duopolySmoothLink.lMu i) (duopolySmoothLink.cMu i)
                (duopolyParamSpace.thetaBound i) (priceNormBound duopolyPMax) 18
                ((2 : ℝ) ^ (-200 : ℝ)) * x *
              invMatNorm (designMatrix (fun s ↦ gaussianExpFamilyModel.price s ω) 18
                (duopolySmoothLink.cMu i) 1)
                (Function.update (gaussianExpFamilyModel.price 1 ω) i x) := by
        rw [hV1, gaussianExpFamilyModel_price, hrho_eq]
        set ρ := rhoScaled 2 2 1 1 1 3 (priceNormBound duopolyPMax) 18 ((2 : ℝ) ^ (-200 : ℝ))
        have h1 : 14 * (3 - x) ≤ ρ * (1 / 2 * (3 - x)) := by nlinarith [hx'.2, hrho_ge]
        have h2 : ρ * (1 / 2 * (3 - x)) ≤ ρ * (3 * invMatNorm (designMatrix (fun _ ↦
            (![3, 3] : Fin 2 → ℝ)) 18 1 1) (Function.update (![3, 3] : Fin 2 → ℝ) i 3) -
            x * invMatNorm (designMatrix (fun _ ↦ (![3, 3] : Fin 2 → ℝ)) 18 1 1)
              (Function.update (![3, 3] : Fin 2 → ℝ) i x)) :=
          mul_le_mul_of_nonneg_left hstep_diff (by linarith [hrho_ge])
        linarith
      have hp2 : gaussianExpFamilyModel.price 2 ω i = 3 := by
        rw [gaussianExpFamilyModel_price]; fin_cases i <;> rfl
      rw [hp2]
      linarith [hx'.2]

private lemma duopolyGame_eqRec_gamma {μ₁ μ₂ : Fin 2 → ℝ → ℝ} (h : μ₁ = μ₂)
    (g : StrongConcaveContractionGame 2 duopolyPMin duopolyPMax μ₁ duopolyThetaTrue) :
    (h ▸ g).gamma = g.gamma := by
  subst h; rfl

/-- **Joint non-vacuity witness applying Theorem 4.1 (`theorem_regret_pml_glucb` and
`theorem_regret_pml_glucb_unconditional`) to Example 2.2 (Gaussian linear-demand duopoly)**:
on `duopolyGame` ($\mathcal{P} = [1, 3]^2$, $\mu_i(u) = 8 + u$), both the variation-controlled and
variation-explicit unconditional regret and cumulative squared Nash-equilibrium distance
guarantees hold simultaneously at $(T = 2, \lambda = 18, \gamma = 200)$ on
`gaussianExpFamilyModel`, with explicit interior best responses and `PML-GLUCB` trajectory
estimators. -/
theorem gaussian_duopoly_regret_and_nash_witness :
    ∃ (pStar : Fin 2 → ℝ)
      (thetaHat thetaTilde : ℕ → (ℕ → Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ))
      (C₀ C₁ C₀' C₁' : ℝ),
      GameTheory.IsNashEquilibriumOn (priceSet duopolyPMin duopolyPMax)
        (expectedRevenue duopolySmoothLink.mu duopolyThetaTrue) pStar ∧
      (∀ p ∈ jointPriceSet duopolyPMin duopolyPMax, ∀ i : Fin 2,
        duopolyGame.gamma i p ∈ Set.Ioo (duopolyPMin i) (duopolyPMax i)) ∧
      (∀ ω, IsPMLGLUCBTrajectory duopolyPMin duopolyPMax duopolySmoothLink.mu
        duopolyParamSpace.thetaBound duopolySmoothLink.cMu duopolySmoothLink.lMu
        18 (((2 : ℕ) : ℝ) ^ (-(200 : ℝ))) 2
        (fun t ↦ gaussianExpFamilyModel.price t ω)
        (fun t i ↦ gaussianExpFamilyModel.demand t i ω)
        (thetaHat · ω) (thetaTilde · ω)) ∧
      0 < C₀ ∧ 0 < C₁ ∧ 0 < C₀' ∧ 0 < C₁' ∧
      (∀ i : Fin 2,
        cumulativeRegret gaussianOmegaMeasure duopolySmoothLink.mu duopolyThetaTrue
            duopolyGame.gamma gaussianExpFamilyModel.price i 2 ≤
          C₀ + C₁ * (2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ)) ∧
      (∑ t ∈ Finset.Icc 1 2, ∫ ω, euclNorm (fun j ↦
          gaussianExpFamilyModel.price t ω j - pStar j) ^ 2 ∂gaussianOmegaMeasure ≤
        C₀ + C₁ * (2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ)) ∧
      (∀ i : Fin 2,
        cumulativeRegret gaussianOmegaMeasure duopolySmoothLink.mu duopolyThetaTrue
            duopolyGame.gamma gaussianExpFamilyModel.price i 2 ≤
          C₀' + C₁' * ((2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) +
            Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ) / 18) *
              ∫ ω, ∑ t ∈ Finset.range 2, ∑ j : Fin 2,
                |gaussianExpFamilyModel.price (t + 1) ω j -
                  gaussianExpFamilyModel.price t ω j| ∂gaussianOmegaMeasure)) ∧
      (∑ t ∈ Finset.Icc 1 2, ∫ ω, euclNorm (fun j ↦
          gaussianExpFamilyModel.price t ω j - pStar j) ^ 2 ∂gaussianOmegaMeasure ≤
        C₀' + C₁' * ((2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) +
          Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ) / 18) *
            ∫ ω, ∑ t ∈ Finset.range 2, ∑ j : Fin 2,
              |gaussianExpFamilyModel.price (t + 1) ω j -
                gaussianExpFamilyModel.price t ω j| ∂gaussianOmegaMeasure)) := by
  have : IsProbabilityMeasure gaussianOmegaMeasure := isProbabilityMeasure_gaussianOmega
  have hpMin : ∀ i : Fin 2, 0 ≤ duopolyPMin i := by
    intro i; fin_cases i <;> simp
  have hp : ∀ i : Fin 2, duopolyPMin i ≤ duopolyPMax i := by
    intro i; fin_cases i <;> simp
  have hbP : priceNormBound duopolyPMax = Real.sqrt 18 := by
    rw [priceNormBound_def, Fin.sum_univ_two]; norm_num
  have hpMax_pos : 0 < priceNormBound duopolyPMax := by
    rw [hbP]; exact Real.sqrt_pos.mpr (by norm_num)
  have hreg : ∀ j : Fin 2, duopolySmoothLink.cMu j * priceNormBound duopolyPMax ^ 2 ≤ 18 := by
    intro j
    rw [hbP, Real.sq_sqrt (by norm_num)]
    simp
  have hlam_hi : (18 : ℝ) ≤ 18 * (2 : ℝ) * Real.log (2 : ℝ) := by
    linarith [half_le_log_two]
  have hdelta_eq : ((2 : ℕ) : ℝ) ^ (-(200 : ℝ)) = (2 : ℝ) ^ (-200 : ℝ) := by norm_num
  have htraj : ∀ ω, IsPMLGLUCBTrajectory duopolyPMin duopolyPMax duopolySmoothLink.mu
      duopolyParamSpace.thetaBound duopolySmoothLink.cMu duopolySmoothLink.lMu
      18 (((2 : ℕ) : ℝ) ^ (-(200 : ℝ))) 2 (fun t ↦ gaussianExpFamilyModel.price t ω)
      (fun t i ↦ gaussianExpFamilyModel.demand t i ω)
      (gaussianThetaHat · ω) (gaussianThetaTilde · ω) := fun ω ↦ by
    rw [hdelta_eq]
    exact gaussian_isPMLGLUCBTrajectory ω
  have hgen : ∀ (θ : Fin 2 → Fin 2 → ℝ) (hθ : duopolyParamSpace.thetaTrue = θ)
      (game' : StrongConcaveContractionGame 2 duopolyPMin duopolyPMax
        duopolySmoothLink.mu θ)
      (hNE' : GameTheory.IsNashEquilibriumOn (priceSet duopolyPMin duopolyPMax)
        (expectedRevenue duopolySmoothLink.mu θ) (fun _ : Fin 2 ↦ (32 / 15 : ℝ)))
      (hint' : ∀ p ∈ jointPriceSet duopolyPMin duopolyPMax, ∀ i : Fin 2,
        game'.gamma i p ∈ Set.Ioo (duopolyPMin i) (duopolyPMax i))
      (M' : CanonicalExpFamilyModel 2
        (inferInstance : MeasurableSpace (ℕ → Fin 2 → ℝ))
        gaussianOmegaMeasure duopolySmoothLink.cumulant θ)
      (hp_eq' : ∀ t ω, M'.price t ω = ![3, 3])
      (htraj' : ∀ ω, IsPMLGLUCBTrajectory duopolyPMin duopolyPMax duopolySmoothLink.mu
        duopolyParamSpace.thetaBound duopolySmoothLink.cMu duopolySmoothLink.lMu
        18 (((2 : ℕ) : ℝ) ^ (-(200 : ℝ))) 2 (fun t ↦ M'.price t ω)
        (fun t i ↦ M'.demand t i ω) (gaussianThetaHat · ω) (gaussianThetaTilde · ω)),
      ∃ C₀ C₁ C₀' C₁' : ℝ,
        GameTheory.IsNashEquilibriumOn (priceSet duopolyPMin duopolyPMax)
          (expectedRevenue duopolySmoothLink.mu θ) (fun _ : Fin 2 ↦ (32 / 15 : ℝ)) ∧
        0 < C₀ ∧ 0 < C₁ ∧ 0 < C₀' ∧ 0 < C₁' ∧
        (∀ i : Fin 2,
          cumulativeRegret gaussianOmegaMeasure duopolySmoothLink.mu θ
              game'.gamma M'.price i 2 ≤
            C₀ + C₁ * (2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ)) ∧
        (∑ t ∈ Finset.Icc 1 2, ∫ ω, euclNorm (fun j ↦
            M'.price t ω j - (32 / 15 : ℝ)) ^ 2 ∂gaussianOmegaMeasure ≤
          C₀ + C₁ * (2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ)) ∧
        (∀ i : Fin 2,
          cumulativeRegret gaussianOmegaMeasure duopolySmoothLink.mu θ
              game'.gamma M'.price i 2 ≤
            C₀' + C₁' * ((2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) +
              Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ) / 18) *
                ∫ ω, ∑ t ∈ Finset.range 2, ∑ j : Fin 2,
                  |M'.price (t + 1) ω j - M'.price t ω j| ∂gaussianOmegaMeasure)) ∧
        (∑ t ∈ Finset.Icc 1 2, ∫ ω, euclNorm (fun j ↦
            M'.price t ω j - (32 / 15 : ℝ)) ^ 2 ∂gaussianOmegaMeasure ≤
          C₀' + C₁' * ((2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) +
            Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ) / 18) *
              ∫ ω, ∑ t ∈ Finset.range 2, ∑ j : Fin 2,
                |M'.price (t + 1) ω j - M'.price t ω j| ∂gaussianOmegaMeasure)) := by
    rintro θ rfl game' hNE' hint' M' hp_eq' htraj'
    have hU_idx : ∀ i : Fin 2, indexInterval (duopolyParamSpace.thetaSet i)
        (jointPriceSet duopolyPMin duopolyPMax) ⊆
        indexInterval (duopolyParamSpace.thetaSet i) (jointPriceSet duopolyPMin duopolyPMax) :=
      fun _ ↦ Set.Subset.rfl
    have hcurv_ext : ∀ i : Fin 2, ∀ u ∈ Set.Icc (-duopolyParamSpace.thetaBound i *
        priceNormBound duopolyPMax) (duopolyParamSpace.thetaBound i *
        priceNormBound duopolyPMax),
        u ∉ indexInterval (duopolyParamSpace.thetaSet i)
          (jointPriceSet duopolyPMin duopolyPMax) →
        duopolySmoothLink.cMu i ≤ deriv (duopolySmoothLink.mu i) u :=
      fun i u _ _ ↦ by
        simp only [duopolySmoothLink_cMu, duopolySmoothLink_mu, duopolyMu, deriv_linearLink]
        exact le_rfl
    obtain ⟨C₀, C₁, hC₀, hC₁, hthm⟩ := theorem_regret_pml_glucb.{0} hpMin hp hpMax_pos
      duopolyParamSpace duopolySmoothLink hU_idx hcurv_ext game' hNE' hint'
      (gamma := 200) (cLam := 18) (cVar := 0) (by norm_num) (by norm_num) le_rfl
    obtain ⟨C₀', C₁', hC₀', hC₁', hthm_uncond⟩ := theorem_regret_pml_glucb_unconditional.{0}
      hpMin hp hpMax_pos duopolyParamSpace duopolySmoothLink hU_idx hcurv_ext game' hNE'
      hint' (gamma := 200) (cLam := 18) (by norm_num) (by norm_num)
    have hvar' : ∀ ω : ℕ → Fin 2 → ℝ, ∀ j : Fin 2,
        ∑ t ∈ Finset.range 2, |M'.price (t + 1) ω j - M'.price t ω j| ≤
        0 * Real.sqrt ((2 : ℝ) * Real.log (1 + (2 : ℝ) / ((2 : ℝ) * 18))) := fun ω _ ↦ by
      simp [hp_eq']
    have h1 := hthm 2 le_rfl 18 hreg hlam_hi M'
      gaussianThetaHat gaussianThetaTilde htraj' hvar'
    have h2 := hthm_uncond 2 le_rfl 18 hreg hlam_hi M'
      gaussianThetaHat gaussianThetaTilde htraj'
    exact ⟨C₀, C₁, C₀', C₁', hNE', hC₀, hC₁, hC₀', hC₁', h1.1, h1.2, h2.1, h2.2⟩
  let hgame' : StrongConcaveContractionGame 2 duopolyPMin duopolyPMax
      duopolySmoothLink.mu duopolyThetaTrue := duopolySmoothLink_mu.symm ▸ duopolyGame
  have hgamma_eq : hgame'.gamma = duopolyGame.gamma :=
    duopolyGame_eqRec_gamma duopolySmoothLink_mu.symm duopolyGame
  have hNE' : GameTheory.IsNashEquilibriumOn (priceSet duopolyPMin duopolyPMax)
      (expectedRevenue duopolySmoothLink.mu duopolyThetaTrue) (fun _ : Fin 2 ↦ (32 / 15 : ℝ)) :=
    duopolySmoothLink_mu.symm ▸ duopoly_isNashEquilibrium
  have hint' : ∀ p ∈ jointPriceSet duopolyPMin duopolyPMax, ∀ i : Fin 2,
      hgame'.gamma i p ∈ Set.Ioo (duopolyPMin i) (duopolyPMax i) := fun p hp_mem i ↦ by
    rw [hgamma_eq]; exact duopolyGame_interior p hp_mem i
  obtain ⟨C₀, C₁, C₀', C₁', hNE_out, hbounds⟩ :=
    hgen duopolyThetaTrue duopolyParamSpace_thetaTrue hgame' hNE' hint'
      gaussianExpFamilyModel gaussianExpFamilyModel_price htraj
  rw [hgamma_eq] at hbounds
  exact ⟨fun _ : Fin 2 ↦ (32 / 15 : ℝ), gaussianThetaHat, gaussianThetaTilde,
    C₀, C₁, C₀', C₁', hNE_out, duopolyGame_interior, htraj, hbounds⟩

end GaussianModelWitness

end Papers.arxiv_2511_10718
