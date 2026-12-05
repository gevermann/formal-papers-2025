module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon van den Akker, Bas J. M. Werker, Bo
   Zhou, "Local Asymptotic Normality for Multi-Armed Bandits", arXiv:2512.12192,
   https://arxiv.org/abs/2512.12192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12192.LocalAsymptoticNormality

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Counterexample and Disproof for Coordinatewise Assumption 1(b)

Formalizes the concrete $2$-armed, $3$-parameter unit-variance Gaussian bandit counterexample
refuting the literal coordinatewise formulation of Assumption 1(b) in van den Akker, Werker, and
Zhou (`arXiv:2512.12192v1`, `banditlimit_LAN.tex`, lines 320–323, 605, and 624):

1. **Literal coordinatewise Assumption 1(b) (`HasCoordZeroScoreInvariance`)**:
   If $\dot{\ell}_{\theta, k}(Z_k)_j = 0$ $\mathcal{L}_{\theta, k}$-almost surely, then
   $u \mapsto f_k(\cdot \mid (\theta_1, \dots, u, \dots, \theta_p))$ is constant on a neighborhood
   of $\theta_j$ (holding all other coordinates fixed at $\theta_{-j}$).
2. **Cross-term Gaussian model & deterministic logarithmic policy**:
   On $\Theta = \mathbb{R}^3$ with unit Gaussian noise, $\mu_0(\vartheta) = \vartheta_0 +
   \vartheta_1 \vartheta_2$, $\mu_1(\vartheta) = \vartheta_1 + \vartheta_2$, and $\theta_0 =
   (1, 0, 0)$, the score $\dot{\ell}_{\theta_0, 0}(z) = (z - 1)(1, 0, 0)$ vanishes identically in
   coordinates $1$ and $2$, and holding either coordinate fixed at $0$ makes $\mu_0$ constant in the
   other. Under a deterministic logarithmic exploration schedule pulling arm $1$ at round $t \ge 1$
   iff $\lfloor \log(t + 1) \rfloor > \lfloor \log t \rfloor$, all standing assumptions
   (Assumption 1(a), literal coordinatewise Assumption 1(b), Assumption 1(c), and Assumption 2(b)
   with $C_0(\theta_0) = C_1(\theta_0) = 1$) hold jointly.
3. **Formal disproofs**:
   * `not_hasZeroScoreInvariance_crossTermBanditModel`: joint zero-score invariance fails.
   * `not_optArm_masking_crossTermBanditModel`: optimal-arm masking
     $\Lambda^{(T)}_{\theta_0, 0}(a_{0,T}\mathbf{R}_T^{-1} h) =
     \Lambda^{(T)}_{\theta_0, 0}(a_{0,T}\mathbf{R}_T^{-1} \tilde{h})$ fails at $h = (0, 1, 1)$.
   * `not_lan_expansion_crossTermBanditModel`: Proposition 2 Equation (6) (`\label{eqn:LAN}`)
     fails at $h = (0, 1, 1)$ because $\Lambda^{(T)}_{\theta_0, 0}(a_{0,T}\mathbf{R}_T^{-1} h) =
     -(T - \lfloor \log T \rfloor)/(2 (\log T)^2) + o_{\mathrm{P}}(1) \to -\infty$ in
     probability.

## Main declarations

* `Papers.«arxiv-2512.12192».HasCoordZeroScoreInvariance`
* `Papers.«arxiv-2512.12192».crossTermMean`, `Papers.«arxiv-2512.12192».crossTermBanditModel`,
  `Papers.«arxiv-2512.12192».crossTermTheta0`, `Papers.«arxiv-2512.12192».crossTermScore`,
  `Papers.«arxiv-2512.12192».crossTermRem`, `Papers.«arxiv-2512.12192».crossTermSched`,
  `Papers.«arxiv-2512.12192».crossTermLogPolicy`
* `Papers.«arxiv-2512.12192».hasUniqueOptimalArm_crossTermBanditModel`
* `Papers.«arxiv-2512.12192».isDifferentiableInQuadraticMean_crossTermBanditModel`
* `Papers.«arxiv-2512.12192».hasCoordZeroScoreInvariance_crossTermBanditModel`
* `Papers.«arxiv-2512.12192».isValidSamplingScheme_crossTermLogPolicy`
* `Papers.«arxiv-2512.12192».not_hasZeroScoreInvariance_crossTermBanditModel`
* `Papers.«arxiv-2512.12192».not_optArm_masking_crossTermBanditModel`
* `Papers.«arxiv-2512.12192».not_lan_expansion_crossTermBanditModel`

## Source correspondence

Refutes the literal coordinatewise formulation of Assumption 1(b) in
`banditlimit_LAN.tex` (lines 320–323) and its consequences in
Proposition 2 (`\label{prop:LAN}`, Equation (6), lines 605 and 624); see `## Formalization Notes`
in `Papers/arxiv_2512_12192/README.md`.
-/

public section

open Filter Finset Matrix MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_12192

/-! ### 1. Literal Coordinatewise Assumption 1(b) -/

/-- Literal coordinatewise Assumption 1(b) (`banditlimit_LAN.tex:320–323`): if the $j$-th
component of $\dot{\ell}_{\theta, k}(Z_k)$ vanishes $\mathcal{L}_{\theta, k}$-almost surely,
then $u \mapsto f_k(\cdot \mid (\theta_1, \dots, u, \dots, \theta_p))$ is constant on an
interval around $\theta_j$. -/
def HasCoordZeroScoreInvariance {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : Fin K, ∀ j : Fin p,
    (∀ᵐ z ∂armMeasure M k θ, score k z j = 0) →
    ∃ ε > 0, ∀ u : ℝ, |u - θ j| < ε →
      WithLp.toLp 2 (Function.update θ.ofLp j u) ∈ M.Θ →
      M.f k (WithLp.toLp 2 (Function.update θ.ofLp j u)) = M.f k θ

/-! ### 2. Concrete 2-Armed, 3-Parameter Cross-Term Gaussian Counterexample -/

/-- Arm reward mean function $\mu_0(\vartheta) = \vartheta_0 + \vartheta_1 \vartheta_2$ and
$\mu_1(\vartheta) = \vartheta_1 + \vartheta_2$ for the cross-term Gaussian counterexample. -/
noncomputable def crossTermMean (k : Fin 2) (ϑ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if k = 0 then ϑ 0 + ϑ 1 * ϑ 2 else ϑ 1 + ϑ 2

/-- Concrete $2$-armed, $3$-parameter unit-variance Gaussian bandit model on
$\Theta = \mathbb{R}^3$ with arm means $\mu_0(\vartheta) = \vartheta_0 + \vartheta_1 \vartheta_2$
and $\mu_1(\vartheta) = \vartheta_1 + \vartheta_2$. -/
noncomputable def crossTermBanditModel : ArmParamModel 2 3 where
  Θ := Set.univ
  isOpen_Θ := isOpen_univ
  ν := volume
  sigmaFinite_ν := inferInstance
  f k ϑ z := gaussianPDFReal (crossTermMean k ϑ) 1 z
  measurable_f k ϑ _ := measurable_gaussianPDFReal (crossTermMean k ϑ) 1
  pos_f k ϑ _ z := gaussianPDFReal_pos (crossTermMean k ϑ) 1 z one_ne_zero
  integrable_f k ϑ _ := integrable_gaussianPDFReal (crossTermMean k ϑ) 1
  integral_f_eq_one k ϑ _ := integral_gaussianPDFReal_eq_one (crossTermMean k ϑ) one_ne_zero

/-- Reference parameter $\theta_0 = (1, 0, 0) \in \mathbb{R}^3$, making arm $0$ uniquely
optimal with $\mu_0(\theta_0) = 1 > 0 = \mu_1(\theta_0)$. -/
noncomputable def crossTermTheta0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

theorem mem_crossTermBanditModel_Θ (ϑ : EuclideanSpace ℝ (Fin 3)) :
    ϑ ∈ crossTermBanditModel.Θ := Set.mem_univ _

theorem crossTermTheta0_mem : crossTermTheta0 ∈ crossTermBanditModel.Θ :=
  mem_crossTermBanditModel_Θ _

/-- Decidability of membership in `crossTermBanditModel.Θ = Set.univ`. -/
scoped instance instDecidablePredMemCrossTermTheta :
    DecidablePred (· ∈ crossTermBanditModel.Θ) :=
  fun ϑ ↦ isTrue (mem_crossTermBanditModel_Θ ϑ)

/-- Score function $\dot{\ell}_{\theta_0, 0}(z) = (z - 1)(1, 0, 0)$ and
$\dot{\ell}_{\theta_0, 1}(z) = z(0, 1, 1)$ at $\theta_0 = (1, 0, 0)$. -/
noncomputable def crossTermScore (k : Fin 2) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if k = 0 then (z - 1) • WithLp.toLp 2 ![1, 0, 0]
  else z • WithLp.toLp 2 ![0, 1, 1]

/-- Quadratic-mean remainder $r_k(\omega, z)$ for `crossTermBanditModel` at $\theta_0$. -/
noncomputable def crossTermRem (k : Fin 2) (ω : EuclideanSpace ℝ (Fin 3)) (z : ℝ) : ℝ :=
  2 * (Real.sqrt (crossTermBanditModel.f k (crossTermTheta0 + ω) z) /
      Real.sqrt (crossTermBanditModel.f k crossTermTheta0 z) - 1) -
    ⟪crossTermScore k z, ω⟫

/-- Deterministic logarithmic exploration schedule selecting suboptimal arm $1$ at round $t$ iff
$t \ge 1$ and $\lfloor \log(t + 1) \rfloor > \lfloor \log t \rfloor$. -/
noncomputable def crossTermSched (t : ℕ) : Fin 2 :=
  if 0 < t ∧ Nat.floor (Real.log (t : ℝ)) < Nat.floor (Real.log ((t + 1 : ℕ) : ℝ)) then 1
  else 0

/-- Concrete deterministic logarithmic exploration policy $\pi$ selecting arm `crossTermSched n`
at each round $n \in \mathbb{N}$ with probability $1$. -/
noncomputable def crossTermLogPolicy : BanditPolicy 2 where
  initDist := Measure.dirac 0
  isProbabilityMeasure_initDist := inferInstance
  stepKernel n := Kernel.const _ (Measure.dirac (crossTermSched (n + 1)))
  isMarkovKernel_stepKernel _ := inferInstance

private lemma armMeasure_crossTermBanditModel (k : Fin 2) (ϑ : EuclideanSpace ℝ (Fin 3)) :
    armMeasure crossTermBanditModel k ϑ = gaussianReal (crossTermMean k ϑ) 1 := by
  rw [armMeasure_def, gaussianReal_of_var_ne_zero (crossTermMean k ϑ) one_ne_zero]
  rfl

private lemma crossTermMean_theta0 (k : Fin 2) :
    crossTermMean k crossTermTheta0 = if k = 0 then 1 else 0 := by
  fin_cases k <;> simp [crossTermMean, crossTermTheta0]

private lemma crossTermMean_add (k : Fin 2) (ω : EuclideanSpace ℝ (Fin 3)) :
    crossTermMean k (crossTermTheta0 + ω) =
      if k = 0 then 1 + (ω 0 + ω 1 * ω 2) else ω 1 + ω 2 := by
  fin_cases k <;> simp [crossTermMean, crossTermTheta0, PiLp.add_apply]; ring

private lemma gaussianPDFReal_unit_mul_exp (t x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (t * x - t ^ 2 / 2) = gaussianPDFReal t 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma integrable_and_integral_gaussianRem_unit (t : ℝ) :
    Integrable (fun x ↦ 4 * (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2) (gaussianReal 0 1) ∧
      4 * ∫ x, (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2 ∂gaussianReal 0 1 =
        4 * (2 + t ^ 2 - 2 * (1 + t ^ 2) * Real.exp (-t ^ 2 / 2)) := by
  have h_e2 : Integrable (fun x ↦ Real.exp (2 * t * x - 2 * t ^ 2)) (gaussianReal 0 1) := by
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * t)).const_mul
      (Real.exp (-2 * t ^ 2))
    refine h.congr (.of_forall fun x ↦ ?_); dsimp only; rw [← Real.exp_add]; ring_nf
  have h_e1 : Integrable (fun x ↦ Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) := by
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t).const_mul (Real.exp (-t ^ 2))
    refine h.congr (.of_forall fun x ↦ ?_); dsimp only; rw [← Real.exp_add]; ring_nf
  have h_x : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h_x2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp (memLp_id_gaussianReal 2)
  have h_xe1 : Integrable (fun x ↦ x * Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) := by
    have h_lp1 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have h_lp2 : MemLp (fun x ↦ Real.exp (t * x - t ^ 2)) 2 (gaussianReal 0 1) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine h_e2.congr (.of_forall fun x ↦ ?_); dsimp only; rw [← Real.exp_nat_mul]; ring_nf
    exact h_lp1.integrable_mul h_lp2
  have hexp_sq (x : ℝ) : (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2 =
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1 + 2 * t * x + t ^ 2 * x ^ 2 := by
    have hsq : (Real.exp (t * x - t ^ 2)) ^ 2 = Real.exp (2 * t * x - 2 * t ^ 2) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linear_combination hsq
  have hi1 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) :=
    h_e2.sub (h_e1.const_mul 2)
  have hi2 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2))) (gaussianReal 0 1) :=
    hi1.sub (h_xe1.const_mul (2 * t))
  have hi3 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1) (gaussianReal 0 1) :=
    hi2.add (integrable_const (1 : ℝ))
  have hi4 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1 + 2 * t * x) (gaussianReal 0 1) :=
    hi3.add (h_x.const_mul (2 * t))
  have hint_base : Integrable (fun x ↦ (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2)
      (gaussianReal 0 1) := by
    simp_rw [hexp_sq]; exact hi4.add (h_x2.const_mul (t ^ 2))
  refine ⟨hint_base.const_mul 4, ?_⟩
  congr 1
  simp_rw [hexp_sq]
  rw [integral_add hi4 (h_x2.const_mul (t ^ 2)), integral_add hi3 (h_x.const_mul (2 * t)),
    integral_add hi2 (integrable_const (1 : ℝ)), integral_sub hi1 (h_xe1.const_mul (2 * t)),
    integral_sub h_e2 (h_e1.const_mul 2)]
  have hi_e2 : ∫ x, Real.exp (2 * t * x - 2 * t ^ 2) ∂gaussianReal 0 1 = 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq : (fun x ↦ gaussianPDFReal 0 1 x • Real.exp (2 * t * x - 2 * t ^ 2)) =
        gaussianPDFReal (2 * t) 1 := by
      ext x; simp only [smul_eq_mul]
      have h := gaussianPDFReal_unit_mul_exp (2 * t) x; convert h using 3; ring
    rw [heq, integral_gaussianPDFReal_eq_one (2 * t) one_ne_zero]
  have hi_e1 : ∫ x, Real.exp (t * x - t ^ 2) ∂gaussianReal 0 1 = Real.exp (-t ^ 2 / 2) := by
    have hfac : (fun x ↦ Real.exp (t * x - t ^ 2)) =
        fun x ↦ Real.exp (-t ^ 2 / 2) * Real.exp (t * x - t ^ 2 / 2) := by
      ext x; rw [← Real.exp_add]; ring_nf
    rw [hfac, integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq : (fun x ↦ gaussianPDFReal 0 1 x • Real.exp (t * x - t ^ 2 / 2)) =
        gaussianPDFReal t 1 := by
      ext x; simp only [smul_eq_mul]; exact gaussianPDFReal_unit_mul_exp t x
    rw [heq, integral_gaussianPDFReal_eq_one t one_ne_zero, mul_one]
  have hi_xe1 : ∫ x, x * Real.exp (t * x - t ^ 2) ∂gaussianReal 0 1 =
      t * Real.exp (-t ^ 2 / 2) := by
    have hfac : (fun x ↦ x * Real.exp (t * x - t ^ 2)) =
        fun x ↦ Real.exp (-t ^ 2 / 2) * (x * Real.exp (t * x - t ^ 2 / 2)) := by
      ext x; rw [mul_left_comm, ← Real.exp_add]; ring_nf
    rw [hfac, integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq : (fun x ↦ gaussianPDFReal 0 1 x • (x * Real.exp (t * x - t ^ 2 / 2))) =
        fun x ↦ gaussianPDFReal t 1 x • x := by
      ext x; simp only [smul_eq_mul]
      rw [← mul_assoc, mul_comm _ x, mul_assoc, gaussianPDFReal_unit_mul_exp t x, mul_comm]
    rw [heq, ← integral_gaussianReal_eq_integral_smul one_ne_zero, integral_id_gaussianReal]; ring
  have hi_x2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv; simpa using hv
  rw [integral_const_mul, integral_const_mul, integral_const, integral_const_mul,
    integral_const_mul, hi_e2, hi_e1, hi_xe1, integral_id_gaussianReal, hi_x2]
  simp only [probReal_univ, one_smul]; ring

private lemma integrable_gaussianRem_sq (μ δ : ℝ) :
    Integrable (fun z ↦ (2 * (Real.exp ((z - μ) * δ / 2 - δ ^ 2 / 4) - 1 - (z - μ) * δ / 2)) ^ 2)
      (gaussianReal μ 1) := by
  have hmap : (gaussianReal μ 1).map (fun z : ℝ ↦ z - μ) = gaussianReal 0 1 := by
    simp only [gaussianReal_map_sub_const, sub_self]
  have hint0 := (integrable_and_integral_gaussianRem_unit (δ / 2)).1
  rw [← hmap] at hint0
  refine ((integrable_map_measure (by fun_prop)
    (by fun_prop)).mp hint0).congr (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  have harg : (z - μ) * δ / 2 - δ ^ 2 / 4 = δ / 2 * (z - μ) - (δ / 2) ^ 2 := by ring
  rw [harg]; ring

private lemma integral_gaussianRem_sq_le (μ δ : ℝ) :
    ∫ z, (2 * (Real.exp ((z - μ) * δ / 2 - δ ^ 2 / 4) - 1 - (z - μ) * δ / 2)) ^ 2
      ∂gaussianReal μ 1 ≤ δ ^ 4 / 4 := by
  have hmap : (gaussianReal μ 1).map (fun z : ℝ ↦ z - μ) = gaussianReal 0 1 := by
    simp only [gaussianReal_map_sub_const, sub_self]
  let t : ℝ := δ / 2
  have hsub : ∫ z, (2 * (Real.exp ((z - μ) * δ / 2 - δ ^ 2 / 4) - 1 - (z - μ) * δ / 2)) ^ 2
      ∂gaussianReal μ 1 =
      4 * ∫ x, (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2 ∂gaussianReal 0 1 := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    congr 1; ext z
    have harg : (z - μ) * δ / 2 - δ ^ 2 / 4 = t * (z - μ) - t ^ 2 := by dsimp only [t]; ring
    rw [harg]; ring
  dsimp only [t] at hsub ⊢
  rw [hsub, (integrable_and_integral_gaussianRem_unit (δ / 2)).2]
  have hexp_ge : 1 - (δ / 2) ^ 2 / 2 ≤ Real.exp (-((δ / 2) ^ 2) / 2) := by
    linarith [Real.add_one_le_exp (-((δ / 2) ^ 2) / 2)]
  have hnum_le : 4 * (2 + (δ / 2) ^ 2 - 2 * (1 + (δ / 2) ^ 2) * Real.exp (-((δ / 2) ^ 2) / 2)) ≤
      4 * (δ / 2) ^ 4 := by
    nlinarith [sq_nonneg (δ / 2)]
  linarith

private lemma sqrt_gaussianPDFReal_div_eq (μ δ z : ℝ) :
    Real.sqrt (gaussianPDFReal (μ + δ) 1 z) / Real.sqrt (gaussianPDFReal μ 1 z) =
      Real.exp ((z - μ) * δ / 2 - δ ^ 2 / 4) := by
  dsimp only [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one]
  have h_pos_c : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  rw [Real.sqrt_mul h_pos_c.le, Real.sqrt_mul h_pos_c.le,
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr h_pos_c).ne',
    ← Real.sqrt_div (Real.exp_nonneg _), ← Real.exp_sub, Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1; ring

private lemma crossTermRem_zero_eq (ω : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    crossTermRem 0 ω z =
      2 * (Real.exp ((z - 1) * (ω 0 + ω 1 * ω 2) / 2 - (ω 0 + ω 1 * ω 2) ^ 2 / 4) - 1 -
        (z - 1) * (ω 0 + ω 1 * ω 2) / 2) + (z - 1) * (ω 1 * ω 2) := by
  dsimp only [crossTermRem, crossTermBanditModel]
  rw [crossTermMean_theta0, ite_eq_left rfl, crossTermMean_add, ite_eq_left rfl,
    sqrt_gaussianPDFReal_div_eq 1 (ω 0 + ω 1 * ω 2) z]
  have hinner : ⟪crossTermScore 0 z, ω⟫ = (z - 1) * ω 0 := by
    simp [crossTermScore, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [hinner]; ring

private lemma crossTermRem_one_eq (ω : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    crossTermRem 1 ω z =
      2 * (Real.exp ((z - 0) * (ω 1 + ω 2) / 2 - (ω 1 + ω 2) ^ 2 / 4) - 1 -
        (z - 0) * (ω 1 + ω 2) / 2) := by
  dsimp only [crossTermRem, crossTermBanditModel]
  rw [crossTermMean_theta0, ite_eq_right one_ne_zero, crossTermMean_add, ite_eq_right one_ne_zero,
    ← zero_add (ω 1 + ω 2), sqrt_gaussianPDFReal_div_eq 0 (ω 1 + ω 2) z]
  have hinner : ⟪crossTermScore 1 z, ω⟫ = z * (ω 1 + ω 2) := by
    simp [crossTermScore, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [hinner]; ring_nf

/-! ### 3. Verification of All Standing Assumptions -/

/-- **Assumption 1(c)** (`HasUniqueOptimalArm`) for `crossTermBanditModel`: arm $0$ has mean
$\mu_0(\theta_0) = 1 > 0 = \mu_1(\theta_0)$. -/
theorem hasUniqueOptimalArm_crossTermBanditModel :
    HasUniqueOptimalArm crossTermBanditModel crossTermTheta0 0 := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [armMeasure_crossTermBanditModel]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  · fin_cases k
    · exact absurd rfl hk
    · simp [armMeasure_crossTermBanditModel, integral_id_gaussianReal, crossTermMean_theta0]

/-- **Assumption 1(a)** (`IsDifferentiableInQuadraticMean`) for `crossTermBanditModel`. -/
theorem isDifferentiableInQuadraticMean_crossTermBanditModel :
    IsDifferentiableInQuadraticMean crossTermBanditModel crossTermTheta0
      crossTermScore crossTermRem := by
  have hsc0 : crossTermScore 0 = fun z : ℝ ↦ (z - 1) • WithLp.toLp 2 ![1, 0, 0] :=
    funext fun z ↦ by simp [crossTermScore]
  have hsc1 : crossTermScore 1 = fun z : ℝ ↦ z • WithLp.toLp 2 ![0, 1, 1] :=
    funext fun z ↦ by simp [crossTermScore]
  intro k
  fin_cases k <;> dsimp only
  · change Measurable (crossTermScore 0) ∧ (∀ ω, Measurable (crossTermRem 0 ω)) ∧
      MemLp (crossTermScore 0) 2 (armMeasure crossTermBanditModel 0 crossTermTheta0) ∧
      (0 < ∫ z, ‖crossTermScore 0 z‖ ^ 2 ∂armMeasure crossTermBanditModel 0 crossTermTheta0) ∧
      (∀ ω, crossTermTheta0 + ω ∈ crossTermBanditModel.Θ → ∀ z,
        Real.sqrt (crossTermBanditModel.f 0 (crossTermTheta0 + ω) z) /
          Real.sqrt (crossTermBanditModel.f 0 crossTermTheta0 z) =
        1 + 1 / 2 * (⟪crossTermScore 0 z, ω⟫ + crossTermRem 0 ω z)) ∧
      Tendsto (fun ω ↦ (∫ z, (crossTermRem 0 ω z) ^ 2
        ∂armMeasure crossTermBanditModel 0 crossTermTheta0) / ‖ω‖ ^ 2) (𝓝[≠] 0) (𝓝 0)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsc0]; exact (measurable_id.sub measurable_const).smul_const _
    · intro ω
      have heq : crossTermRem 0 ω = fun z ↦
          2 * (Real.exp ((z - 1) * (ω 0 + ω 1 * ω 2) / 2 - (ω 0 + ω 1 * ω 2) ^ 2 / 4) - 1 -
            (z - 1) * (ω 0 + ω 1 * ω 2) / 2) + (z - 1) * (ω 1 * ω 2) :=
        funext (crossTermRem_zero_eq ω)
      rw [heq]; fun_prop
    · rw [armMeasure_crossTermBanditModel, hsc0]
      exact (ContinuousLinearMap.toSpanSingleton ℝ _).comp_memLp'
        ((memLp_id_gaussianReal 2).sub (memLp_const _))
    · rw [armMeasure_crossTermBanditModel]
      have hnorm_eq (z : ℝ) : ‖crossTermScore 0 z‖ ^ 2 = (z - 1) ^ 2 := by
        simp [crossTermScore, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [hnorm_eq, crossTermMean_theta0, ↓reduceIte]
      have hv := variance_fun_id_gaussianReal (μ := 1) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
      simp only [NNReal.coe_one] at hv; rw [hv]; exact zero_lt_one
    · intro ω _ z; dsimp only [crossTermRem]; ring
    · rw [armMeasure_crossTermBanditModel, crossTermMean_theta0]
      simp only [↓reduceIte]
      have hbnd : ∀ᶠ ω in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3)),
          ‖(∫ z, (crossTermRem 0 ω z) ^ 2 ∂gaussianReal 1 1) / ‖ω‖ ^ 2‖ ≤ 10 * ‖ω‖ ^ 2 := by
        have hball : {ω : EuclideanSpace ℝ (Fin 3) | ‖ω‖ < 1} ∈
            𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
          simpa [Metric.ball, dist_zero_right] using
            Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with ω hω hω1
        rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
        let δ : ℝ := ω 0 + ω 1 * ω 2
        let f₁ : ℝ → ℝ := fun z ↦
          2 * (Real.exp ((z - 1) * δ / 2 - δ ^ 2 / 4) - 1 - (z - 1) * δ / 2)
        let f₂ : ℝ → ℝ := fun z ↦ (z - 1) * (ω 1 * ω 2)
        have hf₁_int := integrable_gaussianRem_sq 1 δ
        have hf₂_eq_fn : (fun z ↦ (f₂ z) ^ 2) = fun z ↦ (ω 1 * ω 2) ^ 2 * (z - 1) ^ 2 := by
          ext z; dsimp only [f₂]; ring
        have hf₂_int : Integrable (fun z ↦ (f₂ z) ^ 2) (gaussianReal 1 1) := by
          rw [hf₂_eq_fn]
          exact ((memLp_id_gaussianReal 2).sub (memLp_const _)).integrable_sq.const_mul _
        have hvar1 : ∫ z : ℝ, (z - 1) ^ 2 ∂gaussianReal 1 1 = 1 := by
          have hv := variance_fun_id_gaussianReal (μ := 1) (v := 1)
          rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
          simpa using hv
        have hf₂_eq : ∫ z, (f₂ z) ^ 2 ∂gaussianReal 1 1 = (ω 1 * ω 2) ^ 2 := by
          rw [hf₂_eq_fn, integral_const_mul, hvar1, mul_one]
        have hrem_int : Integrable (fun z ↦ (crossTermRem 0 ω z) ^ 2) (gaussianReal 1 1) := by
          have heq : (fun z ↦ (crossTermRem 0 ω z) ^ 2) = fun z ↦ (f₁ z + f₂ z) ^ 2 := by
            ext z; rw [crossTermRem_zero_eq]
          rw [heq]
          exact (((memLp_two_iff_integrable_sq (by fun_prop)).mpr hf₁_int).add
            ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hf₂_int)).integrable_sq
        have h0 : |ω 0| ≤ ‖ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ω 0
        have h1 : |ω 1| ≤ ‖ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ω 1
        have h2 : |ω 2| ≤ ‖ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ω 2
        have h12_abs : |ω 1 * ω 2| ≤ ‖ω‖ ^ 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg (ω 1), abs_nonneg (ω 2)]
        have h12_sq : (ω 1 * ω 2) ^ 2 ≤ ‖ω‖ ^ 4 := by
          rw [← sq_abs (ω 1 * ω 2)]; nlinarith [abs_nonneg (ω 1 * ω 2), sq_nonneg (‖ω‖ ^ 2)]
        have hδ_abs : |δ| ≤ 2 * ‖ω‖ := by
          have htri := abs_add_le (ω 0) (ω 1 * ω 2)
          have hsq_le : ‖ω‖ ^ 2 ≤ ‖ω‖ := by nlinarith [norm_nonneg ω, hω1]
          linarith
        have hδ4 : δ ^ 4 ≤ 16 * ‖ω‖ ^ 4 := by
          have h2' : δ ^ 2 ≤ 4 * ‖ω‖ ^ 2 := by
            rw [← sq_abs δ]; nlinarith [abs_nonneg δ, norm_nonneg ω]
          nlinarith [sq_nonneg (δ ^ 2), sq_nonneg (‖ω‖ ^ 2)]
        have h_f1_bound : 2 * ∫ z, (f₁ z) ^ 2 ∂gaussianReal 1 1 ≤ 2 * (δ ^ 4 / 4) :=
          mul_le_mul_of_nonneg_left (integral_gaussianRem_sq_le 1 δ) zero_le_two
        have hint_le : ∫ z, (crossTermRem 0 ω z) ^ 2 ∂gaussianReal 1 1 ≤ 10 * ‖ω‖ ^ 4 := by
          calc ∫ z, (crossTermRem 0 ω z) ^ 2 ∂gaussianReal 1 1
              ≤ ∫ z, (2 * (f₁ z) ^ 2 + 2 * (f₂ z) ^ 2) ∂gaussianReal 1 1 :=
                integral_mono hrem_int ((hf₁_int.const_mul 2).add (hf₂_int.const_mul 2))
                  fun z ↦ by
                    have hδ_def : δ = ω 0 + ω 1 * ω 2 := rfl
                    have hsq : 0 ≤ (f₁ z - f₂ z) ^ 2 := sq_nonneg _
                    rw [crossTermRem_zero_eq]; dsimp only [f₁, f₂] at hsq ⊢; rw [hδ_def] at hsq ⊢
                    linarith
            _ = 2 * ∫ z, (f₁ z) ^ 2 ∂gaussianReal 1 1 +
                  2 * ∫ z, (f₂ z) ^ 2 ∂gaussianReal 1 1 := by
                rw [integral_add (hf₁_int.const_mul 2) (hf₂_int.const_mul 2),
                  integral_const_mul, integral_const_mul]
            _ ≤ 2 * (δ ^ 4 / 4) + 2 * (ω 1 * ω 2) ^ 2 := by linarith [hf₂_eq]
            _ ≤ 10 * ‖ω‖ ^ 4 := by linarith
        rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hω))]; linarith
      refine squeeze_zero_norm' (a := fun ω : EuclideanSpace ℝ (Fin 3) ↦ 10 * ‖ω‖ ^ 2) hbnd ?_
      have hcont : Continuous (fun ω : EuclideanSpace ℝ (Fin 3) ↦ 10 * ‖ω‖ ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · change Measurable (crossTermScore 1) ∧ (∀ ω, Measurable (crossTermRem 1 ω)) ∧
      MemLp (crossTermScore 1) 2 (armMeasure crossTermBanditModel 1 crossTermTheta0) ∧
      (0 < ∫ z, ‖crossTermScore 1 z‖ ^ 2 ∂armMeasure crossTermBanditModel 1 crossTermTheta0) ∧
      (∀ ω, crossTermTheta0 + ω ∈ crossTermBanditModel.Θ → ∀ z,
        Real.sqrt (crossTermBanditModel.f 1 (crossTermTheta0 + ω) z) /
          Real.sqrt (crossTermBanditModel.f 1 crossTermTheta0 z) =
        1 + 1 / 2 * (⟪crossTermScore 1 z, ω⟫ + crossTermRem 1 ω z)) ∧
      Tendsto (fun ω ↦ (∫ z, (crossTermRem 1 ω z) ^ 2
        ∂armMeasure crossTermBanditModel 1 crossTermTheta0) / ‖ω‖ ^ 2) (𝓝[≠] 0) (𝓝 0)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsc1]; exact measurable_id.smul_const _
    · intro ω
      have heq : crossTermRem 1 ω = fun z ↦
          2 * (Real.exp ((z - 0) * (ω 1 + ω 2) / 2 - (ω 1 + ω 2) ^ 2 / 4) - 1 -
            (z - 0) * (ω 1 + ω 2) / 2) :=
        funext (crossTermRem_one_eq ω)
      rw [heq]; fun_prop
    · rw [armMeasure_crossTermBanditModel, hsc1]
      exact (ContinuousLinearMap.toSpanSingleton ℝ _).comp_memLp' (memLp_id_gaussianReal 2)
    · rw [armMeasure_crossTermBanditModel]
      have hnorm_eq (z : ℝ) : ‖crossTermScore 1 z‖ ^ 2 = z ^ 2 * 2 := by
        simp [crossTermScore, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; ring
      simp only [hnorm_eq, integral_mul_const, crossTermMean_theta0, one_ne_zero, ↓reduceIte]
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
      simp only [NNReal.coe_one, sub_zero] at hv; rw [hv]; norm_num
    · intro ω _ z; dsimp only [crossTermRem]; ring
    · rw [armMeasure_crossTermBanditModel, crossTermMean_theta0]
      simp only [one_ne_zero, ↓reduceIte]
      have hbnd : ∀ ω : EuclideanSpace ℝ (Fin 3), ω ≠ 0 →
          ‖(∫ z, (crossTermRem 1 ω z) ^ 2 ∂gaussianReal 0 1) / ‖ω‖ ^ 2‖ ≤ 4 * ‖ω‖ ^ 2 := by
        intro ω hω
        rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
        simp_rw [crossTermRem_one_eq]
        have h1 : |ω 1| ≤ ‖ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ω 1
        have h2 : |ω 2| ≤ ‖ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ω 2
        have hδ_abs : |ω 1 + ω 2| ≤ 2 * ‖ω‖ := (abs_add_le _ _).trans (by linarith)
        have hδ4 : (ω 1 + ω 2) ^ 4 ≤ 16 * ‖ω‖ ^ 4 := by
          have h2' : (ω 1 + ω 2) ^ 2 ≤ 4 * ‖ω‖ ^ 2 := by
            rw [← sq_abs (ω 1 + ω 2)]; nlinarith [abs_nonneg (ω 1 + ω 2), norm_nonneg ω]
          nlinarith [sq_nonneg ((ω 1 + ω 2) ^ 2), sq_nonneg (‖ω‖ ^ 2)]
        rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hω))]
        linarith [integral_gaussianRem_sq_le 0 (ω 1 + ω 2)]
      refine squeeze_zero_norm' (a := fun ω : EuclideanSpace ℝ (Fin 3) ↦ 4 * ‖ω‖ ^ 2)
        (eventually_nhdsWithin_of_forall hbnd) ?_
      have hcont : Continuous (fun ω : EuclideanSpace ℝ (Fin 3) ↦ 4 * ‖ω‖ ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Explicit Fisher information matrices $\boldsymbol{J}_{\theta_0, 0} = \mathrm{diag}(1, 0, 0)$
and $\boldsymbol{J}_{\theta_0, 1} = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 1 & 1 \\ 0 & 1 & 1
\end{pmatrix}$. -/
theorem fisherInfoMatrix_crossTermBanditModel (k : Fin 2) (l m : Fin 3) :
    fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore k l m =
      if k = 0 then (if l = 0 ∧ m = 0 then 1 else 0)
      else (if l ≠ 0 ∧ m ≠ 0 then 1 else 0) := by
  rw [fisherInfoMatrix_apply, armMeasure_crossTermBanditModel, crossTermMean_theta0]
  fin_cases k
  · have hvar1 : ∫ z : ℝ, (z - 1) ^ 2 ∂gaussianReal 1 1 = 1 := by
      have hv := variance_fun_id_gaussianReal (μ := 1) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
      simpa using hv
    fin_cases l <;> fin_cases m <;> simp [crossTermScore, ← sq, hvar1]
  · have hvar0 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
      simpa using hv
    fin_cases l <;> fin_cases m <;> simp [crossTermScore, ← sq, hvar0]

/-- **Literal coordinatewise Assumption 1(b)** (`HasCoordZeroScoreInvariance`) holds for
`crossTermBanditModel` at $\theta_0 = (1, 0, 0)$: for arm $0$, coordinates $1$ and $2$ have
identically zero score and varying either one individually while holding the other fixed at $0$
leaves $\mu_0(1, u, 0) = \mu_0(1, 0, u) = 1$ unchanged. -/
theorem hasCoordZeroScoreInvariance_crossTermBanditModel :
    HasCoordZeroScoreInvariance crossTermBanditModel crossTermTheta0 crossTermScore := by
  intro k j hae
  fin_cases k <;> fin_cases j
  · exfalso
    change ∀ᵐ z ∂armMeasure crossTermBanditModel 0 crossTermTheta0, crossTermScore 0 z 0 = 0 at hae
    have hJ0 : fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore 0 0 0 = 0 := by
      rw [fisherInfoMatrix_apply]; exact integral_eq_zero_of_ae (hae.mono fun z hz ↦ by simp [hz])
    rw [fisherInfoMatrix_crossTermBanditModel] at hJ0; simp at hJ0
  · refine ⟨1, zero_lt_one, fun u _ _ ↦ ?_⟩
    ext z; dsimp only [crossTermBanditModel]; congr 1; simp [crossTermMean, crossTermTheta0]
  · refine ⟨1, zero_lt_one, fun u _ _ ↦ ?_⟩
    ext z; dsimp only [crossTermBanditModel]; congr 1; simp [crossTermMean, crossTermTheta0]
  · refine ⟨1, zero_lt_one, fun u _ _ ↦ ?_⟩
    ext z; rfl
  · exfalso
    change ∀ᵐ z ∂armMeasure crossTermBanditModel 1 crossTermTheta0, crossTermScore 1 z 1 = 0 at hae
    have hJ0 : fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore 1 1 1 = 0 := by
      rw [fisherInfoMatrix_apply]; exact integral_eq_zero_of_ae (hae.mono fun z hz ↦ by simp [hz])
    rw [fisherInfoMatrix_crossTermBanditModel] at hJ0; simp at hJ0
  · exfalso
    change ∀ᵐ z ∂armMeasure crossTermBanditModel 1 crossTermTheta0, crossTermScore 1 z 2 = 0 at hae
    have hJ0 : fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore 1 2 2 = 0 := by
      rw [fisherInfoMatrix_apply]; exact integral_eq_zero_of_ae (hae.mono fun z hz ↦ by simp [hz])
    rw [fisherInfoMatrix_crossTermBanditModel] at hJ0; simp at hJ0

private lemma crossTermSched_indicator_eq (t : ℕ) (ht : 1 ≤ t) :
    (if crossTermSched t = 1 then (1 : ℕ) else 0) =
      Nat.floor (Real.log ((t + 1 : ℕ) : ℝ)) - Nat.floor (Real.log (t : ℝ)) := by
  let a : ℕ := Nat.floor (Real.log (t : ℝ))
  let b : ℕ := Nat.floor (Real.log ((t + 1 : ℕ) : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hab_le : a ≤ b :=
    Nat.floor_mono (Real.log_le_log ht_pos (by exact_mod_cast Nat.le_succ t))
  have hlog_lt_a1 : Real.log (t : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff_lt_one : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) < 1 := by
    rw [← Real.log_div ht1_pos.ne' ht_pos.ne']
    have hdiv_le : ((t + 1 : ℕ) : ℝ) / (t : ℝ) ≤ 2 := by
      rw [div_le_iff₀ ht_pos]; have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      push_cast; linarith
    have htwo_lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    calc Real.log (((t + 1 : ℕ) : ℝ) / (t : ℝ))
        ≤ Real.log 2 := Real.log_le_log (by positivity) hdiv_le
      _ < Real.log (Real.exp 1) := Real.log_lt_log zero_lt_two htwo_lt
      _ = 1 := Real.log_exp 1
  push_cast at hdiff_lt_one
  have hb_lt : b < a + 2 := by
    rw [Nat.floor_lt (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t + 1)))]
    push_cast; linarith
  have ht0 : 0 < t := by omega
  dsimp only [crossTermSched]
  change (if (if 0 < t ∧ a < b then (1 : Fin 2) else 0) = 1 then (1 : ℕ) else 0) = b - a
  by_cases hlt : a < b
  · have hb_eq : b = a + 1 := by omega
    simp [ht0, hb_eq]
  · have hb_eq : b = a := by omega
    simp [ht0, hb_eq]

private lemma card_crossTermSched_eq_one (T : ℕ) (hT : 1 ≤ T) :
    ((Finset.range T).filter (fun s ↦ crossTermSched s = 1)).card =
      Nat.floor (Real.log (T : ℝ)) := by
  induction T, hT using Nat.le_induction with
  | base => simp [crossTermSched]
  | succ m hm ih =>
    have hnot : m ∉ Finset.range m := Finset.notMem_range_self
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h1
    · rw [Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_filter.mp h).1), ih]
      have hind := crossTermSched_indicator_eq m hm
      rw [ite_eq_left h1] at hind
      have hmono : Nat.floor (Real.log (m : ℝ)) ≤ Nat.floor (Real.log ((m + 1 : ℕ) : ℝ)) :=
        Nat.floor_mono (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m))
      omega
    · rw [ih]
      have hind := crossTermSched_indicator_eq m hm
      rw [ite_eq_right h1] at hind
      have hmono : Nat.floor (Real.log (m : ℝ)) ≤ Nat.floor (Real.log ((m + 1 : ℕ) : ℝ)) :=
        Nat.floor_mono (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m))
      omega

private lemma ae_arm_eq_crossTermSched :
    ∀ᵐ ω ∂banditInfiniteMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem,
      ∀ n : ℕ, (ω n).1 = crossTermSched n := by
  let P := banditInfiniteMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_banditInfiniteMeasure crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem
  have : IsProbabilityMeasure
      (banditInitMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0) :=
    isProbabilityMeasure_banditInitMeasure crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem
  have : ∀ n, IsMarkovKernel
      (banditStepKernel crossTermBanditModel crossTermLogPolicy crossTermTheta0 n) :=
    fun n ↦ isMarkovKernel_banditStepKernel crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem n
  rw [ae_all_iff]
  intro n
  have hdirac : P.map (fun ω : ℕ → Fin 2 × ℝ ↦ (ω n).1) = Measure.dirac (crossTermSched n) := by
    cases n with
    | zero =>
      have hcomp : (fun ω : ℕ → Fin 2 × ℝ ↦ (ω 0).1) = Prod.fst ∘ fun ω ↦ ω 0 := rfl
      rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
        map_zero_banditInfiniteMeasure, banditInitMeasure_def]
      change Measure.map Prod.fst
        (⇑(armStepKernel crossTermBanditModel crossTermTheta0) ∘ₘ Measure.dirac (0 : Fin 2)) =
        Measure.dirac (crossTermSched 0)
      rw [Measure.dirac_bind (f := ⇑(armStepKernel crossTermBanditModel crossTermTheta0))
          (Kernel.measurable _),
        armStepKernel_def, Measure.map_map measurable_fst measurable_prodMk_left]
      have : IsProbabilityMeasure (armMeasure crossTermBanditModel 0 crossTermTheta0) :=
        isProbabilityMeasure_armMeasure crossTermBanditModel 0 crossTermTheta0_mem
      have h0 : crossTermSched 0 = 0 := by simp [crossTermSched]
      rw [h0]
      change Measure.map (fun _ : ℝ ↦ (0 : Fin 2))
        (armMeasure crossTermBanditModel 0 crossTermTheta0) = Measure.dirac 0
      rw [Measure.map_const, measure_univ, one_smul]
    | succ m =>
      let proj : (ℕ → Fin 2 × ℝ) → (Π _ : Finset.Iic m, Fin 2 × ℝ) × (Fin 2 × ℝ) :=
        fun ω ↦ (frestrictLe m ω, ω (m + 1))
      have hproj : Measurable proj :=
        (measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
      have hcomp : (fun ω : ℕ → Fin 2 × ℝ ↦ (ω (m + 1)).1) =
          (Prod.fst ∘ Prod.snd) ∘ proj := rfl
      rw [hcomp, ← Measure.map_map (measurable_fst.comp measurable_snd) hproj]
      dsimp only [P, proj]
      rw [banditInfiniteMeasure_def,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      have hstep (x : Π _ : Finset.Iic m, Fin 2 × ℝ) :
          banditStepKernel crossTermBanditModel crossTermLogPolicy crossTermTheta0 m x =
            (armMeasure crossTermBanditModel (crossTermSched (m + 1)) crossTermTheta0).map
              (fun y ↦ (crossTermSched (m + 1), y)) := by
        change ⇑(armStepKernel crossTermBanditModel crossTermTheta0) ∘ₘ
          Measure.dirac (crossTermSched (m + 1)) = _
        rw [Measure.dirac_bind (f := ⇑(armStepKernel crossTermBanditModel crossTermTheta0))
            (Kernel.measurable _), armStepKernel_def]
      ext s hs
      rw [Measure.map_apply (measurable_fst.comp measurable_snd) hs,
        @Measure.compProd_apply _ _ MeasurableSpace.pi _ _ _ _ _ _
          (hs.preimage (measurable_fst.comp measurable_snd))]
      have hinner (x : Π _ : Finset.Iic m, Fin 2 × ℝ) :
          banditStepKernel crossTermBanditModel crossTermLogPolicy crossTermTheta0 m x
            (Prod.mk x ⁻¹' ((Prod.fst ∘ Prod.snd) ⁻¹' s)) =
            Measure.dirac (crossTermSched (m + 1)) s := by
        have hset_eq : (Prod.mk x ⁻¹' ((Prod.fst ∘ Prod.snd) ⁻¹' s) : Set (Fin 2 × ℝ)) =
            Prod.fst ⁻¹' s := rfl
        rw [hstep x, hset_eq, Measure.map_apply measurable_prodMk_left (hs.preimage measurable_fst)]
        have : IsProbabilityMeasure
            (armMeasure crossTermBanditModel (crossTermSched (m + 1)) crossTermTheta0) :=
          isProbabilityMeasure_armMeasure crossTermBanditModel (crossTermSched (m + 1))
            crossTermTheta0_mem
        by_cases hmem : crossTermSched (m + 1) ∈ s
        · have hpre : (fun y : ℝ ↦ (crossTermSched (m + 1), y)) ⁻¹'
              (Prod.fst ⁻¹' s) = Set.univ := by
            ext y; simp [hmem]
          rw [hpre, measure_univ, Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem,
            Pi.one_apply]
        · have hpre : (fun y : ℝ ↦ (crossTermSched (m + 1), y)) ⁻¹'
              (Prod.fst ⁻¹' s) = ∅ := by
            ext y; simp [hmem]
          rw [hpre, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
      simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have hmeas_n : Measurable (fun ω : ℕ → Fin 2 × ℝ ↦ (ω n).1) :=
    measurable_fst.comp (measurable_pi_apply n)
  have hnull : P ((fun ω : ℕ → Fin 2 × ℝ ↦ (ω n).1) ⁻¹' {crossTermSched n}ᶜ) = 0 := by
    rw [← Measure.map_apply hmeas_n (MeasurableSet.singleton _).compl, hdirac,
      Measure.dirac_apply' _ (MeasurableSet.singleton _).compl]
    simp
  rw [ae_iff]
  convert hnull using 2; ext ω; simp

/-- **Assumption 2(b)** (`IsValidSamplingScheme`) holds for `crossTermLogPolicy` under
`.logarithmic` with $C_0(\theta_0) = C_1(\theta_0) = 1$. -/
theorem isValidSamplingScheme_crossTermLogPolicy :
    IsValidSamplingScheme crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem
      0 .logarithmic (fun _ ↦ 1) := by
  refine ⟨rfl, fun k hk ↦ ⟨zero_lt_one, ?_⟩⟩
  have hk1 : k = 1 := by fin_cases k <;> simp at hk ⊢
  subst hk1
  have hlog_inv : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hfloor_lim :
      Tendsto (fun T : ℕ ↦ (Nat.floor (Real.log (T : ℝ)) : ℝ) / Real.log (T : ℝ))
        atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hlog_inv) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with T hT
      have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      have hlt : Real.log (T : ℝ) < (Nat.floor (Real.log (T : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [le_div_iff₀ hlog_pos, sub_mul, one_mul, inv_mul_cancel₀ hlog_pos.ne']; linarith
    · filter_upwards [eventually_ge_atTop 3] with T hT
      have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      rw [div_le_one hlog_pos]; exact Nat.floor_le hlog_pos.le
  filter_upwards [ae_arm_eq_crossTermSched] with ω hω
  refine hfloor_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hpc : infPullCount 1 T ω = Nat.floor (Real.log (T : ℝ)) := by
    rw [infPullCount_def, ← card_crossTermSched_eq_one T hT]
    congr 1; ext s; simp [hω s]
  rw [hpc]

/-! ### 4. Formal Disproofs of Coordinatewise Assumption 1(b) -/

/-- **Disproof of joint Assumption 1(b)** on `crossTermBanditModel`: even though both coordinates
$1$ and $2$ have identically zero score at $\theta_0 = (1, 0, 0)$, perturbing both simultaneously
to $\vartheta_1 = (1, \varepsilon/2, \varepsilon/2)$ changes $\mu_0(\vartheta_1) = 1 +
\varepsilon^2 / 4 \neq 1 = \mu_0(\theta_0)$. -/
theorem not_hasZeroScoreInvariance_crossTermBanditModel :
    ¬ HasZeroScoreInvariance crossTermBanditModel crossTermTheta0 crossTermScore := by
  intro hInv
  obtain ⟨ε, hε_pos, hε⟩ := hInv 0
  let ϑ₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, ε / 2, ε / 2]
  have hnorm : ‖ϑ₁ - crossTermTheta0‖ < ε := by
    have hsq_eq : ‖ϑ₁ - crossTermTheta0‖ ^ 2 = (ε / 2) ^ 2 + (ε / 2) ^ 2 := by
      simp [ϑ₁, crossTermTheta0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hsq : ‖ϑ₁ - crossTermTheta0‖ ^ 2 < ε ^ 2 := by rw [hsq_eq]; nlinarith
    nlinarith [norm_nonneg (ϑ₁ - crossTermTheta0)]
  have hagree : ∀ j : Fin 3,
      (∀ᵐ z ∂armMeasure crossTermBanditModel 0 crossTermTheta0, crossTermScore 0 z j = 0) ∨
        ϑ₁ j = crossTermTheta0 j := fun j ↦ by
    fin_cases j
    · right; simp [ϑ₁, crossTermTheta0]
    · left; exact .of_forall fun z ↦ by simp [crossTermScore]
    · left; exact .of_forall fun z ↦ by simp [crossTermScore]
  have hfeq := hε ϑ₁ (Set.mem_univ _) crossTermTheta0 crossTermTheta0_mem hnorm
    (by simp [hε_pos]) hagree
  have hz1 := congrFun hfeq 1
  dsimp only [crossTermBanditModel, gaussianPDFReal] at hz1
  simp only [NNReal.coe_one, mul_one] at hz1
  have h_pos_c : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have harg_eq := Real.exp_injective (mul_left_cancel₀ h_pos_c.ne' hz1)
  have hmeans : crossTermMean 0 ϑ₁ = 1 + (ε / 2) ^ 2 ∧ crossTermMean 0 crossTermTheta0 = 1 := by
    simp [crossTermMean, ϑ₁, crossTermTheta0, sq]
  rw [hmeans.1, hmeans.2] at harg_eq
  have hsq0 : ((ε / 2) ^ 2) ^ 2 = 0 := by linarith
  have heps0 : (ε / 2) ^ 2 = 0 := sq_eq_zero_iff.mp hsq0
  have heps0' : ε / 2 = 0 := sq_eq_zero_iff.mp heps0
  linarith

/-- **Disproof of optimal-arm masking (`banditlimit_LAN.tex:624`)**: for $h = (0, 1, 1)$ and
$T \ge 3$, $\Lambda^{(T)}_{\theta_0, 0}(a_{0,T}\mathbf{R}_T^{-1} h) \neq
\Lambda^{(T)}_{\theta_0, 0}(a_{0,T}\mathbf{R}_T^{-1} \tilde{h})$ as functions on
$\Omega^{(T)}$. -/
theorem not_optArm_masking_crossTermBanditModel {T : ℕ} (hT : 3 ≤ T) :
    let h : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T (0 : Fin 2)
        (armRate (0 : Fin 2) .logarithmic (0 : Fin 2) T •
          invRateVec crossTermBanditModel crossTermTheta0 crossTermScore (0 : Fin 2)
            .logarithmic T h) ≠
      armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T (0 : Fin 2)
        (armRate (0 : Fin 2) .logarithmic (0 : Fin 2) T •
          invRateVec crossTermBanditModel crossTermTheta0 crossTermScore (0 : Fin 2)
            .logarithmic T
            (optArmMaskedDir crossTermBanditModel crossTermTheta0 crossTermScore
              (0 : Fin 2) h)) := by
  intro h heq
  let ω₀ : Fin T → Fin 2 × ℝ := fun _ ↦ (0, 1)
  have hval := congrFun heq ω₀
  have hmask0 : optArmMaskedDir crossTermBanditModel crossTermTheta0 crossTermScore 0 h = 0 := by
    ext j
    simp only [optArmMaskedDir_def, fisherInfoMatrix_crossTermBanditModel]
    fin_cases j <;> simp [h]
  have hrhs : armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 0
      (armRate (0 : Fin 2) .logarithmic 0 T •
        invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
          (optArmMaskedDir crossTermBanditModel crossTermTheta0 crossTermScore 0 h)) ω₀ = 0 := by
    have hzero : (WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ))) = 0 := rfl
    rw [hmask0]
    simp [armLogLikRatio_def, invRateVec_def, hzero]
  have ha_ne : armRate (0 : Fin 2) .logarithmic 0 T ≠ 0 :=
    (armRate_pos (0 : Fin 2) .logarithmic 0 hT).ne'
  have hinv_vec :
      invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T h =
        WithLp.toLp 2 ![0, (Real.sqrt (Real.log (T : ℝ)))⁻¹,
          (Real.sqrt (Real.log (T : ℝ)))⁻¹] := by
    ext j
    simp only [invRateVec_def, coordRate_def, fisherInfoMatrix_crossTermBanditModel, rateScale_def]
    fin_cases j <;> simp [h]
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hlhs : armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 0
      (armRate (0 : Fin 2) .logarithmic 0 T •
        invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T h) ω₀ =
      (T : ℝ) * (-((Real.log (T : ℝ))⁻¹ ^ 2 / 2)) := by
    simp only [armLogLikRatio_def, ω₀, pathArm_def, pathReward_def, Finset.filter_true,
      smul_smul, inv_mul_cancel₀ ha_ne, one_smul, hinv_vec]
    have hterm : Real.log
        (crossTermBanditModel.f 0
          (crossTermTheta0 + WithLp.toLp 2 ![0, (Real.sqrt (Real.log (T : ℝ)))⁻¹,
            (Real.sqrt (Real.log (T : ℝ)))⁻¹]) 1 /
          crossTermBanditModel.f 0 crossTermTheta0 1) =
        -((Real.log (T : ℝ))⁻¹ ^ 2 / 2) := by
      dsimp only [crossTermBanditModel, gaussianPDFReal]; simp only [NNReal.coe_one, mul_one]
      have h_pos_c : 0 < (√(2 * Real.pi))⁻¹ := by positivity
      rw [mul_div_mul_left _ _ h_pos_c.ne', ← Real.exp_sub, Real.log_exp]
      have hm1 : crossTermMean 0
          (crossTermTheta0 + WithLp.toLp 2 ![0, (Real.sqrt (Real.log (T : ℝ)))⁻¹,
            (Real.sqrt (Real.log (T : ℝ)))⁻¹]) = 1 + (Real.log (T : ℝ))⁻¹ := by
        simp [crossTermMean, crossTermTheta0, ← mul_inv, ← Real.sqrt_mul hlog_pos.le,
          Real.sqrt_mul_self hlog_pos.le]
      have hm0 : crossTermMean 0 crossTermTheta0 = 1 := by simp [crossTermMean, crossTermTheta0]
      rw [hm1, hm0]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlhs, hrhs] at hval
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have : 0 < (Real.log (T : ℝ))⁻¹ ^ 2 / 2 := by positivity
  nlinarith

private noncomputable def crossTermBadDir : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, 1]

private lemma arm0_logLikRatio_crossTerm_eq {T : ℕ} (hT : 3 ≤ T) (ω : Fin T → Fin 2 × ℝ) :
    armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 0
        (armRate (0 : Fin 2) .logarithmic 0 T •
          invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
            crossTermBadDir) ω =
      (Real.log (T : ℝ))⁻¹ *
          (∑ t : Fin T, (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) *
            (pathReward t ω - 1)) -
        (pathPullCount 0 ω : ℝ) * ((Real.log (T : ℝ))⁻¹ ^ 2 / 2) := by
  have ha_ne : armRate (0 : Fin 2) .logarithmic 0 T ≠ 0 :=
    (armRate_pos (0 : Fin 2) .logarithmic 0 hT).ne'
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hinv_vec :
      invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
          crossTermBadDir =
        WithLp.toLp 2 ![0, (Real.sqrt (Real.log (T : ℝ)))⁻¹,
          (Real.sqrt (Real.log (T : ℝ)))⁻¹] := by
    ext j
    simp only [invRateVec_def, coordRate_def, fisherInfoMatrix_crossTermBanditModel, rateScale_def]
    fin_cases j <;> simp [crossTermBadDir]
  have hterm (z : ℝ) : Real.log
      (crossTermBanditModel.f 0
        (crossTermTheta0 + WithLp.toLp 2 ![0, (Real.sqrt (Real.log (T : ℝ)))⁻¹,
          (Real.sqrt (Real.log (T : ℝ)))⁻¹]) z /
        crossTermBanditModel.f 0 crossTermTheta0 z) =
      (Real.log (T : ℝ))⁻¹ * (z - 1) - (Real.log (T : ℝ))⁻¹ ^ 2 / 2 := by
    dsimp only [crossTermBanditModel, gaussianPDFReal]; simp only [NNReal.coe_one, mul_one]
    have h_pos_c : 0 < (√(2 * Real.pi))⁻¹ := by positivity
    rw [mul_div_mul_left _ _ h_pos_c.ne', ← Real.exp_sub, Real.log_exp]
    have hm1 : crossTermMean 0
        (crossTermTheta0 + WithLp.toLp 2 ![0, (Real.sqrt (Real.log (T : ℝ)))⁻¹,
          (Real.sqrt (Real.log (T : ℝ)))⁻¹]) = 1 + (Real.log (T : ℝ))⁻¹ := by
      simp [crossTermMean, crossTermTheta0, ← mul_inv, ← Real.sqrt_mul hlog_pos.le,
        Real.sqrt_mul_self hlog_pos.le]
    have hm0 : crossTermMean 0 crossTermTheta0 = 1 := by simp [crossTermMean, crossTermTheta0]
    rw [hm1, hm0]; ring
  simp only [armLogLikRatio_def, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, hinv_vec, hterm,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, pathPullCount_def,
    Finset.card_filter, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul]
  refine congrArg (· - _) (congrArg ((Real.log (T : ℝ))⁻¹ * ·) ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

private lemma integral_crossTerm_arm0_scoreSum_sq_le (T : ℕ) :
    ∫ ω, (∑ t : Fin T, (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) *
        (pathReward t ω - 1)) ^ 2
      ∂(banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T) ≤
      (T : ℝ) := by
  let P := banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_banditPathMeasure crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem T
  have : IsProbabilityMeasure (armMeasure crossTermBanditModel 0 crossTermTheta0) :=
    isProbabilityMeasure_armMeasure crossTermBanditModel 0 crossTermTheta0_mem
  let X : Fin T → (Fin T → Fin 2 × ℝ) → ℝ := fun t ω ↦
    (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) * (pathReward t ω - 1)
  have hX_meas (t : Fin T) : Measurable (X t) := by
    have hind : Measurable (fun ω : Fin T → Fin 2 × ℝ ↦
        if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) :=
      (stronglyMeasurable_pathPreFiltration_indicator_pathArm t 0).measurable.mono
        (pathPreFiltration_le t) le_rfl
    exact hind.mul ((measurable_snd.comp (measurable_pi_apply t)).sub measurable_const)
  have hsq_meas : Measurable (fun y : ℝ ↦ (y - 1) ^ 2) :=
    (measurable_id.sub measurable_const).pow_const 2
  have hX_sq_int (t : Fin T) : Integrable (fun ω ↦ X t ω ^ 2) P := by
    have heq : (fun ω ↦ X t ω ^ 2) = fun ω ↦
        (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) * (pathReward t ω - 1) ^ 2 := by
      ext ω; dsimp only [X]; split_ifs <;> ring
    rw [heq]
    refine integrable_indicator_pathArm_mul_pathReward crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem t 0 hsq_meas ?_
    rw [armMeasure_crossTermBanditModel, crossTermMean_theta0, ite_eq_left rfl]
    exact ((memLp_id_gaussianReal 2).sub (memLp_const _)).integrable_sq
  have hX_lp (t : Fin T) : MemLp (X t) 2 P :=
    (memLp_two_iff_integrable_sq (hX_meas t).aestronglyMeasurable).mpr (hX_sq_int t)
  have hdiag (t : Fin T) : ∫ ω, X t ω ^ 2 ∂P ≤ 1 := by
    have heq : (fun ω ↦ X t ω ^ 2) = fun ω ↦
        (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) * (pathReward t ω - 1) ^ 2 := by
      ext ω; dsimp only [X]; split_ifs <;> ring
    rw [heq]
    have hg_int : Integrable (fun y : ℝ ↦ (y - 1) ^ 2)
        (armMeasure crossTermBanditModel 0 crossTermTheta0) := by
      rw [armMeasure_crossTermBanditModel, crossTermMean_theta0, ite_eq_left rfl]
      exact ((memLp_id_gaussianReal 2).sub (memLp_const _)).integrable_sq
    have hpull := condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq crossTermBanditModel
      crossTermLogPolicy crossTermTheta0_mem t 0 (g := fun y : ℝ ↦ (y - 1) ^ 2) hsq_meas hg_int
    have hvar1 : ∫ y : ℝ, (y - 1) ^ 2 ∂armMeasure crossTermBanditModel 0 crossTermTheta0 = 1 := by
      rw [armMeasure_crossTermBanditModel, crossTermMean_theta0, ite_eq_left rfl]
      have hv := variance_fun_id_gaussianReal (μ := 1) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
      simpa using hv
    calc ∫ ω, (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) * (pathReward t ω - 1) ^ 2 ∂P
        = ∫ ω, (P[fun ω' ↦ (if pathArm t ω' = (0 : Fin 2) then (1 : ℝ) else 0) *
            (pathReward t ω' - 1) ^ 2 | pathPreFiltration 2 T t]) ω ∂P :=
          (integral_condExp (pathPreFiltration_le t)).symm
      _ = ∫ ω, (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) *
            ∫ y : ℝ, (y - 1) ^ 2 ∂armMeasure crossTermBanditModel 0 crossTermTheta0 ∂P :=
          integral_congr_ae hpull
      _ = ∫ ω, (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) ∂P := by
          simp_rw [hvar1, mul_one]
      _ ≤ ∫ _ : Fin T → Fin 2 × ℝ, (1 : ℝ) ∂P := by
          refine integral_mono
            (integrable_indicator_pathArm_mul_pathReward crossTermBanditModel crossTermLogPolicy
              crossTermTheta0_mem t 0 (g := fun _ ↦ (1 : ℝ)) measurable_const
              (integrable_const 1) |>.congr (.of_forall fun ω ↦ by simp))
            (integrable_const 1) fun ω ↦ by split_ifs <;> norm_num
      _ = 1 := by simp
  have horth_lt {s t : Fin T} (hst : s < t) : ∫ ω, X s ω * X t ω ∂P = 0 := by
    have hXs_sm : StronglyMeasurable[pathPreFiltration 2 T t] (X s) := by
      let g_s : ({i : Fin T // i.1 < t.1} → Fin 2 × ℝ) → ℝ := fun x ↦
        (if (x ⟨s, hst⟩).1 = (0 : Fin 2) then (1 : ℝ) else 0) * ((x ⟨s, hst⟩).2 - 1)
      have hg_s : Measurable g_s :=
        (Measurable.ite ((MeasurableSet.singleton (0 : Fin 2)).preimage
          (measurable_fst.comp (measurable_pi_apply _)))
          measurable_const measurable_const).mul
          ((measurable_snd.comp (measurable_pi_apply _)).sub measurable_const)
      have hfac : X s = g_s ∘ pathPrefix (K := 2) T t.1 := rfl
      rw [hfac]
      exact (hg_s.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)).mono
        (pathFiltration_le_pathPreFiltration t)
    have hXt_int_arm : Integrable (fun y : ℝ ↦ y - 1)
        (armMeasure crossTermBanditModel 0 crossTermTheta0) := by
      rw [armMeasure_crossTermBanditModel, crossTermMean_theta0, ite_eq_left rfl]
      exact (memLp_id_gaussianReal 1).integrable le_rfl |>.sub (integrable_const 1)
    have hXt_cond := condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq crossTermBanditModel
      crossTermLogPolicy crossTermTheta0_mem t 0 (g := fun y : ℝ ↦ y - 1) (by fun_prop) hXt_int_arm
    have hmean0 : ∫ y : ℝ, (y - 1) ∂armMeasure crossTermBanditModel 0 crossTermTheta0 = 0 := by
      rw [armMeasure_crossTermBanditModel, crossTermMean_theta0, ite_eq_left rfl,
        integral_sub (f := fun y : ℝ ↦ y) (g := fun _ : ℝ ↦ (1 : ℝ))
          ((memLp_id_gaussianReal 1).integrable le_rfl) (integrable_const 1),
        integral_id_gaussianReal, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := pathPreFiltration 2 T t)
      hXs_sm ((hX_lp s).integrable_mul (hX_lp t)) ((hX_lp t).integrable one_le_two)
    calc ∫ ω, X s ω * X t ω ∂P
        = ∫ ω, (P[X s * X t | pathPreFiltration 2 T t]) ω ∂P :=
          (integral_condExp (pathPreFiltration_le t)).symm
      _ = ∫ ω, X s ω * (P[X t | pathPreFiltration 2 T t]) ω ∂P :=
          integral_congr_ae hpull
      _ = ∫ ω, (0 : ℝ) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hXt_cond] with ω hω
          change X s ω * (P[fun ω' ↦ (if pathArm t ω' = (0 : Fin 2) then (1 : ℝ) else 0) *
            (pathReward t ω' - 1) | pathPreFiltration 2 T t]) ω = 0
          rw [hω, hmean0, mul_zero, mul_zero]
      _ = 0 := integral_zero _ _
  have horth {s t : Fin T} (hne : s ≠ t) : ∫ ω, X s ω * X t ω ∂P = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact horth_lt hlt
    · simpa only [mul_comm (X s _)] using horth_lt hgt
  have hexpand : (fun ω ↦ (∑ t : Fin T, X t ω) ^ 2) =
      fun ω ↦ ∑ s : Fin T, ∑ t : Fin T, X s ω * X t ω := by
    ext ω; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
  rw [hexpand, integral_finsetSum Finset.univ (f := fun s ω ↦ ∑ t : Fin T, X s ω * X t ω)
    fun s _ ↦ integrable_finsetSum Finset.univ (f := fun t ω ↦ X s ω * X t ω)
      fun t _ ↦ (hX_lp s).integrable_mul (hX_lp t)]
  have hrow (s : Fin T) :
      ∫ ω, (∑ t : Fin T, X s ω * X t ω) ∂P = ∫ ω, X s ω ^ 2 ∂P := by
    rw [integral_finsetSum Finset.univ (f := fun t ω ↦ X s ω * X t ω)
        fun t _ ↦ (hX_lp s).integrable_mul (hX_lp t),
      Finset.sum_eq_single s]
    · simp only [sq]
    · intro t _ hts; exact horth hts.symm
    · intro hs; exact absurd (Finset.mem_univ s) hs
  simp_rw [hrow]
  calc ∑ s : Fin T, ∫ ω, X s ω ^ 2 ∂P
      ≤ ∑ _s : Fin T, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hdiag s
    _ = (T : ℝ) := by simp

private lemma tendsto_crossTerm_arm0_prob_le_neg_two :
    Tendsto (fun T : ℕ ↦
      (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T).real
        {ω | armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 0
          (armRate (0 : Fin 2) .logarithmic 0 T •
            invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
              crossTermBadDir) ω ≤ -2})
      atTop (𝓝 1) := by
  let P := fun T : ℕ ↦
    banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T
  have : ∀ T, IsProbabilityMeasure (P T) := fun T ↦
    isProbabilityMeasure_banditPathMeasure crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem T
  have : IsProbabilityMeasure
      (banditInfiniteMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem) :=
    isProbabilityMeasure_banditInfiniteMeasure crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem
  have hlog2_div : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) ^ 2 / (T : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (𝓝 0) := by simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hlog1_div : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  let m : ℕ → ℝ := fun T ↦ (T : ℝ) - (Nat.floor (Real.log (T : ℝ)) : ℝ)
  have hm_div_T : Tendsto (fun T : ℕ ↦ m T / (T : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hlog1_div) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      have hlog_nn : 0 ≤ Real.log (T : ℝ) :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
      have hfl : (Nat.floor (Real.log (T : ℝ)) : ℝ) ≤ Real.log (T : ℝ) := Nat.floor_le hlog_nn
      rw [le_div_iff₀ hT_pos, sub_mul, one_mul, div_mul_cancel₀ _ hT_pos.ne']
      dsimp only [m]; linarith
    · filter_upwards [eventually_ge_atTop 3] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      rw [div_le_one hT_pos]; dsimp only [m]
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor (Real.log (T : ℝ)))]
  have hcheb_lim : Tendsto (fun T : ℕ ↦
      16 * (Real.log (T : ℝ) ^ 2 / (T : ℝ)) / (m T / (T : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hnum : Tendsto (fun T : ℕ ↦ 16 * (Real.log (T : ℝ) ^ 2 / (T : ℝ))) atTop (𝓝 0) := by
      simpa using hlog2_div.const_mul 16
    have hdiv : Tendsto (fun T : ℕ ↦
        16 * (Real.log (T : ℝ) ^ 2 / (T : ℝ)) / (m T / (T : ℝ)) ^ 2) atTop (𝓝 (0 / 1 ^ 2)) :=
      hnum.div (hm_div_T.pow 2) (by norm_num)
    rwa [zero_div] at hdiv
  have hdrift_lim : Tendsto (fun T : ℕ ↦
      (m T / (T : ℝ)) / (4 * (Real.log (T : ℝ) ^ 2 / (T : ℝ)))) atTop atTop := by
    have hinv_top : Tendsto (fun T : ℕ ↦ (4 * (Real.log (T : ℝ) ^ 2 / (T : ℝ)))⁻¹)
        atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [nhdsWithin]
      refine tendsto_inf.mpr ⟨by simpa using hlog2_div.const_mul 4, tendsto_principal.mpr ?_⟩
      filter_upwards [eventually_ge_atTop 3] with T hT
      have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      exact mul_pos (by norm_num : (0 : ℝ) < 4) (div_pos (pow_pos hlog_pos 2) hT_pos)
    exact Tendsto.pos_mul_atTop (C := 1) zero_lt_one hm_div_T hinv_top
  have hpc0_ae (T : ℕ) (hT : 1 ≤ T) :
      ∀ᵐ ω ∂(P T), pathPullCount 0 ω = T - Nat.floor (Real.log (T : ℝ)) := by
    have hproj : Measurable (fun (ω : ℕ → Fin 2 × ℝ) (t : Fin T) ↦ ω t.1) :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
    have hpc_meas : Measurable (fun ω : Fin T → Fin 2 × ℝ ↦ pathPullCount 0 ω) := by
      have heq : (fun ω : Fin T → Fin 2 × ℝ ↦ pathPullCount 0 ω) =
          fun ω ↦ ∑ t : Fin T, if (ω t).1 = (0 : Fin 2) then (1 : ℕ) else 0 := by
        ext ω; exact Finset.card_filter _ _
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
      exact Measurable.ite ((MeasurableSet.singleton (0 : Fin 2)).preimage
        (measurable_fst.comp (measurable_pi_apply t))) measurable_const measurable_const
    have hset_meas : MeasurableSet
        {ω : Fin T → Fin 2 × ℝ | pathPullCount 0 ω = T - Nat.floor (Real.log (T : ℝ))} :=
      measurableSet_eq_fun hpc_meas measurable_const
    dsimp only [P]
    rw [ae_iff]
    change (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T)
      {ω : Fin T → Fin 2 × ℝ | pathPullCount 0 ω = T - Nat.floor (Real.log (T : ℝ))}ᶜ = 0
    rw [banditPathMeasure_def, Measure.map_apply hproj hset_meas.compl]
    have hsub : (fun (ω : ℕ → Fin 2 × ℝ) (t : Fin T) ↦ ω t.1) ⁻¹'
        {ω | pathPullCount 0 ω = T - Nat.floor (Real.log (T : ℝ))}ᶜ ⊆
        {ω : ℕ → Fin 2 × ℝ | ¬ ∀ n : ℕ, (ω n).1 = crossTermSched n} := by
      intro ω hω hall
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      apply hω; rw [pathPullCount_proj]
      have hsum := sum_infPullCount_eq T ω; rw [Fin.sum_univ_two] at hsum
      have h1 : infPullCount 1 T ω = Nat.floor (Real.log (T : ℝ)) := by
        rw [infPullCount_def, ← card_crossTermSched_eq_one T hT]; congr 1; ext s; simp [hall s]
      omega
    exact measure_mono_null hsub (ae_iff.mp ae_arm_eq_crossTermSched)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hcheb_lim) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3,
      hm_div_T.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hdrift_lim.eventually (eventually_ge_atTop 2)] with T hT hm_half hdrift
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hm_pos : 0 < m T := by have := (lt_div_iff₀ hT_pos).mp hm_half; linarith
    let S : (Fin T → Fin 2 × ℝ) → ℝ := fun ω ↦
      ∑ t : Fin T, (if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) * (pathReward t ω - 1)
    let b : ℝ := m T / (4 * Real.log (T : ℝ))
    have hb_pos : 0 < b := by positivity
    have hS_meas : Measurable S := by
      refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
      have hind : Measurable (fun ω : Fin T → Fin 2 × ℝ ↦
          if pathArm t ω = (0 : Fin 2) then (1 : ℝ) else 0) :=
        (stronglyMeasurable_pathPreFiltration_indicator_pathArm t 0).measurable.mono
          (pathPreFiltration_le t) le_rfl
      exact hind.mul ((measurable_snd.comp (measurable_pi_apply t)).sub measurable_const)
    have hsq_meas : Measurable (fun y : ℝ ↦ (y - 1) ^ 2) :=
      (measurable_id.sub measurable_const).pow_const 2
    have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) (P T) := by
      have : IsProbabilityMeasure (P T) := inferInstance
      have hlp : MemLp S 2 (P T) := by
        classical
        suffices h_ind : ∀ s : Finset (Fin T),
            MemLp (fun ω ↦ ∑ t ∈ s,
              (if pathArm t ω =
                (0 : Fin 2) then (1 : ℝ) else 0) * (pathReward t ω - 1)) 2 (P T) from
          h_ind Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact MemLp.zero
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          refine MemLp.add ?_ ih
          refine (memLp_two_iff_integrable_sq ?_).mpr ?_
          · have hind : Measurable (fun ω : Fin T → Fin 2 × ℝ ↦
                if pathArm a ω = (0 : Fin 2) then (1 : ℝ) else 0) :=
              (stronglyMeasurable_pathPreFiltration_indicator_pathArm a 0).measurable.mono
                (pathPreFiltration_le a) le_rfl
            exact (hind.mul ((measurable_snd.comp (measurable_pi_apply a)).sub
              measurable_const)).aestronglyMeasurable
          · have heq : (fun ω : Fin T → Fin 2 × ℝ ↦
                ((if pathArm a ω = (0 : Fin 2) then (1 : ℝ) else 0) *
                  (pathReward a ω - 1)) ^ 2) =
                fun ω ↦ (if pathArm a ω = (0 : Fin 2) then (1 : ℝ) else 0) *
                  (pathReward a ω - 1) ^ 2 := by
              ext ω; split_ifs <;> ring
            rw [heq]
            refine integrable_indicator_pathArm_mul_pathReward crossTermBanditModel
              crossTermLogPolicy crossTermTheta0_mem a 0 hsq_meas ?_
            rw [armMeasure_crossTermBanditModel, crossTermMean_theta0, ite_eq_left rfl]
            exact ((memLp_id_gaussianReal 2).sub (memLp_const _)).integrable_sq
      exact hlp.integrable_sq
    have hmarkov : (P T).real {ω | b ≤ |S ω|} ≤
        16 * (Real.log (T : ℝ) ^ 2 / (T : ℝ)) / (m T / (T : ℝ)) ^ 2 := by
      have hset : {ω | b ≤ |S ω|} = {ω | b ^ 2 ≤ S ω ^ 2} := by
        ext ω; simp only [Set.mem_ofPred_eq, ← sq_abs (S ω)]
        exact ⟨fun h ↦ pow_le_pow_left₀ hb_pos.le h 2,
          fun h ↦ (sq_le_sq₀ hb_pos.le (abs_nonneg _)).mp h⟩
      rw [hset]
      have hmul := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun _ ↦ sq_nonneg _) hS_sq_int (b ^ 2)
      have hdiv : (P T).real {ω | b ^ 2 ≤ S ω ^ 2} ≤ (T : ℝ) / b ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hb_pos)]
        linarith [integral_crossTerm_arm0_scoreSum_sq_le T]
      have h16 : (4 : ℝ) ^ 2 = 16 := by norm_num
      refine hdiv.trans_eq ?_; dsimp only [b]
      field_simp [hT_pos.ne', hlog_pos.ne', hm_pos.ne']
      linarith
    have hae_sub : {ω | b ≤ |S ω|}ᶜ ≤ᵐ[P T]
        {ω | armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 0
          (armRate (0 : Fin 2) .logarithmic 0 T •
            invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
              crossTermBadDir) ω ≤ -2} := by
      filter_upwards [hpc0_ae T (by omega)] with ω hpc hnot
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hnot ⊢
      rw [arm0_logLikRatio_crossTerm_eq hT ω]
      have hfl_le : Nat.floor (Real.log (T : ℝ)) ≤ T := by
        have h1 : (Nat.floor (Real.log (T : ℝ)) : ℝ) ≤ Real.log (T : ℝ) :=
          Nat.floor_le hlog_pos.le
        have h2 : Real.log (T : ℝ) ≤ (T : ℝ) := Real.log_le_self hT_pos.le
        exact_mod_cast h1.trans h2
      have hpc_cast : (pathPullCount 0 ω : ℝ) = m T := by rw [hpc, Nat.cast_sub hfl_le]
      rw [hpc_cast]
      have hS_lt : S ω < b := (abs_lt.mp hnot).2
      have hterm1 : (Real.log (T : ℝ))⁻¹ * S ω ≤ m T / (4 * Real.log (T : ℝ) ^ 2) := by
        calc (Real.log (T : ℝ))⁻¹ * S ω
            ≤ (Real.log (T : ℝ))⁻¹ * b :=
              mul_le_mul_of_nonneg_left hS_lt.le (inv_nonneg.mpr hlog_pos.le)
          _ = m T / (4 * Real.log (T : ℝ) ^ 2) := by dsimp only [b]; ring
      have hterm2 : m T * ((Real.log (T : ℝ))⁻¹ ^ 2 / 2) =
          2 * (m T / (4 * Real.log (T : ℝ) ^ 2)) := by ring
      have hdrift' : 2 ≤ m T / (4 * Real.log (T : ℝ) ^ 2) := by
        refine hdrift.trans_eq ?_; field_simp [hT_pos.ne', hlog_pos.ne']
      linarith
    have hmeas_b : MeasurableSet {ω | b ≤ |S ω|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hS_meas)
    have hcomp_prob : (P T).real {ω | b ≤ |S ω|}ᶜ = 1 - (P T).real {ω | b ≤ |S ω|} := by
      simp only [Measure.real]
      rw [measure_compl hmeas_b (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _) |>.trans measure_univ.le)
          ENNReal.one_ne_top,
        ENNReal.toReal_one]
    calc 1 - 16 * (Real.log (T : ℝ) ^ 2 / (T : ℝ)) / (m T / (T : ℝ)) ^ 2
        ≤ (P T).real {ω | b ≤ |S ω|}ᶜ := by linarith
      _ ≤ (P T).real {ω | armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2)
            .logarithmic T 0
            (armRate (0 : Fin 2) .logarithmic 0 T •
              invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
                crossTermBadDir) ω ≤ -2} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  · filter_upwards with T
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (measure_mono (Set.subset_univ _) |>.trans measure_univ.le)

private lemma tendsto_crossTerm_arm1_rem_prob_zero :
    Tendsto (fun T : ℕ ↦
      (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T).real
        {ω | 1 / 2 ≤
          |armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
              (armRate (0 : Fin 2) .logarithmic 1 T •
                invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
                  crossTermBadDir) ω -
            (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0
                crossTermScore 0 .logarithmic T ω⟫ -
              (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
                crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
                crossTermBadDir⟫)|})
      atTop (𝓝 0) := by
  have hprop1 := tendsto_measureReal_armLogLikRatio_sub_quad crossTermBanditModel
    crossTermLogPolicy crossTermTheta0_mem isDifferentiableInQuadraticMean_crossTermBanditModel
    0 isValidSamplingScheme_crossTermLogPolicy 1 (u := fun _ ↦ crossTermBadDir)
    ⟨‖crossTermBadDir‖, fun _ ↦ le_rfl⟩ (by norm_num : (0 : ℝ) < 1 / 4)
  have hqv := tendsto_measureReal_armQuadVar_entrywise crossTermBanditModel crossTermLogPolicy
    crossTermTheta0_mem crossTermScore 0 isValidSamplingScheme_crossTermLogPolicy 1 1 1
    (by norm_num : (0 : ℝ) < 1 / 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hprop1.add hqv)
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 3] with T hT
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hs_ne : Real.sqrt (Real.log (T : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
  have harm1_dir :
      armRate (0 : Fin 2) .logarithmic 1 T •
        invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
          crossTermBadDir = crossTermBadDir := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, armRate_def, invRateVec_def, coordRate_def,
      fisherInfoMatrix_crossTermBanditModel, rateScale_def]
    fin_cases j
    · simp [crossTermBadDir]
    · simp [crossTermBadDir, mul_inv_cancel₀ hs_ne]
    · simp [crossTermBadDir, mul_inv_cancel₀ hs_ne]
  have hcs_eq (ω : Fin T → Fin 2 × ℝ) :
      ⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
        .logarithmic T ω⟫ =
        ⟪crossTermBadDir, armCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
          .logarithmic T 1 ω⟫ := by
    simp only [totalCentralSeq_def, armCentralSeq_def, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three, fisherInfoMatrix_crossTermBanditModel]
    simp [crossTermScore, crossTermBadDir]
  have hquad_eq (ω : Fin T → Fin 2 × ℝ) :
      ⟪crossTermBadDir, (armQuadVar crossTermBanditModel crossTermTheta0 crossTermScore 0
        .logarithmic T 1 ω).toEuclideanLin crossTermBadDir⟫ =
        4 * armQuadVar crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T 1 ω
          1 1 := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, armQuadVar_def,
      Matrix.smul_apply, smul_eq_mul, fisherInfoMatrix_crossTermBanditModel]
    simp [crossTermBadDir]; ring
  have hlim_eq :
      ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore
        0 .logarithmic (fun _ ↦ 1)).toEuclideanLin crossTermBadDir⟫ =
        4 * ((1 : ℝ) * fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore
          1 1 1) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      limitFisherInfoMatrix_def, Matrix.of_apply, fisherInfoMatrix_crossTermBanditModel]
    simp [crossTermBadDir]; ring
  have : IsProbabilityMeasure
      (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T) :=
    isProbabilityMeasure_banditPathMeasure crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem T
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  rw [harm1_dir, hcs_eq, hlim_eq] at hω
  by_contra hnot; push Not at hnot
  have hq_diff :
      ⟪crossTermBadDir, (armQuadVar crossTermBanditModel crossTermTheta0 crossTermScore 0
        .logarithmic T 1 ω).toEuclideanLin crossTermBadDir⟫ -
        4 * ((1 : ℝ) * fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore
          1 1 1) =
        4 * (armQuadVar crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T 1 ω
          1 1 - 1 * fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore 1 1 1)
            := by
    rw [hquad_eq]; ring
  have htri := abs_sub
    (armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
      crossTermBadDir ω -
      (⟪crossTermBadDir, armCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
        .logarithmic T 1 ω⟫ -
        (1 / 2 : ℝ) * ⟪crossTermBadDir, (armQuadVar crossTermBanditModel crossTermTheta0
          crossTermScore 0 .logarithmic T 1 ω).toEuclideanLin crossTermBadDir⟫))
    ((1 / 2 : ℝ) * (⟪crossTermBadDir, (armQuadVar crossTermBanditModel crossTermTheta0
      crossTermScore 0 .logarithmic T 1 ω).toEuclideanLin crossTermBadDir⟫ -
      4 * ((1 : ℝ) * fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore
        1 1 1)))
  have h2' : |(1 / 2 : ℝ) * (⟪crossTermBadDir, (armQuadVar crossTermBanditModel crossTermTheta0
      crossTermScore 0 .logarithmic T 1 ω).toEuclideanLin crossTermBadDir⟫ -
      4 * ((1 : ℝ) * fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore
        1 1 1))| < 1 / 4 := by
    rw [hq_diff, ← mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) * 4)]
    linarith [hnot.2]
  have halg : armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
        crossTermBadDir ω -
      (⟪crossTermBadDir, armCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
        .logarithmic T 1 ω⟫ -
        (1 / 2 : ℝ) * (4 * ((1 : ℝ) *
          fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore 1 1 1))) =
      (armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
          crossTermBadDir ω -
        (⟪crossTermBadDir, armCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
          .logarithmic T 1 ω⟫ -
          (1 / 2 : ℝ) * ⟪crossTermBadDir, (armQuadVar crossTermBanditModel crossTermTheta0
            crossTermScore 0 .logarithmic T 1 ω).toEuclideanLin crossTermBadDir⟫)) -
      (1 / 2 : ℝ) * (⟪crossTermBadDir, (armQuadVar crossTermBanditModel crossTermTheta0
        crossTermScore 0 .logarithmic T 1 ω).toEuclideanLin crossTermBadDir⟫ -
        4 * ((1 : ℝ) * fisherInfoMatrix crossTermBanditModel crossTermTheta0 crossTermScore
          1 1 1)) := by
    ring
  rw [halg] at hω; linarith [hnot.1]

/-- **Formal disproof of Proposition 2 Equation (6) (`\label{eqn:LAN}`) under literal
coordinatewise Assumption 1(b)**: on `crossTermBanditModel` with `crossTermLogPolicy` at
$\theta_0 = (1, 0, 0)$ and $h = (0, 1, 1)$, all standing assumptions (including
`HasCoordZeroScoreInvariance`) hold, yet the LAN expansion residual fails to converge to $0$ in
probability (in fact, $|\text{residual}| \ge 1$ with probability $\to 1$). -/
theorem not_lan_expansion_crossTermBanditModel :
    let h : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    ¬ ∀ η > 0, Tendsto (fun T : ℕ ↦
      (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T).real
        {ω | η ≤ |(if hϑ : crossTermTheta0 + invRateVec crossTermBanditModel crossTermTheta0
            crossTermScore 0 .logarithmic T h ∈ crossTermBanditModel.Θ then
              Real.log (((banditPathMeasure crossTermBanditModel crossTermLogPolicy hϑ T).rnDeriv
                (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T)
                ω).toReal)
            else 0) -
          (⟪h, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
              ω⟫ -
            (1 / 2 : ℝ) * ⟪h, (limitFisherInfoMatrix crossTermBanditModel crossTermTheta0
              crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin h⟫)|}) atTop (𝓝 0) := by
  classical
  intro h hLAN
  let P := fun T : ℕ ↦
    banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T
  have : ∀ T, IsProbabilityMeasure (P T) := fun T ↦
    isProbabilityMeasure_banditPathMeasure crossTermBanditModel crossTermLogPolicy
      crossTermTheta0_mem T
  have h1 : Tendsto (fun T : ℕ ↦
      (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T).real
        {ω | 1 ≤ |(if hϑ : crossTermTheta0 + invRateVec crossTermBanditModel crossTermTheta0
            crossTermScore 0 .logarithmic T crossTermBadDir ∈ crossTermBanditModel.Θ then
              Real.log (((banditPathMeasure crossTermBanditModel crossTermLogPolicy hϑ T).rnDeriv
                (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T)
                ω).toReal)
            else 0) -
          (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
              .logarithmic T ω⟫ -
            (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
              crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
              crossTermBadDir⟫)|}) atTop (𝓝 0) :=
    hLAN 1 zero_lt_one
  have hdiff_lim : Tendsto (fun T : ℕ ↦
      (P T).real {ω | armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2)
        .logarithmic T 0
        (armRate (0 : Fin 2) .logarithmic 0 T •
          invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
            crossTermBadDir) ω ≤ -2} -
      (P T).real {ω | 1 / 2 ≤
        |armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
            (armRate (0 : Fin 2) .logarithmic 1 T •
              invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
                crossTermBadDir) ω -
          (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
              .logarithmic T ω⟫ -
            (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
              crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
              crossTermBadDir⟫)|})
      atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_crossTerm_arm0_prob_le_neg_two.sub tendsto_crossTerm_arm1_rem_prob_zero
  have h_ev_le : ∀ᶠ T : ℕ in atTop,
      (P T).real {ω | armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2)
        .logarithmic T 0
        (armRate (0 : Fin 2) .logarithmic 0 T •
          invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
            crossTermBadDir) ω ≤ -2} -
      (P T).real {ω | 1 / 2 ≤
        |armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
            (armRate (0 : Fin 2) .logarithmic 1 T •
              invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
                crossTermBadDir) ω -
          (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
              .logarithmic T ω⟫ -
            (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
              crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
              crossTermBadDir⟫)|} ≤
      (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T).real
        {ω | 1 ≤ |(if hϑ : crossTermTheta0 + invRateVec crossTermBanditModel crossTermTheta0
            crossTermScore 0 .logarithmic T crossTermBadDir ∈ crossTermBanditModel.Θ then
              Real.log (((banditPathMeasure crossTermBanditModel crossTermLogPolicy hϑ T).rnDeriv
                (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T)
                ω).toReal)
            else 0) -
          (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
              .logarithmic T ω⟫ -
            (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
              crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
              crossTermBadDir⟫)|} := by
    filter_upwards [eventually_ge_atTop 3] with T hT
    have hθh : crossTermTheta0 + invRateVec crossTermBanditModel crossTermTheta0
        crossTermScore 0 .logarithmic T crossTermBadDir ∈ crossTermBanditModel.Θ := Set.mem_univ _
    have hdecomp := log_rnDeriv_banditPathMeasure_eq_sum_armLogLikRatio crossTermBanditModel
      crossTermLogPolicy crossTermTheta0_mem crossTermScore 0 .logarithmic hT crossTermBadDir hθh
    let A : Set (Fin T → Fin 2 × ℝ) :=
      {ω | armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 0
        (armRate (0 : Fin 2) .logarithmic 0 T •
          invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
            crossTermBadDir) ω ≤ -2}
    let B : Set (Fin T → Fin 2 × ℝ) :=
      {ω | 1 / 2 ≤
        |armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
            (armRate (0 : Fin 2) .logarithmic 1 T •
              invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
                crossTermBadDir) ω -
          (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
              .logarithmic T ω⟫ -
            (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
              crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
              crossTermBadDir⟫)|}
    let C : Set (Fin T → Fin 2 × ℝ) :=
      {ω | 1 ≤ |(if hϑ : crossTermTheta0 + invRateVec crossTermBanditModel crossTermTheta0
          crossTermScore 0 .logarithmic T crossTermBadDir ∈ crossTermBanditModel.Θ then
            Real.log (((banditPathMeasure crossTermBanditModel crossTermLogPolicy hϑ T).rnDeriv
              (banditPathMeasure crossTermBanditModel crossTermLogPolicy crossTermTheta0_mem T)
              ω).toReal)
          else 0) -
        (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
            .logarithmic T ω⟫ -
          (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
            crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
            crossTermBadDir⟫)|}
    have hsub_ae : A \ B ≤ᵐ[P T] C := by
      filter_upwards [hdecomp] with ω hω ⟨hA, hnotB⟩
      simp only [A, B, C, Set.mem_ofPred_eq, not_le] at hA hnotB ⊢
      rw [dite_eq_left hθh, hω, Fin.sum_univ_two]
      have h1_lt : armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
          (armRate (0 : Fin 2) .logarithmic 1 T •
            invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
              crossTermBadDir) ω -
          (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
              .logarithmic T ω⟫ -
            (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
              crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
              crossTermBadDir⟫) < 1 / 2 :=
        (abs_lt.mp hnotB).2
      have htot_neg :
          armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 0
            (armRate (0 : Fin 2) .logarithmic 0 T •
              invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
                crossTermBadDir) ω +
          armLogLikRatio crossTermBanditModel crossTermTheta0 (0 : Fin 2) .logarithmic T 1
            (armRate (0 : Fin 2) .logarithmic 1 T •
              invRateVec crossTermBanditModel crossTermTheta0 crossTermScore 0 .logarithmic T
                crossTermBadDir) ω -
          (⟪crossTermBadDir, totalCentralSeq crossTermBanditModel crossTermTheta0 crossTermScore 0
              .logarithmic T ω⟫ -
            (1 / 2 : ℝ) * ⟪crossTermBadDir, (limitFisherInfoMatrix crossTermBanditModel
              crossTermTheta0 crossTermScore 0 .logarithmic (fun _ ↦ 1)).toEuclideanLin
              crossTermBadDir⟫) ≤ -(3 / 2) := by
        linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    have hA_le : (P T).real A ≤ (P T).real (A \ B) + (P T).real B := by
      calc (P T).real A
          ≤ (P T).real ((A \ B) ∪ B) :=
            measureReal_mono (fun ω hω ↦ by
              by_cases hb : ω ∈ B
              · exact Or.inr hb
              · exact Or.inl ⟨hω, hb⟩)
        _ ≤ (P T).real (A \ B) + (P T).real B := measureReal_union_le _ _
    have hAB_le_C : (P T).real (A \ B) ≤ (P T).real C :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    change (P T).real A - (P T).real B ≤ (P T).real C
    linarith
  have h1_le_0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hdiff_lim h1 h_ev_le
  linarith

end Papers.arxiv_2512_12192
