module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Ghosh, Dambaru Bhatta, S. M.
   Mallikarjunaiah, "A finite element model for thermomechanical stress-strain fields in
   transversely isotropic strain-limiting materials", arXiv:2510.05704 (v1),
   https://arxiv.org/abs/2510.05704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05704.MechanicalBVP

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong-Form Coupled Strain-Limiting Thermoelastic PDE System (`eq:th1`–`eq:th4`)

Formalizes Sections 4.1–4.2 of Ghosh, Bhatta, and Mallikarjunaiah (`arXiv:2510.05704v1`) over
`Sym2Mat` and `EuclideanSpace ℝ (Fin 2)` using standard Lean axioms:

- **Differential operators**: `classicalGrad`, `classicalDivVec`, `classicalDivMatrix`, and
  `classicalDivSym2Mat`.
- **Coupled stress decomposition (`eq:ts2_revised`, `eq:th2_revised`, `eq:th2`)**:
  `classicalDivSym2Mat_sub_smul_symEye` and `neg_classicalDivSym2Mat_totalThermoStress_iff`.
- **Sequential strong-form BVPs (`eq:th1`–`eq:th4`)**: `IsStrongThermalProblem`,
  `IsStrongThermoMechanicalProblem`, consistency witnesses, and nontrivial unit-disk witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05704

open Matrix TopologicalSpace
open scoped InnerProductSpace

/-- Classical gradient $\nabla\theta(x) \in \mathbb{R}^2$ of a scalar field. -/
def classicalGrad (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ fderiv ℝ θ x (EuclideanSpace.single i 1))

theorem classicalGrad_def (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    classicalGrad θ x =
      WithLp.toLp 2 (fun i : Fin 2 ↦ fderiv ℝ θ x (EuclideanSpace.single i 1)) := by rfl

@[simp] theorem classicalGrad_apply (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    classicalGrad θ x i = fderiv ℝ θ x (EuclideanSpace.single i 1) := by rfl

@[simp] theorem classicalGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    classicalGrad (fun _ ↦ c) x = 0 := by
  ext i; simp [classicalGrad_apply]

/-- Classical divergence $\nabla \cdot \mathbf{v}(x) = \sum_{i=0}^1 \partial_i v_i(x)$ of a
planar vector field. -/
def classicalDivVec (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ v x (EuclideanSpace.single i 1) i

theorem classicalDivVec_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    classicalDivVec v x = ∑ i : Fin 2, fderiv ℝ v x (EuclideanSpace.single i 1) i := by rfl

theorem classicalDivVec_smul_const {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (k : ℝ) (hv : DifferentiableAt ℝ v x) :
    classicalDivVec (fun y ↦ k • v y) x = k * classicalDivVec v x := by
  rw [classicalDivVec_def, classicalDivVec_def, Finset.mul_sum]
  have hf : (fun y ↦ k • v y) = k • v := rfl
  rw [hf, fderiv_const_smul hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]

/-- Classical row-wise divergence $(\nabla \cdot \mathbf{S}(x))_i = \sum_{j=0}^1 \partial_j
S_{ij}(x)$ of a matrix-valued field. -/
def classicalDivMatrix (S : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ j : Fin 2, fderiv ℝ (fun y ↦ S y i j) x
    (EuclideanSpace.single j 1))

/-- Classical divergence $\nabla \cdot \boldsymbol{\sigma}(x)$ of a symmetric tensor field. -/
def classicalDivSym2Mat (S : EuclideanSpace ℝ (Fin 2) → Sym2Mat)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  classicalDivMatrix (fun y ↦ (S y : Matrix (Fin 2) (Fin 2) ℝ)) x

@[simp] theorem classicalDivSym2Mat_apply (S : EuclideanSpace ℝ (Fin 2) → Sym2Mat)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    classicalDivSym2Mat S x i =
      ∑ j : Fin 2, fderiv ℝ (fun y ↦ (S y : Matrix (Fin 2) (Fin 2) ℝ) i j) x
        (EuclideanSpace.single j 1) := by rfl

@[simp] theorem classicalDivSym2Mat_zero (x : EuclideanSpace ℝ (Fin 2)) :
    classicalDivSym2Mat (fun _ ↦ (0 : Sym2Mat)) x = 0 := by
  ext i; simp [classicalDivSym2Mat_apply]

/-- Divergence decomposition linking `eq:ts2_revised` and `eq:th2_revised` to `eq:th2`:
$-\nabla\cdot(\boldsymbol{\sigma} - \alpha\theta\mathbf{I}) =
-\nabla\cdot\boldsymbol{\sigma} + \alpha\nabla\theta$. -/
theorem classicalDivSym2Mat_sub_smul_symEye
    {S : EuclideanSpace ℝ (Fin 2) → Sym2Mat} {θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (α : ℝ)
    (hS : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ (S y : Matrix (Fin 2) (Fin 2) ℝ) i j) x)
    (hθ : DifferentiableAt ℝ θ x) :
    classicalDivSym2Mat (fun y ↦ S y - (α * θ y) • symEye) x =
      classicalDivSym2Mat S x - α • classicalGrad θ x := by
  ext i
  simp only [classicalDivSym2Mat_apply, Submodule.coe_sub, Matrix.sub_apply, SetLike.val_smul,
    Matrix.smul_apply, coe_symEye, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply,
    classicalGrad_apply]
  have hterm (j : Fin 2) :
      fderiv ℝ (fun y ↦ (S y : Matrix (Fin 2) (Fin 2) ℝ) i j -
        α * θ y * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ (S y : Matrix (Fin 2) (Fin 2) ℝ) i j) x (EuclideanSpace.single j 1) -
          (α * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) *
            fderiv ℝ θ x (EuclideanSpace.single j 1) := by
    let c : ℝ := α * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    have hs : (fun y ↦ (S y : Matrix (Fin 2) (Fin 2) ℝ) i j -
        α * θ y * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) =
        (fun y ↦ (S y : Matrix (Fin 2) (Fin 2) ℝ) i j) - c • θ := by
      ext y; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]; ring
    rw [hs, fderiv_sub (hS i j) (hθ.const_smul c), fderiv_const_smul hθ,
      sub_apply, smul_apply, smul_eq_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  fin_cases i <;> simp [Fin.sum_univ_two, Matrix.one_apply]

/-- Equivalence between total-stress equilibrium `eq:th2_revised` and thermal-body-force
equilibrium `eq:th2`. -/
theorem neg_classicalDivSym2Mat_totalThermoStress_iff
    {a b μ lam γ αT : ℝ} {m : EuclideanSpace ℝ (Fin 2)}
    {ε : EuclideanSpace ℝ (Fin 2) → Sym2Mat} {θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hσ : ∀ i j : Fin 2, DifferentiableAt ℝ
      (fun y ↦ (stressInverse a b μ lam γ m (ε y) : Matrix (Fin 2) (Fin 2) ℝ) i j) x)
    (hθ : DifferentiableAt ℝ θ x) :
    -classicalDivSym2Mat (fun y ↦ totalThermoStress a b μ lam γ αT m (ε y) (θ y)) x = 0 ↔
      -classicalDivSym2Mat (fun y ↦ stressInverse a b μ lam γ m (ε y)) x +
        thermalBulkCoeff αT lam μ • classicalGrad θ x = 0 := by
  have heq : (fun y ↦ totalThermoStress a b μ lam γ αT m (ε y) (θ y)) =
      fun y ↦ stressInverse a b μ lam γ m (ε y) - (thermalBulkCoeff αT lam μ * θ y) • symEye :=
    funext fun y ↦ totalThermoStress_def a b μ lam γ αT m (ε y) (θ y)
  rw [heq, classicalDivSym2Mat_sub_smul_symEye (thermalBulkCoeff αT lam μ) hσ hθ,
    neg_sub, sub_eq_add_neg, add_comm]

/-- Strong-form Step 1 steady-state heat conduction boundary value problem (`eq:th1`, `eq:th3`):
$k > 0$, classical differentiability of $\theta$ and $k\nabla\theta$ in $\Omega$, boundary
continuity/differentiability, $-\nabla \cdot (k\nabla\theta) = Q$ in $\Omega$,
$\theta = \theta_I$ on $\Gamma_D^\theta$, and $\boldsymbol{n} \cdot (k\nabla\theta) = q_0$ on
$\Gamma_N^\theta$. -/
def IsStrongThermalProblem (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ΓDθ ΓNθ : Set (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (Q θI q0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < k ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ θ x) ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ k • classicalGrad θ y) x) ∧
    (∀ x ∈ ΓDθ, ContinuousWithinAt θ (Ω : Set (EuclideanSpace ℝ (Fin 2))) x) ∧
    (∀ x ∈ ΓNθ, DifferentiableAt ℝ θ x) ∧
    (∀ x ∈ Ω, -classicalDivVec (fun y ↦ k • classicalGrad θ y) x = Q x) ∧
    (∀ x ∈ ΓDθ, θ x = θI x) ∧
    (∀ x ∈ ΓNθ, ⟪n x, k • classicalGrad θ x⟫_ℝ = q0 x)

/-- Strong-form Step 2 quasi-linear strain-limiting thermo-mechanical BVP (`eq:th4`):
positive constitutive parameters with SPD $\mathbb{E}$ and unit fiber $\mathbf{m}$, classical
differentiability of $\mathbf{u}$ and $\boldsymbol{\sigma}(\boldsymbol{\epsilon}(\mathbf{u}))$,
sub-critical strain bound $b\|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}(\mathbf{u})]\| < 1$ on
$\Omega \cup \Gamma_N$, $-\nabla \cdot \boldsymbol{\sigma}(\boldsymbol{\epsilon}(\mathbf{u})) =
\mathbf{f}$ in $\Omega$, $\mathbf{u} = \mathbf{u}_I$ on $\Gamma_D$, and
$\boldsymbol{\sigma}\mathbf{n} = \mathbf{t}_0$ on $\Gamma_N$. -/
def IsStrongThermoMechanicalProblem (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (a b lam μ γ : ℝ)
    (m : EuclideanSpace ℝ (Fin 2))
    (f t0 uI u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (0 < a ∧ 0 ≤ b ∧ IsElasticitySPD μ lam γ ∧ ‖m‖ = 1) ∧
  (∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
  (∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦
    stressInverse a b μ lam γ m (infinitesimalStrainTensor (fderivMatrix u y))) x) ∧
  (∀ x ∈ ΓD, ContinuousWithinAt u (Ω : Set (EuclideanSpace ℝ (Fin 2))) x) ∧
  (∀ x ∈ ΓN, DifferentiableAt ℝ u x) ∧
  (∀ x ∈ Ω,
    b * ‖elasticitySqrt μ lam γ m (infinitesimalStrainTensor (fderivMatrix u x))‖ < 1) ∧
  (∀ x ∈ ΓN,
    b * ‖elasticitySqrt μ lam γ m (infinitesimalStrainTensor (fderivMatrix u x))‖ < 1) ∧
  (∀ x ∈ Ω, -classicalDivSym2Mat (fun y ↦
      stressInverse a b μ lam γ m (infinitesimalStrainTensor (fderivMatrix u y))) x = f x) ∧
  (∀ x ∈ ΓD, u x = uI x) ∧
  (∀ x ∈ ΓN, WithLp.toLp 2 (Matrix.mulVec (stressInverse a b μ lam γ m
      (infinitesimalStrainTensor (fderivMatrix u x)) : Matrix (Fin 2) (Fin 2) ℝ)
      (n x).ofLp) = t0 x)

/-- Consistency witness: a uniform constant temperature field $\theta \equiv \theta_0$ with
$k > 0$ solves the homogeneous strong thermal BVP (`Q = 0`, `q₀ = 0`, `θ_I = θ₀`). -/
theorem isStrongThermalProblem_const (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ΓDθ ΓNθ : Set (EuclideanSpace ℝ (Fin 2))) (k θ₀ : ℝ) (hk : 0 < k)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsStrongThermalProblem Ω ΓDθ ΓNθ k 0 (fun _ ↦ θ₀) 0 n (fun _ ↦ θ₀) := by
  have hflux : (fun y ↦ k • classicalGrad (fun _ : EuclideanSpace ℝ (Fin 2) ↦ θ₀) y) =
      fun _ ↦ 0 := funext fun y ↦ by simp
  refine ⟨hk, fun _ _ ↦ differentiableAt_const θ₀, fun _ _ ↦ ?_,
    fun _ _ ↦ continuousWithinAt_const, fun _ _ ↦ differentiableAt_const θ₀,
    fun x _ ↦ ?_, fun _ _ ↦ rfl, fun x _ ↦ ?_⟩
  · rw [hflux]; exact differentiableAt_const 0
  · simp [classicalDivVec_def]
  · simp

/-- Consistency witness: zero displacement `u = 0` with valid constitutive parameters solves
`IsStrongThermoMechanicalProblem` under zero body force (`f = 0`) and zero boundary data (`u_I = 0`,
`t₀ = 0`). -/
theorem isStrongThermoMechanicalProblem_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (a b lam μ γ : ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) (hm : ‖m‖ = 1)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsStrongThermoMechanicalProblem Ω ΓD ΓN a b lam μ γ m 0 0 0 0 n := by
  have hε0 (y : EuclideanSpace ℝ (Fin 2)) :
      infinitesimalStrainTensor (fderivMatrix (0 : EuclideanSpace ℝ (Fin 2) → _) y) = 0 := by
    ext i j; simp [coe_infinitesimalStrainTensor, fderivMatrix_apply]
  have hs0 : (fun y ↦ stressInverse a b μ lam γ m
      (infinitesimalStrainTensor (fderivMatrix (0 : EuclideanSpace ℝ (Fin 2) → _) y))) =
      fun _ ↦ (0 : Sym2Mat) := funext fun y ↦ by rw [hε0, stressInverse_zero]
  refine ⟨⟨ha, hb, hSPD, hm⟩, fun _ _ ↦ differentiableAt_const 0, fun _ _ ↦ ?_,
    fun _ _ ↦ continuousWithinAt_const, fun _ _ ↦ differentiableAt_const 0,
    fun x _ ↦ by simp [hε0], fun x _ ↦ by simp [hε0], fun x _ ↦ ?_,
    fun _ _ ↦ rfl, fun x _ ↦ ?_⟩
  · rw [hs0]; exact differentiableAt_const 0
  · rw [hs0, classicalDivSym2Mat_zero, neg_zero]; rfl
  · simp [hε0, stressInverse_zero]

/-- Nontrivial strong thermal BVP witness on the unit disk $\Omega = B(0, 1)$ with
$\theta(x) = \|x\|^2$, $k = 1$, $Q = -4$, $\theta_I = 1$ on the upper semicircle $\Gamma_D^\theta$,
and $q_0 = 2$ on the lower semicircle $\Gamma_N^\theta$. -/
theorem exists_nontrivial_strongThermalProblem_unitDisk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΓDθ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ frontier (Ω : Set _) | 0 ≤ x 1}
    let ΓNθ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ frontier (Ω : Set _) | x 1 < 0}
    let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -(4 : ℝ)
    let θI : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let q0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    IsStrongThermalProblem Ω ΓDθ ΓNθ 1 Q θI q0 n θ ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      ΓDθ.Nonempty ∧
      ΓNθ.Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      θ 0 ≠ θ !₂[1 / 2, 0] ∧
      (∀ x, Q x ≠ 0) ∧
      (∀ x, θI x ≠ 0) ∧
      (∀ x, q0 x ≠ 0) := by
  intro Ω ΓDθ ΓNθ n θ Q θI q0
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hθ_diff : Differentiable ℝ θ := differentiable_id.norm_sq ℝ
  have hgrad : (fun y ↦ (1 : ℝ) • classicalGrad θ y) = L := by
    ext y i
    simp only [θ, one_smul, classicalGrad_apply, fderiv_norm_sq_apply, smul_apply,
      innerSL_apply_apply, L, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul, nsmul_eq_mul]
    norm_num
  have hfr : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖x‖ = 1 := by
    intro x hx
    change x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) at hx
    rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    exact hx
  have hdiv : ∀ x, -classicalDivVec (fun y ↦ (1 : ℝ) • classicalGrad θ y) x = Q x := by
    intro x
    rw [hgrad, classicalDivVec_def]
    dsimp only [L]
    simp only [ContinuousLinearMap.fderiv, smul_apply, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, EuclideanSpace.single]
    norm_num [Q]
  have hnorm_e0 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [Real.norm_eq_abs]
  have hnorm_em1 : ‖(!₂[0, -1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [Real.norm_eq_abs]
  have hnorm_half : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
    have hsq : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [Real.norm_eq_abs]
    nlinarith [norm_nonneg (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_ball_self one_pos
  have hhalf_mem : (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by
    change (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1
    rwa [Metric.mem_ball, dist_zero_right]
  refine ⟨⟨one_pos, fun x _ ↦ hθ_diff x, fun x _ ↦ hgrad ▸ L.differentiableAt,
      fun x _ ↦ (hθ_diff x).continuousAt.continuousWithinAt, fun x _ ↦ hθ_diff x,
      fun x _ ↦ hdiv x, fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    ⟨0, h0_mem⟩, ⟨!₂[1, 0], ?_⟩, ⟨!₂[0, -1], ?_⟩, h0_mem, hhalf_mem, ?_,
    fun _ ↦ by norm_num [Q], fun _ ↦ by norm_num [θI], fun _ ↦ by norm_num [q0]⟩
  · simp [θ, θI, hfr x hx.1]
  · have hq : (1 : ℝ) • classicalGrad θ x = L x := congrFun hgrad x
    rw [hq]
    have hnx : ‖x‖ = 1 := hfr x hx.1
    simp only [n, L, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hnx]
    norm_num [q0]
  · refine ⟨?_, by norm_num⟩
    change (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ frontier (Metric.ball 0 1)
    rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
    exact hnorm_e0
  · refine ⟨?_, by norm_num⟩
    change (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) ∈ frontier (Metric.ball 0 1)
    rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
    exact hnorm_em1
  · intro heq
    have hsq0 : θ 0 = 0 := by simp [θ]
    have hsq1 : θ !₂[1 / 2, 0] = 1 / 4 := by
      dsimp [θ]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [Real.norm_eq_abs]
    linarith [hsq0 ▸ hsq1 ▸ heq]

private def nlDisp (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 8 : ℝ) * y 0 ^ 2) • !₂[1, 0]

private theorem nlDisp_hasFDerivAt (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt nlDisp
      ((((1 / 4 : ℝ) * y 0) • EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight !₂[1, 0]) y := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hp : HasFDerivAt (fun z ↦ (1 / 8 : ℝ) * p₀ z ^ 2) (((1 / 4 : ℝ) * y 0) • p₀) y := by
    refine ((p₀.hasFDerivAt (x := y)).pow 2 |>.const_mul (1 / 8 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, p₀, PiLp.proj_apply]
    ring
  exact hp.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))

private theorem nlDisp_fderivMatrix_apply (y : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    fderivMatrix nlDisp y i j = if i = 0 ∧ j = 0 then (1 / 4 : ℝ) * y 0 else 0 := by
  rw [fderivMatrix_apply, (nlDisp_hasFDerivAt y).fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]

private theorem nlDisp_strain (y : EuclideanSpace ℝ (Fin 2)) :
    infinitesimalStrainTensor (fderivMatrix nlDisp y) =
      ((1 / 4 : ℝ) * y 0) • tiBasis1 !₂[1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [SetLike.val_smul, Matrix.smul_apply, coe_infinitesimalStrainTensor,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, nlDisp_fderivMatrix_apply,
      tiBasis1_def, coe_structTensor_apply] <;>
    norm_num
  ring

private theorem norm_e0_vec : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [Real.norm_eq_abs]

private theorem spd_ones : IsElasticitySPD 1 1 1 :=
  (isElasticitySPD_def 1 1 1).mpr ⟨one_pos, by norm_num, by norm_num⟩

private theorem nlDisp_elasticityOp (y : EuclideanSpace ℝ (Fin 2)) :
    elasticityOp 1 1 1 !₂[1, 0] (infinitesimalStrainTensor (fderivMatrix nlDisp y)) =
      y 0 • (tiBasis1 !₂[1, 0] + (1 / 4 : ℝ) • tiBasis2 !₂[1, 0]) := by
  rw [nlDisp_strain, map_smul, elasticityOp_tiBasis1 1 1 1 norm_e0_vec]
  norm_num
  module

private theorem nlDisp_weighted_strain_sq (y : EuclideanSpace ℝ (Fin 2)) :
    ((1 / 4 : ℝ) * ‖elasticitySqrt 1 1 1 !₂[1, 0]
        (infinitesimalStrainTensor (fderivMatrix nlDisp y))‖) ^ 2 = y 0 ^ 2 / 64 := by
  rw [mul_pow, norm_elasticitySqrt_sq spd_ones norm_e0_vec, nlDisp_elasticityOp, nlDisp_strain,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, real_inner_smul_left,
    inner_tiBasis1_tiBasis1 norm_e0_vec, inner_tiBasis2_tiBasis1]
  ring

private noncomputable def nlStressScalar (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - y 0 ^ 2 / 64) ^ (-(1 / 2 : ℝ)) * y 0

private theorem nlDisp_stressInverse (y : EuclideanSpace ℝ (Fin 2)) :
    stressInverse 2 (1 / 4) 1 1 1 !₂[1, 0]
        (infinitesimalStrainTensor (fderivMatrix nlDisp y)) =
      nlStressScalar y • (tiBasis1 !₂[1, 0] + (1 / 4 : ℝ) • tiBasis2 !₂[1, 0]) := by
  have hsq : ((1 / 4 : ℝ) * ‖elasticitySqrt 1 1 1 !₂[1, 0]
      (infinitesimalStrainTensor (fderivMatrix nlDisp y))‖) ^ (2 : ℝ) = y 0 ^ 2 / 64 := by
    rw [Real.rpow_two, nlDisp_weighted_strain_sq]
  rw [stressInverse_def, hsq, nlDisp_elasticityOp, smul_smul, nlStressScalar]

private theorem nlStressScalar_hasFDerivAt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 0 < 1 - x 0 ^ 2 / 64) :
    HasFDerivAt nlStressScalar
      (((1 - x 0 ^ 2 / 64) ^ (-(3 / 2 : ℝ))) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 - p₀ y ^ 2 / 64
  have hq : HasFDerivAt q ((-((1 / 32 : ℝ) * x 0)) • p₀) x := by
    have hq_eq : q = fun y ↦ 1 - (1 / 64 : ℝ) * p₀ y ^ 2 := by
      ext y; simp only [q, p₀]; ring
    rw [hq_eq]
    refine (((p₀.hasFDerivAt (x := x)).pow 2).const_mul (1 / 64 : ℝ) |>.const_sub 1).congr_fderiv
      ?_
    ext v
    simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, p₀,
      PiLp.proj_apply]
    ring
  have hrpow : HasFDerivAt (fun y ↦ q y ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ) * q x ^ (-(1 / 2 : ℝ) - 1)) • ((-((1 / 32 : ℝ) * x 0)) • p₀)) x :=
    hq.rpow_const (Or.inl hx.ne')
  have hmul : HasFDerivAt (fun y ↦ q y ^ (-(1 / 2 : ℝ)) * p₀ y)
      ((q x ^ (-(1 / 2 : ℝ))) • p₀ +
        (p₀ x) • ((-(1 / 2 : ℝ) * q x ^ (-(1 / 2 : ℝ) - 1)) •
          ((-((1 / 32 : ℝ) * x 0)) • p₀))) x :=
    hrpow.mul (p₀.hasFDerivAt (x := x))
  have hnl : nlStressScalar = fun y ↦ q y ^ (-(1 / 2 : ℝ)) * p₀ y := rfl
  rw [hnl]
  refine hmul.congr_fderiv ?_
  ext v
  have hq_eq : q x = 1 - x 0 ^ 2 / 64 := rfl
  have hadd : q x ^ (-(1 / 2 : ℝ)) = q x * q x ^ (-(3 / 2 : ℝ)) := by
    calc q x ^ (-(1 / 2 : ℝ))
        = q x ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by norm_num
      _ = q x ^ (1 : ℝ) * q x ^ (-(3 / 2 : ℝ)) := Real.rpow_add hx 1 (-(3 / 2 : ℝ))
      _ = q x * q x ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  simp only [add_apply, smul_apply, smul_eq_mul, p₀, PiLp.proj_apply]
  rw [hexp, hadd, hq_eq]
  ring

private theorem nlDisp_subcritical_of_norm_le_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    0 < 1 - x 0 ^ 2 / 64 ∧ (1 / 4 : ℝ) * ‖elasticitySqrt 1 1 1 !₂[1, 0]
      (infinitesimalStrainTensor (fderivMatrix nlDisp x))‖ < 1 := by
  have hx0sq : x 0 ^ 2 ≤ 1 := by
    have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hle : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    linarith [sq_nonneg (x 1)]
  have hsq : ((1 / 4 : ℝ) * ‖elasticitySqrt 1 1 1 !₂[1, 0]
      (infinitesimalStrainTensor (fderivMatrix nlDisp x))‖) ^ 2 = x 0 ^ 2 / 64 :=
    nlDisp_weighted_strain_sq x
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- Nontrivial, non-affine, genuinely nonlinear, transversely isotropic strong thermo-mechanical
BVP witness on the unit disk $\Omega = B(0, 1)$ with $a = 2$, $b = 1/4$, $\lambda = \mu = \gamma =
1$, fiber $\mathbf{m} = (1, 0)^T$, quadratic displacement $\mathbf{u}(y) = \frac{1}{8} y_0^2
(1, 0)^T$, and closed-form body force $\mathbf{f}(x) = (-(1 - x_0^2/64)^{-3/2}, 0)^T$. -/
theorem exists_nontrivial_strongThermoMechanicalProblem_unitDisk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΓD : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ frontier (Ω : Set _) | 0 ≤ x 1}
    let ΓN : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ frontier (Ω : Set _) | x 1 < 0}
    let m : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ ((1 / 8 : ℝ) * y 0 ^ 2) • !₂[1, 0]
    let uI : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ ((1 / 8 : ℝ) * y 0 ^ 2) • !₂[1, 0]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[-((1 - x 0 ^ 2 / 64) ^ (-(3 / 2 : ℝ))), 0]
    let t0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[(1 - x 0 ^ 2 / 64) ^ (-(1 / 2 : ℝ)) * x 0 ^ 2,
        (1 / 4 : ℝ) * (1 - x 0 ^ 2 / 64) ^ (-(1 / 2 : ℝ)) * x 0 * x 1]
    IsStrongThermoMechanicalProblem Ω ΓD ΓN 2 (1 / 4) 1 1 1 m f t0 uI u n ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ ΓD ∧
      (!₂[1 / 2, -(√3 / 2)] : EuclideanSpace ℝ (Fin 2)) ∈ ΓN ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      (∀ x ∈ Ω, f x ≠ 0) ∧
      u !₂[1, 0] ≠ 0 ∧
      t0 !₂[1 / 2, -(√3 / 2)] ≠ 0 ∧
      fderivMatrix u 0 ≠ fderivMatrix u !₂[1 / 2, 0] := by
  intro Ω ΓD ΓN m n u uI f t0
  let T : Sym2Mat := tiBasis1 !₂[1, 0] + (1 / 4 : ℝ) • tiBasis2 !₂[1, 0]
  have hu_eq : u = nlDisp := rfl
  have hs_eq : (fun y ↦ stressInverse 2 (1 / 4) 1 1 1 m
      (infinitesimalStrainTensor (fderivMatrix u y))) = fun y ↦ nlStressScalar y • T :=
    funext nlDisp_stressInverse
  have hT_coe : ∀ i j : Fin 2, (T : Matrix (Fin 2) (Fin 2) ℝ) i j =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 / 4 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [T, tiBasis1_def, tiBasis2_def]
  have hΩ_norm : ∀ x ∈ Ω, ‖x‖ ≤ 1 := by
    intro x hx
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 at hx
    simpa [dist_zero_right] using (Metric.mem_ball.mp hx).le
  have hfr_norm : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖x‖ = 1 := by
    intro x hx
    change x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) at hx
    rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    exact hx
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_ball_self one_pos
  have hhalf_mem : (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by
    have hsq : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [Real.norm_eq_abs]
    change (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))]
  have hpD_mem : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ ΓD := by
    refine ⟨?_, by norm_num⟩
    change (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ frontier (Metric.ball 0 1)
    rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
    exact norm_e0_vec
  have hpN_mem : (!₂[1 / 2, -(√3 / 2)] : EuclideanSpace ℝ (Fin 2)) ∈ ΓN := by
    refine ⟨?_, ?_⟩
    · change (!₂[1 / 2, -(√3 / 2)] : EuclideanSpace ℝ (Fin 2)) ∈ frontier (Metric.ball 0 1)
      rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right,
        ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, neg_sq, div_pow]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  refine ⟨⟨⟨by norm_num, by norm_num, spd_ones, norm_e0_vec⟩,
      fun x _ ↦ (nlDisp_hasFDerivAt x).differentiableAt,
      fun x hx ↦ ?_,
      fun x _ ↦ (nlDisp_hasFDerivAt x).differentiableAt.continuousAt.continuousWithinAt,
      fun x _ ↦ (nlDisp_hasFDerivAt x).differentiableAt,
      fun x hx ↦ (nlDisp_subcritical_of_norm_le_one (hΩ_norm x hx)).2,
      fun x hx ↦ (nlDisp_subcritical_of_norm_le_one (hfr_norm x hx.1).le).2,
      fun x hx ↦ ?_,
      fun _ _ ↦ rfl,
      fun x _ ↦ ?_⟩,
    ⟨0, h0_mem⟩, hpD_mem, hpN_mem, h0_mem, hhalf_mem, ?_, ?_, ?_, ?_⟩
  · rw [hs_eq]
    have hpos := (nlDisp_subcritical_of_norm_le_one (hΩ_norm x hx)).1
    exact ((nlStressScalar_hasFDerivAt hpos).smul_const T).differentiableAt
  · rw [hs_eq]
    have hpos := (nlDisp_subcritical_of_norm_le_one (hΩ_norm x hx)).1
    have hder := nlStressScalar_hasFDerivAt hpos
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, classicalDivSym2Mat_apply,
      Fin.sum_univ_two, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, PiLp.neg_apply]
    · have h00 : (fun y ↦ nlStressScalar y * (T : Matrix (Fin 2) (Fin 2) ℝ) 0 0) =
          nlStressScalar := funext fun y ↦ by simp [hT_coe 0 0]
      have h01 : (fun y ↦ nlStressScalar y * (T : Matrix (Fin 2) (Fin 2) ℝ) 0 1) =
          fun _ ↦ 0 := funext fun y ↦ by simp [hT_coe 0 1]
      rw [h00, h01, hder.fderiv]
      simp [f, EuclideanSpace.single]
    · have h10 : (fun y ↦ nlStressScalar y * (T : Matrix (Fin 2) (Fin 2) ℝ) 1 0) =
          fun _ ↦ 0 := funext fun y ↦ by simp [hT_coe 1 0]
      have h11 : (fun y ↦ nlStressScalar y * (T : Matrix (Fin 2) (Fin 2) ℝ) 1 1) =
          fun y ↦ (1 / 4 : ℝ) * nlStressScalar y := funext fun y ↦ by simp [hT_coe 1 1]; ring
      rw [h10, h11, (hder.const_mul (1 / 4 : ℝ)).fderiv]
      simp [f, EuclideanSpace.single]
  · dsimp only [m]
    rw [hu_eq, nlDisp_stressInverse]
    change WithLp.toLp 2 (Matrix.mulVec (nlStressScalar x • T : Matrix (Fin 2) (Fin 2) ℝ)
      (n x).ofLp) = t0 x
    have hT00 : (T : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp [hT_coe]
    have hT01 : (T : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp [hT_coe]
    have hT10 : (T : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp [hT_coe]
    have hT11 : (T : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 / 4 := by simp [hT_coe]
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, hT00, hT01, hT10, hT11, t0, n,
      nlStressScalar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  · intro x hx hfx
    have hpos := (nlDisp_subcritical_of_norm_le_one (hΩ_norm x hx)).1
    have hpow : 0 < (1 - x 0 ^ 2 / 64) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hpos _
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfx
    simp [f] at h0
    linarith
  · intro hu0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu0
    norm_num [u] at h0
  · intro ht0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht0
    have hpos : 0 < 1 - (1 / 2 : ℝ) ^ 2 / 64 := by norm_num
    have hpow : 0 < (1 - (1 / 2 : ℝ) ^ 2 / 64) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hpos _
    simp [t0] at h0
    linarith
  · intro hmat
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat
    rw [hu_eq, nlDisp_fderivMatrix_apply, nlDisp_fderivMatrix_apply] at h00
    norm_num at h00

end Papers.arxiv_2510_05704
