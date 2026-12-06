module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humberto Gimenes Macedo and Luís Felipe Bueno, "An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization", arXiv:2510.17581 (v1),
https://arxiv.org/abs/2510.17581. Original paper copyright (c) 2025 Humberto Gimenes Macedo
and Luís Felipe Bueno, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Papers.arxiv_2510_17581.ConvergenceWitnesses
public import Papers.arxiv_2510_17581.LaplaceStudy

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Practical IGDM Methods (IGD, Powell-Damped IBFGS) and Experimental Setup

Formalization of Section 6 (`sections/numerical_results.tex`) of Macedo and Bueno (*An Inexact
General Descent Method with Applications in Differential Equation-Constrained Optimization*,
`arXiv:2510.17581v1`): the Inexact Gradient Descent (IGD) method, the Inexact BFGS-like (IBFGS)
recursion with Powell damping, end-to-end DECO + AISARA + IGD/IBFGS convergence theorems, a
self-consistent `Fin 2` witness where undamped IBFGS fails positive definiteness while Powell-damped
IBFGS stays uniformly conditioned and converges globally, and the Section 6.1/6.2 parameter setups.

## Main declarations

* **Inexact Gradient Descent (`IGD`)**:
  `igdDir`, `igdDir_def`, `igdDir_apply`, `isGeneralDescentDir_neg`, `isGeneralDescentDir_igdDir`,
  `igd_bounded_step_convergence`, `igd_diminishing_step_convergence`,
  `deco_aisara_igd_convergence`.
* **Inexact BFGS-like method and Powell damping (`IBFGS`)**:
  `ibfgsInvMatrix`, `ibfgsInvMatrix_zero`, `ibfgsInvMatrix_succ`, `isSymm_ibfgsInvMatrix`,
  `posDef_ibfgsInvMatrix`, `ibfgsInvMatrix_mulVec`, `ibfgsDampedHessian`,
  `ibfgsDampedHessian_zero`, `ibfgsDampedHessian_succ`, `ibfgsDampedInvMatrix`,
  `ibfgsDampedInvMatrix_zero`, `ibfgsDampedInvMatrix_succ`, `isSymm_ibfgsDampedHessian`,
  `posDef_ibfgsDampedHessian`, `ibfgsDampedInvMatrix_eq_inv`, `isSymm_ibfgsDampedInvMatrix`,
  `posDef_ibfgsDampedInvMatrix`, `ibfgsDampedInvMatrix_mulVec`, `ibfgsDampedDescent`, `ibfgsDir`,
  `ibfgsDir_def`, `ibfgsDir_apply`, `isGeneralDescentDir_ibfgs`,
  `ibfgs_bounded_step_convergence`, `ibfgs_diminishing_step_convergence`,
  `deco_aisara_ibfgs_convergence`.
* **`Fin 2` Powell-damped witness and Section 6.1/6.2 parameters (`WitnessesAndSetup`)**:
  `ibfgs_powell_bounded_witness_fin_two`, `aisaraLowerBound`, `aisaraLowerBound_pos`, `igdGamma1`,
  `igdGamma2`, `igdGamma1_pos`, `igdGamma2_pos`, `cs1NumSamples`, `cs1StepSize`,
  `cs1StepSize_pos`, `cs1StepSize_approx`, `cs1StopTol`, `cs1StopTol_pos`, `cs1IbfgsGamma1`,
  `cs1IbfgsGamma2`, `cs1_experiment_admissible`, `cs2NumSamples`, `cs2StepSize`,
  `cs2StepSize_eq`, `cs2StepSize_pos`, `cs2IbfgsGamma1`, `cs2IbfgsGamma2`,
  `cs2_experiment_admissible`.

## Source correspondence

Corresponds to `sections/numerical_results.tex`
(`arXiv:2510.17581v1`):

* IGD direction `s_k = -ḡ_k` and convergence: `igdDir`, `isGeneralDescentDir_igdDir`,
  `igd_bounded_step_convergence`, `igd_diminishing_step_convergence`,
  `deco_aisara_igd_convergence`.
* IBFGS inverse-Hessian recursion with `H₀⁻¹ = I` and Powell damping: `ibfgsInvMatrix`,
  `ibfgsDampedHessian`, `ibfgsDampedInvMatrix`, `ibfgsDampedInvMatrix_eq_inv`,
  `posDef_ibfgsDampedInvMatrix`, `ibfgsDir`, `isGeneralDescentDir_ibfgs`,
  `ibfgs_bounded_step_convergence`, `ibfgs_diminishing_step_convergence`,
  `deco_aisara_ibfgs_convergence`, `ibfgs_powell_bounded_witness_fin_two`.
* Sections 6.1 and 6.2:
  `aisaraLowerBound`, `igdGamma1`, `igdGamma2`, `cs1NumSamples`, `cs1StepSize`, `cs1StopTol`,
  `cs1IbfgsGamma1`, `cs1IbfgsGamma2`, `cs1_experiment_admissible`, `cs2NumSamples`,
  `cs2StepSize`, `cs2IbfgsGamma1`, `cs2IbfgsGamma2`, `cs2_experiment_admissible`.

## Formalization Notes

None for the results in this module.
-/

public section

noncomputable section

open Filter Matrix Optimization Set TauCeti Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2510_17581

/-! ### 1. Inexact Gradient Descent (IGD) -/

section IGD

section Direction

variable {E : Type*} [Neg E]

/-- Inexact Gradient Descent (IGD) search direction `s_k = -g k`. -/
@[expose, nolint defsWithUnderscore]
def igdDir (g : ℕ → E) (k : ℕ) : E := -g k

/-- Definitional unfolding of `igdDir`. -/
theorem igdDir_def (g : ℕ → E) : igdDir g = fun k ↦ -g k := rfl

/-- Pointwise evaluation of `igdDir`. -/
@[simp, grind =]
theorem igdDir_apply (g : ℕ → E) (k : ℕ) : igdDir g k = -g k := rfl

end Direction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The negative inexact gradient `k ↦ -g k` is a general descent direction with `c₁ = 1` and
`c₂ = 1`. -/
theorem isGeneralDescentDir_neg (g : ℕ → E) :
    IsGeneralDescentDir g (fun k ↦ -g k) 1 1 := fun _ ↦
  ⟨by rw [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, one_mul],
   by rw [norm_neg, one_mul]⟩

/-- The IGD direction `igdDir g` is a general descent direction with `c₁ = 1` and `c₂ = 1`. -/
theorem isGeneralDescentDir_igdDir (g : ℕ → E) :
    IsGeneralDescentDir g (igdDir g) 1 1 :=
  isGeneralDescentDir_neg g

/-- **Bounded step-size global convergence for IGD**: under relative gradient error control
`‖g k - grad (z k)‖ ≤ δ k ≤ β * ‖g k‖` with `0 ≤ β < 1 / √(L + 1)` and step sizes
`t k ∈ [t₁ + γ, t₂ - γ]`, IGD achieves monotone objective descent, `g k → 0`, `grad (z k) → 0`,
and stationarity of every cluster point. -/
theorem igd_bounded_step_convergence {L β γ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < 1 / Real.sqrt (L + 1))
    (hγ : γ ∈ Set.Ioc 0 ((igdmStepUpper L 1 1 β - igdmStepLower L 1 1 β) / 2))
    {z g : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • igdDir g k)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L 1 1 β + γ) (igdmStepUpper L 1 1 β - γ)) :
    (∀ k, f (z (k + 1)) ≤ f (z k)) ∧
      Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) ∧
      ∀ zStar, MapClusterPt zStar atTop z → grad zStar = 0 :=
  igdm_bounded_step_convergence hf hf_bdd one_pos one_pos hβ_nonneg (by simpa [one_mul] using hβ_lt)
    hγ hstep (isGeneralDescentDir_igdDir g) hδ_nonneg herr hrel ht_mem

/-- **Diminishing step-size global convergence for IGD**: under square-summable, non-summable
positive steps and summable gradient-error tolerances, IGD achieves `g k → 0`, `grad (z k) → 0`,
and stationarity of every cluster point. -/
theorem igd_diminishing_step_convergence {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    {z g : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • igdDir g k)
    (ht_pos : ∀ k, 0 < t k) (ht_sq_sum : Summable (fun k ↦ t k ^ 2)) (ht_not_sum : ¬ Summable t)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k) :
    Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) ∧
      ∀ zStar, MapClusterPt zStar atTop z → grad zStar = 0 :=
  igdm_diminishing_step_convergence hf hf_bdd one_pos one_pos hstep ht_pos ht_sq_sum ht_not_sum
    (isGeneralDescentDir_igdDir g) hδ_nonneg hδ_sum herr

/-- **End-to-end DECO + AISARA + IGD convergence**: for an affine DECO problem satisfying uniform
Jacobian/Lipschitz regularity on `(U, S)` and `L`-smooth bounded-below reduced objective `F̃`, there
exist uniform constants `C', C'' > 0` such that whenever AISARA adaptive tolerances satisfy
`γ₁ ≤ β / (2 C')`, `γ₂ ≤ β / (2 C'')` with `β ∈ [0, 1 / √(L + 1))` and step sizes lie in
`[t₁ + γ, t₂ - γ]`, IGD achieves monotone objective descent and global convergence to stationary
points. -/
theorem deco_aisara_igd_convergence {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {L M_inv M_Rz M_Fy L_Fz L_Fy L_Rz : ℝ}
    (hL : HasLipschitzGrad L (decoReducedObj F (decoExactState A b))
      (decoGrad (decoReducedObj F (decoExactState A b))))
    (hbdd : BddBelow (Set.range (decoReducedObj F (decoExactState A b))))
    (hA : ∀ z ∈ U, DifferentiableAt ℝ A z)
    (hb : ∀ z ∈ U, DifferentiableAt ℝ b z)
    (hF : ∀ z ∈ U, DifferentiableAt ℝ (Function.uncurry F) (z, decoExactState A b z))
    (hU : ∀ z ∈ U, IsUnit (A z))
    (hMinv : ∀ z ∈ U, ‖(A z)⁻¹‖ ≤ M_inv)
    (hMFy : ∀ z ∈ U, ‖decoPartialGradY F z (decoExactState A b z)‖ ≤ M_Fy)
    (hLFz0 : 0 ≤ L_Fz)
    (hLFz : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialGradZ F z y₁ - decoPartialGradZ F z y₂‖ ≤ L_Fz * ‖y₁ - y₂‖)
    (hLFy0 : 0 ≤ L_Fy)
    (hLFy : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialGradY F z y₁ - decoPartialGradY F z y₂‖ ≤ L_Fy * ‖y₁ - y₂‖)
    (hLRz0 : 0 ≤ L_Rz)
    (hLRz : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialJacZ (decoAffineResidual A b) z y₁ -
        decoPartialJacZ (decoAffineResidual A b) z y₂‖ ≤ L_Rz * ‖y₁ - y₂‖)
    (hMRz : ∀ z ∈ U, ∀ y ∈ S, ‖decoPartialJacZ (decoAffineResidual A b) z y‖ ≤ M_Rz) :
    ∃ C' > 0, ∃ C'' > 0, ∀ {β γ₁ γ₂ γ : ℝ},
      0 ≤ β → β < 1 / Real.sqrt (L + 1) →
      γ₁ ≤ β / (2 * C') → γ₂ ≤ β / (2 * C'') →
      γ ∈ Set.Ioc 0 ((igdmStepUpper L 1 1 β - igdmStepLower L 1 1 β) / 2) →
      ∀ {z : ℕ → EuclideanSpace ℝ (Fin m)} {uBar ψBar : ℕ → EuclideanSpace ℝ (Fin n)}
        {t : ℕ → ℝ},
      (∀ k, z k ∈ U) → (∀ k, uBar k ∈ S) →
      let R := decoAffineResidual A b
      let Ftil := decoReducedObj F (decoExactState A b)
      let g : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ decoInexactGrad R F (z k) (uBar k) (ψBar k)
      (∀ k, z (k + 1) = z k + t k • igdDir g k) →
      (∀ k, ‖R (z k) (uBar k)‖ ≤ γ₁ * ‖g k‖) →
      (∀ k, ‖decoAdjResidual R F (ψBar k) (z k) (uBar k)‖ ≤ γ₂ * ‖g k‖) →
      (∀ k, t k ∈ Set.Icc (igdmStepLower L 1 1 β + γ) (igdmStepUpper L 1 1 β - γ)) →
      (∀ k, Ftil (z (k + 1)) ≤ Ftil (z k)) ∧
        Tendsto g atTop (𝓝 0) ∧
        Tendsto (fun k ↦ decoGrad Ftil (z k)) atTop (𝓝 0) ∧
        ∀ zStar, MapClusterPt zStar atTop z → decoGrad Ftil zStar = 0 := by
  obtain ⟨C', hC', C'', hC'', hbound⟩ := decoInexactGrad_sub_grad_norm_le_on
    hA hb hF hU hMinv hMFy hLFz0 hLFz hLFy0 hLFy hLRz0 hLRz hMRz
  refine ⟨C', hC', C'', hC'', ?_⟩
  intro β γ₁ γ₂ γ hβ0 hβ_lt hγ₁ hγ₂ hγ z uBar ψBar t hz huBar R Ftil g hstep
    hOuter hInner ht_mem
  have herr : ∀ k, ‖g k - decoGrad Ftil (z k)‖ ≤ β * ‖g k‖ := fun k ↦
    (aisara_sound hC' hC'' hγ₁ hγ₂
      (hbound (z k) (hz k) (uBar k) (huBar k) (ψBar k) _ _ le_rfl le_rfl)
      (hOuter k) (hInner k)).1
  exact igd_bounded_step_convergence hL hbdd hβ0 hβ_lt hγ hstep
    (fun k ↦ mul_nonneg hβ0 (norm_nonneg _)) herr (fun _ ↦ le_rfl) ht_mem

end IGD

/-! ### 2. Inexact BFGS-like Method (IBFGS) and Powell Damping -/

section IBFGS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard (undamped) inverse BFGS recursion initialized at `1`, with inverse update
`bfgsInvUpdate B_k p_k y_k`. -/
@[expose, nolint defsWithUnderscore]
def ibfgsInvMatrix (p yVec : ℕ → ι → ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k + 1 => bfgsInvUpdate (ibfgsInvMatrix p yVec k) (p k) (yVec k)

/-- Initial inverse-Hessian approximation `ibfgsInvMatrix p yVec 0 = 1`. -/
@[simp, grind =]
theorem ibfgsInvMatrix_zero (p yVec : ℕ → ι → ℝ) : ibfgsInvMatrix p yVec 0 = 1 := rfl

/-- Recursive step `ibfgsInvMatrix p yVec (k + 1) = bfgsInvUpdate ...`. -/
@[simp, grind =]
theorem ibfgsInvMatrix_succ (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    ibfgsInvMatrix p yVec (k + 1) = bfgsInvUpdate (ibfgsInvMatrix p yVec k) (p k) (yVec k) := rfl

/-- Symmetry preservation along the undamped IBFGS recursion. -/
theorem isSymm_ibfgsInvMatrix (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    (ibfgsInvMatrix p yVec k).IsSymm := by
  induction k with
  | zero => simp [Matrix.isSymm_one]
  | succ k ih => exact isSymm_bfgsInvUpdate ih (p k) (yVec k)

/-- Positive-definiteness preservation along the undamped IBFGS recursion when every secant pair
satisfies `0 < yVec k ⬝ᵥ p k`. -/
theorem posDef_ibfgsInvMatrix {p yVec : ℕ → ι → ℝ} (hcurv : ∀ k, 0 < yVec k ⬝ᵥ p k) (k : ℕ) :
    (ibfgsInvMatrix p yVec k).PosDef := by
  induction k with
  | zero => exact Matrix.PosDef.one
  | succ k ih => exact posDef_bfgsInvUpdate ih (hcurv k)

/-- Secant equation `ibfgsInvMatrix p yVec (k + 1) *ᵥ yVec k = p k` whenever `yVec k ⬝ᵥ p k ≠ 0`.
-/
theorem ibfgsInvMatrix_mulVec (p yVec : ℕ → ι → ℝ) {k : ℕ} (hcurv : yVec k ⬝ᵥ p k ≠ 0) :
    ibfgsInvMatrix p yVec (k + 1) *ᵥ yVec k = p k :=
  bfgsInvUpdate_mulVec (ibfgsInvMatrix p yVec k) hcurv

/-- Powell `η`-damped primal Hessian recursion initialized at `1`, skipping the update when
`p k = 0`. -/
@[expose, nolint defsWithUnderscore]
def ibfgsDampedHessian (η : ℝ) (p yVec : ℕ → ι → ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k + 1 =>
    let Hk := ibfgsDampedHessian η p yVec k
    if p k = 0 then Hk else dampedBfgsUpdate η Hk (p k) (yVec k)

/-- Initial Powell-damped Hessian `ibfgsDampedHessian η p yVec 0 = 1`. -/
@[simp, grind =]
theorem ibfgsDampedHessian_zero (η : ℝ) (p yVec : ℕ → ι → ℝ) :
    ibfgsDampedHessian η p yVec 0 = 1 := rfl

/-- Recursive step of `ibfgsDampedHessian`. -/
theorem ibfgsDampedHessian_succ (η : ℝ) (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    ibfgsDampedHessian η p yVec (k + 1) =
      if p k = 0 then ibfgsDampedHessian η p yVec k
      else dampedBfgsUpdate η (ibfgsDampedHessian η p yVec k) (p k) (yVec k) := rfl

/-- Powell `η`-damped inverse-Hessian recursion initialized at `1`, using the damped gradient
difference `powellDampedVec η (ibfgsDampedHessian η p yVec k) (p k) (yVec k)` and skipping the
update when `p k = 0`. -/
@[expose, nolint defsWithUnderscore]
def ibfgsDampedInvMatrix (η : ℝ) (p yVec : ℕ → ι → ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k + 1 =>
    let Hk := ibfgsDampedHessian η p yVec k
    let Bk := ibfgsDampedInvMatrix η p yVec k
    if p k = 0 then Bk else bfgsInvUpdate Bk (p k) (powellDampedVec η Hk (p k) (yVec k))

/-- Initial Powell-damped inverse Hessian `ibfgsDampedInvMatrix η p yVec 0 = 1`. -/
@[simp, grind =]
theorem ibfgsDampedInvMatrix_zero (η : ℝ) (p yVec : ℕ → ι → ℝ) :
    ibfgsDampedInvMatrix η p yVec 0 = 1 := rfl

/-- Recursive step of `ibfgsDampedInvMatrix`. -/
theorem ibfgsDampedInvMatrix_succ (η : ℝ) (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    ibfgsDampedInvMatrix η p yVec (k + 1) =
      if p k = 0 then ibfgsDampedInvMatrix η p yVec k
      else bfgsInvUpdate (ibfgsDampedInvMatrix η p yVec k) (p k)
        (powellDampedVec η (ibfgsDampedHessian η p yVec k) (p k) (yVec k)) := rfl

/-- Symmetry preservation along the Powell-damped primal Hessian recursion. -/
theorem isSymm_ibfgsDampedHessian (η : ℝ) (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    (ibfgsDampedHessian η p yVec k).IsSymm := by
  induction k with
  | zero => simp [Matrix.isSymm_one]
  | succ k ih =>
    rw [ibfgsDampedHessian_succ]
    split_ifs
    · exact ih
    · exact isSymm_dampedBfgsUpdate η ih (p k) (yVec k)

/-- Unconditional positive-definiteness preservation along the Powell-damped primal Hessian
recursion for any damping factor `η ∈ (0, 1]`. -/
theorem posDef_ibfgsDampedHessian {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    (ibfgsDampedHessian η p yVec k).PosDef := by
  induction k with
  | zero => exact Matrix.PosDef.one
  | succ k ih =>
    rw [ibfgsDampedHessian_succ]
    split_ifs with hp
    · exact ih
    · exact posDef_dampedBfgsUpdate ih hη0 hη1 hp (yVec k)

/-- Sherman–Morrison–Woodbury duality along the full Powell-damped recursion: for every `k : ℕ`,
`ibfgsDampedInvMatrix η p yVec k = (ibfgsDampedHessian η p yVec k)⁻¹`. -/
theorem ibfgsDampedInvMatrix_eq_inv {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    ibfgsDampedInvMatrix η p yVec k = (ibfgsDampedHessian η p yVec k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ibfgsDampedInvMatrix_succ, ibfgsDampedHessian_succ]
    split_ifs with hp
    · exact ih
    · rw [ih, ← inv_dampedBfgsUpdate (posDef_ibfgsDampedHessian hη0 hη1 p yVec k) hη0 hη1 hp
        (yVec k)]

/-- Symmetry preservation along the Powell-damped inverse-Hessian recursion. -/
theorem isSymm_ibfgsDampedInvMatrix (η : ℝ) (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    (ibfgsDampedInvMatrix η p yVec k).IsSymm := by
  induction k with
  | zero => simp [Matrix.isSymm_one]
  | succ k ih =>
    rw [ibfgsDampedInvMatrix_succ]
    split_ifs
    · exact ih
    · exact isSymm_bfgsInvUpdate ih _ _

/-- Unconditional positive-definiteness preservation along the Powell-damped inverse-Hessian
recursion for `η ∈ (0, 1]`. -/
theorem posDef_ibfgsDampedInvMatrix {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (p yVec : ℕ → ι → ℝ) (k : ℕ) :
    (ibfgsDampedInvMatrix η p yVec k).PosDef := by
  rw [ibfgsDampedInvMatrix_eq_inv hη0 hη1 p yVec k]
  exact (posDef_ibfgsDampedHessian hη0 hη1 p yVec k).inv

/-- Damped secant equation along the Powell-damped inverse-Hessian recursion whenever `p k ≠ 0`. -/
theorem ibfgsDampedInvMatrix_mulVec {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (p yVec : ℕ → ι → ℝ) {k : ℕ} (hp : p k ≠ 0) :
    ibfgsDampedInvMatrix η p yVec (k + 1) *ᵥ
        powellDampedVec η (ibfgsDampedHessian η p yVec k) (p k) (yVec k) =
      p k := by
  rw [ibfgsDampedInvMatrix_succ]
  simp only [hp, ↓reduceIte]
  exact bfgsInvUpdate_mulVec _
    (powellDampedVec_dotProduct_pos (posDef_ibfgsDampedHessian hη0 hη1 p yVec k) hη0 hη1 hp
      (yVec k)).ne'

/-- Strict pointwise descent property of the Powell-damped IBFGS direction
`-(ibfgsDampedInvMatrix η p yVec k *ᵥ g)` whenever `g ≠ 0` and `η ∈ (0, 1]`. -/
theorem ibfgsDampedDescent {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (p yVec : ℕ → ι → ℝ) (k : ℕ) {g : ι → ℝ} (hg : g ≠ 0) :
    g ⬝ᵥ (-(ibfgsDampedInvMatrix η p yVec k *ᵥ g)) < 0 := by
  rw [dotProduct_neg]
  have hpos := (posDef_ibfgsDampedInvMatrix hη0 hη1 p yVec k).dotProduct_mulVec_pos hg
  rw [star_trivial] at hpos
  linarith

/-- IBFGS search direction `s_k = -B_k g_k` in `EuclideanSpace ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
def ibfgsDir (B : ℕ → Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    EuclideanSpace ℝ ι :=
  -((B k).toEuclideanLin (g k))

/-- Definitional unfolding of `ibfgsDir`. -/
theorem ibfgsDir_def (B : ℕ → Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι) :
    ibfgsDir B g = fun k ↦ -((B k).toEuclideanLin (g k)) := rfl

/-- Pointwise evaluation of `ibfgsDir`. -/
@[simp, grind =]
theorem ibfgsDir_apply (B : ℕ → Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    ibfgsDir B g k = -((B k).toEuclideanLin (g k)) := rfl

/-- When the symmetric inverse-Hessian approximations `B k` have uniformly bounded positive
eigenvalues in `[μ, η]` (`0 < μ`), `ibfgsDir B g` satisfies `IsGeneralDescentDir g _ μ η`. -/
theorem isGeneralDescentDir_ibfgs
    {B : ℕ → Matrix ι ι ℝ} (hB : ∀ k, (B k).IsSymm) {μ η : ℝ} (hμ : 0 < μ)
    (heig : ∀ k i, μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ≤ η)
    (g : ℕ → EuclideanSpace ℝ ι) :
    IsGeneralDescentDir g (ibfgsDir B g) μ η :=
  isGeneralDescentDir_of_inv_isSymm_eigenvalues_mem_Icc hB hμ heig (fun _ ↦ rfl)

/-- **Bounded step-size global convergence for IBFGS**: whenever symmetric inverse-Hessian
approximations `B k` maintain uniformly bounded positive spectrum in `[μ, η]`, relative gradient
error `δ k ≤ β * ‖g k‖` with `0 ≤ β < μ / (η * √(L + 1))`, and step sizes in
`[t₁ + γ, t₂ - γ]`, IBFGS achieves monotone objective descent and global convergence. -/
theorem ibfgs_bounded_step_convergence {L μ η β γ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    {B : ℕ → Matrix ι ι ℝ} (hB : ∀ k, (B k).IsSymm) (hμ : 0 < μ) (hη : 0 < η)
    (heig : ∀ k i, μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ≤ η)
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < μ / (η * Real.sqrt (L + 1)))
    (hγ : γ ∈ Set.Ioc 0 ((igdmStepUpper L μ η β - igdmStepLower L μ η β) / 2))
    {z g : ℕ → EuclideanSpace ℝ ι} {t δ : ℕ → ℝ}
    (hstep : ∀ k, z (k + 1) = z k + t k • ibfgsDir B g k)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L μ η β + γ) (igdmStepUpper L μ η β - γ)) :
    (∀ k, f (z (k + 1)) ≤ f (z k)) ∧
      Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) ∧
      ∀ zStar, MapClusterPt zStar atTop z → grad zStar = 0 :=
  igdm_bounded_step_convergence hf hf_bdd hμ hη hβ_nonneg hβ_lt hγ hstep
    (isGeneralDescentDir_ibfgs hB hμ heig g) hδ_nonneg herr hrel ht_mem

/-- **Diminishing step-size global convergence for IBFGS**: whenever `B k` has uniformly bounded
positive spectrum in `[μ, η]`, step sizes satisfy `∑ t k ^ 2 < ∞` and `∑ t k = ∞`, and `δ` is
summable, IBFGS achieves `g k → 0`, `grad (z k) → 0`, and stationary cluster points. -/
theorem ibfgs_diminishing_step_convergence {L μ η : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    {B : ℕ → Matrix ι ι ℝ} (hB : ∀ k, (B k).IsSymm) (hμ : 0 < μ) (hη : 0 < η)
    (heig : ∀ k i, μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ≤ η)
    {z g : ℕ → EuclideanSpace ℝ ι} {t δ : ℕ → ℝ}
    (hstep : ∀ k, z (k + 1) = z k + t k • ibfgsDir B g k)
    (ht_pos : ∀ k, 0 < t k) (ht_sq_sum : Summable (fun k ↦ t k ^ 2)) (ht_not_sum : ¬ Summable t)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k) :
    Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) ∧
      ∀ zStar, MapClusterPt zStar atTop z → grad zStar = 0 :=
  igdm_diminishing_step_convergence hf hf_bdd hμ hη hstep ht_pos ht_sq_sum ht_not_sum
    (isGeneralDescentDir_ibfgs hB hμ heig g) hδ_nonneg hδ_sum herr

/-- **End-to-end DECO + AISARA + IBFGS convergence**: combining affine DECO regularity on `(U, S)`,
uniformly conditioned symmetric inverse-Hessian matrices `B k` (`λ_i(B k) ∈ [μ, η]`), and AISARA
stopping tolerances `γ₁ ≤ β / (2 C')`, `γ₂ ≤ β / (2 C'')` yields monotone objective descent,
gradient convergence, and stationarity of every cluster point. -/
theorem deco_aisara_ibfgs_convergence {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {L M_inv M_Rz M_Fy L_Fz L_Fy L_Rz : ℝ}
    (hL : HasLipschitzGrad L (decoReducedObj F (decoExactState A b))
      (decoGrad (decoReducedObj F (decoExactState A b))))
    (hbdd : BddBelow (Set.range (decoReducedObj F (decoExactState A b))))
    (hA : ∀ z ∈ U, DifferentiableAt ℝ A z)
    (hb : ∀ z ∈ U, DifferentiableAt ℝ b z)
    (hF : ∀ z ∈ U, DifferentiableAt ℝ (Function.uncurry F) (z, decoExactState A b z))
    (hU : ∀ z ∈ U, IsUnit (A z))
    (hMinv : ∀ z ∈ U, ‖(A z)⁻¹‖ ≤ M_inv)
    (hMFy : ∀ z ∈ U, ‖decoPartialGradY F z (decoExactState A b z)‖ ≤ M_Fy)
    (hLFz0 : 0 ≤ L_Fz)
    (hLFz : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialGradZ F z y₁ - decoPartialGradZ F z y₂‖ ≤ L_Fz * ‖y₁ - y₂‖)
    (hLFy0 : 0 ≤ L_Fy)
    (hLFy : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialGradY F z y₁ - decoPartialGradY F z y₂‖ ≤ L_Fy * ‖y₁ - y₂‖)
    (hLRz0 : 0 ≤ L_Rz)
    (hLRz : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialJacZ (decoAffineResidual A b) z y₁ -
        decoPartialJacZ (decoAffineResidual A b) z y₂‖ ≤ L_Rz * ‖y₁ - y₂‖)
    (hMRz : ∀ z ∈ U, ∀ y ∈ S, ‖decoPartialJacZ (decoAffineResidual A b) z y‖ ≤ M_Rz) :
    ∃ C' > 0, ∃ C'' > 0, ∀ {μ η β γ₁ γ₂ γ : ℝ},
      0 < μ → 0 < η →
      0 ≤ β → β < μ / (η * Real.sqrt (L + 1)) →
      γ₁ ≤ β / (2 * C') → γ₂ ≤ β / (2 * C'') →
      γ ∈ Set.Ioc 0 ((igdmStepUpper L μ η β - igdmStepLower L μ η β) / 2) →
      ∀ {B : ℕ → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ k, (B k).IsSymm),
      (∀ k i, μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ∧
        (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ≤ η) →
      ∀ {z : ℕ → EuclideanSpace ℝ (Fin m)} {uBar ψBar : ℕ → EuclideanSpace ℝ (Fin n)}
        {t : ℕ → ℝ},
      (∀ k, z k ∈ U) → (∀ k, uBar k ∈ S) →
      let R := decoAffineResidual A b
      let Ftil := decoReducedObj F (decoExactState A b)
      let g : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ decoInexactGrad R F (z k) (uBar k) (ψBar k)
      (∀ k, z (k + 1) = z k + t k • ibfgsDir B g k) →
      (∀ k, ‖R (z k) (uBar k)‖ ≤ γ₁ * ‖g k‖) →
      (∀ k, ‖decoAdjResidual R F (ψBar k) (z k) (uBar k)‖ ≤ γ₂ * ‖g k‖) →
      (∀ k, t k ∈ Set.Icc (igdmStepLower L μ η β + γ) (igdmStepUpper L μ η β - γ)) →
      (∀ k, Ftil (z (k + 1)) ≤ Ftil (z k)) ∧
        Tendsto g atTop (𝓝 0) ∧
        Tendsto (fun k ↦ decoGrad Ftil (z k)) atTop (𝓝 0) ∧
        ∀ zStar, MapClusterPt zStar atTop z → decoGrad Ftil zStar = 0 := by
  obtain ⟨C', hC', C'', hC'', hbound⟩ := decoInexactGrad_sub_grad_norm_le_on
    hA hb hF hU hMinv hMFy hLFz0 hLFz hLFy0 hLFy hLRz0 hLRz hMRz
  refine ⟨C', hC', C'', hC'', ?_⟩
  intro μ η β γ₁ γ₂ γ hμ hη hβ0 hβ_lt hγ₁ hγ₂ hγ B hB heig z uBar ψBar t hz
    huBar R Ftil g hstep hOuter hInner ht_mem
  have herr : ∀ k, ‖g k - decoGrad Ftil (z k)‖ ≤ β * ‖g k‖ := fun k ↦
    (aisara_sound hC' hC'' hγ₁ hγ₂
      (hbound (z k) (hz k) (uBar k) (huBar k) (ψBar k) _ _ le_rfl le_rfl)
      (hOuter k) (hInner k)).1
  exact ibfgs_bounded_step_convergence hL hbdd hB hμ hη heig hβ0 hβ_lt hγ hstep
    (fun k ↦ mul_nonneg hβ0 (norm_nonneg _)) herr (fun _ ↦ le_rfl) ht_mem

end IBFGS

/-! ### 3. Concrete `Fin 2` Powell-Damped IBFGS Witness and Section 6 Parameters -/

section WitnessesAndSetup

private lemma eigenvalues_mem_Icc_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {μ η : ℝ} (hd : ∀ j, μ ≤ d j ∧ d j ≤ η) (i : ι) :
    μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)).eigenvalues i ≤ η := by
  let B : Matrix ι ι ℝ := Matrix.diagonal d
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)
  let v : ι → ℝ := (hH.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hnorm := hH.eigenvectorBasis.norm_eq_one i
    have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [v, dotProduct, Real.norm_eq_abs, sq]
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hquad_eq : v ⬝ᵥ (B *ᵥ v) = hH.eigenvalues i := by
    have hv_eig : B *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hsum : v ⬝ᵥ (B *ᵥ v) = ∑ j : ι, d j * v j ^ 2 := by
    simp only [B, Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlow : μ ≤ ∑ j : ι, d j * v j ^ 2 := by
    calc μ = μ * (v ⬝ᵥ v) := by rw [hv_norm, mul_one]
      _ = ∑ j : ι, μ * v j ^ 2 := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ ∑ j : ι, d j * v j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hd j).1 (sq_nonneg _)
  have hhigh : ∑ j : ι, d j * v j ^ 2 ≤ η := by
    calc ∑ j : ι, d j * v j ^ 2 ≤ ∑ j : ι, η * v j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hd j).2 (sq_nonneg _)
      _ = η * (v ⬝ᵥ v) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = η := by rw [hv_norm, mul_one]
  rw [← hquad_eq, hsum]
  exact ⟨hlow, hhigh⟩

private lemma hasLipschitzGrad_three_eighths_sq :
    HasLipschitzGrad (3 / 4 : ℝ) (fun z : EuclideanSpace ℝ (Fin 2) ↦ (3 / 8 : ℝ) * ‖z‖ ^ 2)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (3 / 4 : ℝ) • z) := by
  have hhalf := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))
  refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hfd := (hhalf.hasFDerivAt z).const_mul (3 / 4 : ℝ)
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (3 / 4 : ℝ) * (‖x‖ ^ 2 / 2)) =
        fun x ↦ (3 / 8 : ℝ) * ‖x‖ ^ 2 := by
      ext x; ring
    have hlin : (3 / 4 : ℝ) • innerSL ℝ z = innerSL ℝ ((3 / 4 : ℝ) • z) := by
      ext v
      simp
    rw [← hfun, ← hlin]
    exact hfd
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- **Concrete `Fin 2` Powell-damped IBFGS witness**: on `f z = (3 / 8) * ‖z‖ ^ 2` (`L = 3 / 4`),
starting from `z 0 = !₂[16, 0]` with initial inexact gradient `g 0 = !₂[8, 0]` (relative error
`1 / 2`) and exact gradients `g (k + 1) = (3 / 4) • z (k + 1)` thereafter:
1. the first curvature pair satisfies `yVec 0 ⬝ᵥ p 0 = -5 < 0`, so undamped `ibfgsInvMatrix`
   loses positive definiteness at step `1`;
2. `η = 3 / 4` Powell damping triggers strictly at step `0` (`θ = 1 / 9 < 1`), stabilizes at the
   fixed point `ibfgsDampedInvMatrix (3 / 4) p yVec (k + 1) = diag(4 / 3, 1)` for all `k : ℕ`,
   and keeps all eigenvalues uniformly in `[1, 4 / 3]`;
3. every hypothesis of `ibfgs_bounded_step_convergence` holds jointly (`t = 1 / 4`, `β = 1 / 2`,
   `γ = 1 / 16`), yielding monotone descent and global convergence `z k → 0`. -/
theorem ibfgs_powell_bounded_witness_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (3 / 8 : ℝ) * ‖z‖ ^ 2
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (3 / 4 : ℝ) • z
    let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then !₂[16, 0] else !₂[14 * (3 / 4 : ℝ) ^ (k - 1), 0]
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then !₂[8, 0] else grad (z k)
    let p : ℕ → Fin 2 → ℝ := fun k ↦ (z (k + 1) - z k).ofLp
    let yVec : ℕ → Fin 2 → ℝ := fun k ↦ (g (k + 1) - g k).ofLp
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := ibfgsDampedInvMatrix (3 / 4) p yVec
    let t : ℕ → ℝ := fun _ ↦ 1 / 4
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 16
    HasLipschitzGrad (3 / 4) f grad ∧
      BddBelow (Set.range f) ∧
      yVec 0 ⬝ᵥ p 0 < 0 ∧
      ¬ (ibfgsInvMatrix p yVec 1).PosDef ∧
      powellDampingTheta (3 / 4) (1 : Matrix (Fin 2) (Fin 2) ℝ) (p 0) (yVec 0) < 1 ∧
      B 0 = 1 ∧
      (∀ k, B (k + 1) = Matrix.diagonal ![4 / 3, 1]) ∧
      (∀ k, (B k).PosDef) ∧
      (∀ k i, (1 : ℝ) ≤ (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_ibfgsDampedInvMatrix (3 / 4) p yVec k)).eigenvalues i ∧
        (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_ibfgsDampedInvMatrix (3 / 4) p yVec k)).eigenvalues i ≤ 4 / 3) ∧
      (∀ k, z (k + 1) = z k + t k • ibfgsDir B g k) ∧
      IsGeneralDescentDir g (ibfgsDir B g) 1 (4 / 3) ∧
      β < 1 / ((4 / 3 : ℝ) * Real.sqrt (3 / 4 + 1)) ∧
      γ ∈ Set.Ioc 0 ((igdmStepUpper (3 / 4) 1 (4 / 3) β -
        igdmStepLower (3 / 4) 1 (4 / 3) β) / 2) ∧
      (∀ k, ‖g k - grad (z k)‖ ≤ β * ‖g k‖) ∧
      (∀ k, t k ∈ Set.Icc (igdmStepLower (3 / 4) 1 (4 / 3) β + γ)
        (igdmStepUpper (3 / 4) 1 (4 / 3) β - γ)) ∧
      (∀ k, f (z (k + 1)) ≤ f (z k)) ∧
      Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 0) := by
  intro f grad z g p yVec B t β γ
  have hL := hasLipschitzGrad_three_eighths_sq
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨w, rfl⟩; dsimp [f]; positivity⟩
  have hp0 : p 0 = ![-2, 0] := by
    ext i; fin_cases i <;> simp [p, z]; norm_num
  have hy0 : yVec 0 = ![5 / 2, 0] := by
    ext i; fin_cases i <;> simp [yVec, g, grad, z]; norm_num
  have hyp0 : yVec 0 ⬝ᵥ p 0 = -5 := by
    rw [hp0, hy0]; norm_num [dotProduct, Fin.sum_univ_two]
  have hyp0_neg : yVec 0 ⬝ᵥ p 0 < 0 := by rw [hyp0]; norm_num
  have hnotpd : ¬ (ibfgsInvMatrix p yVec 1).PosDef := by
    intro hpd
    have he0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp at this
    have hpos := hpd.dotProduct_mulVec_pos he0
    rw [star_trivial, ibfgsInvMatrix_succ, ibfgsInvMatrix_zero,
      dotProduct_bfgsInvUpdate_mulVec_self, Matrix.one_mulVec] at hpos
    have hz_zero :
        (![1, 0] : Fin 2 → ℝ) - (((p 0 ⬝ᵥ ![1, 0]) / (yVec 0 ⬝ᵥ p 0)) • yVec 0) = 0 := by
      ext i
      rw [hyp0, hp0, hy0]
      fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two]
    have hz_dot :
        (![1, 0] - ((p 0 ⬝ᵥ ![1, 0]) / (yVec 0 ⬝ᵥ p 0)) • yVec 0) ⬝ᵥ
          (![1, 0] - ((p 0 ⬝ᵥ ![1, 0]) / (yVec 0 ⬝ᵥ p 0)) • yVec 0) = 0 := by
      rw [hz_zero, dotProduct_zero]
    have hdp : p 0 ⬝ᵥ ![1, 0] = -2 := by rw [hp0]; norm_num [dotProduct, Fin.sum_univ_two]
    rw [hz_dot, zero_add, hdp, hyp0] at hpos
    norm_num at hpos
  have hpp0 : p 0 ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ p 0) = 4 := by
    rw [Matrix.one_mulVec, hp0]; norm_num [dotProduct, Fin.sum_univ_two]
  have hpow_lt : yVec 0 ⬝ᵥ p 0 <
      (3 / 4 : ℝ) * (p 0 ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ p 0)) := by
    rw [hyp0, hpp0]; norm_num
  have hθ_lt : powellDampingTheta (3 / 4) (1 : Matrix (Fin 2) (Fin 2) ℝ) (p 0) (yVec 0) < 1 :=
    powellDampingTheta_lt_one_of_lt Matrix.PosDef.one.posSemidef (by norm_num) hpow_lt
  have hθ0 : powellDampingTheta (3 / 4) (1 : Matrix (Fin 2) (Fin 2) ℝ) (p 0) (yVec 0) = 1 / 9 := by
    rw [powellDampingTheta_of_lt hpow_lt, hyp0, hpp0]; norm_num
  have hr0 : powellDampedVec (3 / 4) (1 : Matrix (Fin 2) (Fin 2) ℝ) (p 0) (yVec 0) =
      ![-3 / 2, 0] := by
    ext i
    rw [powellDampedVec_apply, hθ0, Matrix.one_mulVec, hp0, hy0]
    fin_cases i <;> norm_num
  have hH1 : ibfgsDampedHessian (3 / 4) p yVec 1 = Matrix.diagonal ![3 / 4, 1] := by
    have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 0; rw [hp0] at this; norm_num at this
    rw [ibfgsDampedHessian_succ]
    simp only [hp0_ne, ↓reduceIte, ibfgsDampedHessian_zero, dampedBfgsUpdate_def]
    rw [hr0, hp0]
    ext i j
    rw [bfgsUpdate_apply, Matrix.one_mulVec]
    have hdotp : (![-2, 0] : Fin 2 → ℝ) ⬝ᵥ ![-2, 0] = 4 := by
      norm_num [dotProduct, Fin.sum_univ_two]
    have hdotrp : (![-3 / 2, 0] : Fin 2 → ℝ) ⬝ᵥ ![-2, 0] = 3 := by
      norm_num [dotProduct, Fin.sum_univ_two]
    rw [hdotp, hdotrp]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]
  have hp_succ : ∀ k, p (k + 1) = ![-(7 / 2 : ℝ) * (3 / 4 : ℝ) ^ k, 0] := by
    intro k
    have hz1 : z (k + 1) = !₂[14 * (3 / 4 : ℝ) ^ k, 0] := by simp [z]
    have hz2 : z (k + 2) = !₂[14 * (3 / 4 : ℝ) ^ (k + 1), 0] := by simp [z]
    ext i
    dsimp [p]
    rw [hz2, hz1]
    fin_cases i
    · change 14 * (3 / 4 : ℝ) ^ (k + 1) - 14 * (3 / 4 : ℝ) ^ k = -(7 / 2 : ℝ) * (3 / 4 : ℝ) ^ k
      rw [pow_succ']
      ring
    · change (0 - 0 : ℝ) = 0
      ring
  have hp_ne : ∀ k, p k ≠ 0 := by
    intro k
    cases k with
    | zero =>
      intro h0; have := congr_fun h0 0; rw [hp0] at this; norm_num at this
    | succ k =>
      intro h0
      have := congr_fun h0 0
      rw [hp_succ] at this
      have hpos : (0 : ℝ) < (3 / 4 : ℝ) ^ k := by positivity
      dsimp at this
      nlinarith
  have hy_succ : ∀ k, yVec (k + 1) = (3 / 4 : ℝ) • p (k + 1) := by
    intro k
    ext i
    fin_cases i <;> (simp [yVec, p, g, grad]; ring)
  have hH_const : ∀ k, ibfgsDampedHessian (3 / 4) p yVec (k + 1) = Matrix.diagonal ![3 / 4, 1] := by
    intro k
    induction k with
    | zero => exact hH1
    | succ k ih =>
      rw [ibfgsDampedHessian_succ]
      simp only [hp_ne (k + 1), ↓reduceIte, ih, dampedBfgsUpdate_def]
      let c : ℝ := -(7 / 2 : ℝ) * (3 / 4 : ℝ) ^ k
      have hpk : p (k + 1) = ![c, 0] := hp_succ k
      have hHp : Matrix.diagonal ![(3 / 4 : ℝ), 1] *ᵥ p (k + 1) =
          ![(3 / 4 : ℝ) * c, 0] := by
        rw [hpk]
        ext i
        rw [Matrix.mulVec_diagonal]
        fin_cases i <;> simp
      have hyk : yVec (k + 1) = ![(3 / 4 : ℝ) * c, 0] := by
        rw [hy_succ, hpk]
        ext i; fin_cases i <;> simp
      have hcurv :
          (3 / 4 : ℝ) * (p (k + 1) ⬝ᵥ (Matrix.diagonal ![(3 / 4 : ℝ), 1] *ᵥ p (k + 1))) ≤
            yVec (k + 1) ⬝ᵥ p (k + 1) := by
        rw [hHp, hyk, hpk]
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg c]
      rw [powellDampedVec_of_le hcurv]
      have hpd_d : p (k + 1) ⬝ᵥ (Matrix.diagonal ![(3 / 4 : ℝ), 1] *ᵥ p (k + 1)) =
          (3 / 4 : ℝ) * c ^ 2 := by
        rw [hHp, hpk]
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hwd : yVec (k + 1) ⬝ᵥ p (k + 1) = (3 / 4 : ℝ) * c ^ 2 := by
        rw [hyk, hpk]
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      ext i j
      rw [bfgsUpdate_apply, hpd_d, hwd, hHp, hyk]
      fin_cases i <;> fin_cases j <;> simp
  have hB0 : B 0 = 1 := rfl
  have hB_const : ∀ k, B (k + 1) = Matrix.diagonal ![4 / 3, 1] := by
    intro k
    change ibfgsDampedInvMatrix (3 / 4) p yVec (k + 1) = Matrix.diagonal ![4 / 3, 1]
    rw [ibfgsDampedInvMatrix_eq_inv (by norm_num) (by norm_num), hH_const k]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hB_symm : ∀ k, (B k).IsSymm := isSymm_ibfgsDampedInvMatrix (3 / 4) p yVec
  have hB_pd : ∀ k, (B k).PosDef := posDef_ibfgsDampedInvMatrix (by norm_num) (by norm_num) p yVec
  have hB_eig : ∀ k i,
      (1 : ℝ) ≤ (Matrix.isHermitian_iff_isSymm.mpr (hB_symm k)).eigenvalues i ∧
        (Matrix.isHermitian_iff_isSymm.mpr (hB_symm k)).eigenvalues i ≤ 4 / 3 := by
    intro k i
    cases k with
    | zero =>
      have heig1 := eigenvalues_mem_Icc_of_diagonal (ι := Fin 2) (d := fun _ ↦ (1 : ℝ))
        (μ := 1) (η := 4 / 3) (fun _ ↦ ⟨le_rfl, by norm_num⟩) i
      simpa [B, Matrix.diagonal_one] using heig1
    | succ k =>
      have heig2 := eigenvalues_mem_Icc_of_diagonal (ι := Fin 2) (d := ![(4 / 3 : ℝ), 1])
        (μ := 1) (η := 4 / 3) (fun j ↦ by fin_cases j <;> norm_num) i
      simpa only [hB_const k] using heig2
  have hstep : ∀ k, z (k + 1) = z k + t k • ibfgsDir B g k := by
    intro k
    apply WithLp.ofLp_injective 2
    ext i
    cases k with
    | zero =>
      change (z 1).ofLp i = (z 0).ofLp i + t 0 * -((B 0 *ᵥ (g 0).ofLp) i)
      rw [hB0, Matrix.one_mulVec]
      fin_cases i <;> simp [z, g, t]; norm_num
    | succ k =>
      have hBk : B (k + 1) = Matrix.diagonal ![4 / 3, 1] := hB_const k
      change (z (k + 2)).ofLp i =
        (z (k + 1)).ofLp i + t (k + 1) * -((B (k + 1) *ᵥ (g (k + 1)).ofLp) i)
      rw [hBk, Matrix.mulVec_diagonal]
      fin_cases i
      · simp [z, g, grad, t, pow_succ']
        ring
      · simp [z, g, grad, t]
  have hdir : IsGeneralDescentDir g (ibfgsDir B g) 1 (4 / 3) :=
    isGeneralDescentDir_ibfgs hB_symm one_pos hB_eig g
  have herr : ∀ k, ‖g k - grad (z k)‖ ≤ β * ‖g k‖ := by
    intro k
    cases k with
    | zero =>
      have hnorm_g0 : ‖g 0‖ = 8 := by
        rw [PiLp.norm_eq_of_L2]
        simp [g, Real.norm_eq_abs, Real.sqrt_sq]
      have hnorm_diff : ‖g 0 - grad (z 0)‖ = 4 := by
        have hdiff : g 0 - grad (z 0) = !₂[-4, 0] := by
          ext i; fin_cases i <;> simp [g, grad, z]; norm_num
        rw [hdiff, PiLp.norm_eq_of_L2]
        simp [Real.norm_eq_abs, Real.sqrt_sq]
      rw [hnorm_diff, hnorm_g0]
      norm_num [β]
    | succ k =>
      simp [g, β]
  have hβ_lt : β < 1 / ((4 / 3 : ℝ) * Real.sqrt (3 / 4 + 1)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq : (4 / 3 : ℝ) * Real.sqrt (3 / 4 + 1) < 2 := by
      have hlt : Real.sqrt (3 / 4 + 1) < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    dsimp [β]
    linarith
  have hΔ : igdmDiscr (3 / 4) 1 (4 / 3) β = 2 / 9 := by
    rw [igdmDiscr_def]; dsimp [β]; norm_num
  have hsqrt_ge : 5 / 12 ≤ Real.sqrt (igdmDiscr (3 / 4) 1 (4 / 3) β) := by
    rw [hΔ, Real.le_sqrt' (by norm_num)]
    norm_num
  have hγ : γ ∈ Set.Ioc 0 ((igdmStepUpper (3 / 4) 1 (4 / 3) β -
      igdmStepLower (3 / 4) 1 (4 / 3) β) / 2) := by
    refine ⟨by norm_num [γ], ?_⟩
    rw [igdmStepUpper_def, igdmStepLower_def]
    dsimp [γ]
    norm_num
    linarith
  have ht1 : igdmStepLower (3 / 4) 1 (4 / 3) β + γ ≤ t 0 := by
    rw [igdmStepLower_def]
    dsimp [γ, t]
    norm_num
    linarith
  have ht2 : t 0 ≤ igdmStepUpper (3 / 4) 1 (4 / 3) β - γ := by
    have hnn : 0 ≤ Real.sqrt (igdmDiscr (3 / 4) 1 (4 / 3) β) := Real.sqrt_nonneg _
    rw [igdmStepUpper_def]
    dsimp [γ, t]
    norm_num
    linarith
  have hconv := ibfgs_bounded_step_convergence hL hbdd hB_symm one_pos (by norm_num) hB_eig
    (by norm_num) hβ_lt hγ hstep (fun k ↦ mul_nonneg (by norm_num) (norm_nonneg (g k))) herr
    (fun _ ↦ le_rfl) (fun k ↦ ⟨ht1, ht2⟩)
  have hz_tend : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_z : ∀ k, ‖z (k + 1)‖ = 14 * (3 / 4 : ℝ) ^ k := fun k ↦ by
      have hz_succ : z (k + 1) = !₂[14 * (3 / 4 : ℝ) ^ k, 0] := by simp [z]
      rw [hz_succ, PiLp.norm_eq_of_L2]
      simp [Fin.sum_univ_two, Real.norm_eq_abs,
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 14 * (3 / 4 : ℝ) ^ k)]
    have hz_shift : Tendsto (fun k ↦ ‖z (k + 1)‖) atTop (𝓝 0) := by
      simp_rw [hnorm_z]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)).const_mul (14 : ℝ)
    exact (tendsto_add_atTop_iff_nat 1 (f := fun k ↦ ‖z k‖)).mp hz_shift
  exact ⟨hL, hbdd, hyp0_neg, hnotpd, hθ_lt, hB0, hB_const, hB_pd, hB_eig, hstep, hdir, hβ_lt,
    hγ, herr, fun _ ↦ ⟨ht1, ht2⟩, hconv.1, hconv.2.1, hconv.2.2.1, hz_tend⟩

/-- AISARA minimum residual safeguard `τ_min = 10⁻⁹` used in Section 6
(`sections/numerical_results.tex`). -/
@[expose, nolint defsWithUnderscore]
def aisaraLowerBound : ℝ := 1e-9

/-- Positivity of `aisaraLowerBound`. -/
theorem aisaraLowerBound_pos : 0 < aisaraLowerBound := by
  norm_num [aisaraLowerBound]

/-- Adaptive IGD state-tolerance factor `γ₁ = 60` (`sections/numerical_results.tex`). -/
@[expose, nolint defsWithUnderscore]
def igdGamma1 : ℝ := 60

/-- Adaptive IGD adjoint-tolerance factor `γ₂ = 3` (`sections/numerical_results.tex`). -/
@[expose, nolint defsWithUnderscore]
def igdGamma2 : ℝ := 3

/-- Positivity of `igdGamma1`. -/
theorem igdGamma1_pos : 0 < igdGamma1 := by norm_num [igdGamma1]

/-- Positivity of `igdGamma2`. -/
theorem igdGamma2_pos : 0 < igdGamma2 := by norm_num [igdGamma2]

/-- Number of sampled measurement points `n_P = 12` in Case Study 1. -/
@[expose, nolint defsWithUnderscore]
def cs1NumSamples : ℕ := 12

/-- Constant step size `t = 1.15 / 12` in Case Study 1. -/
@[expose, nolint defsWithUnderscore]
def cs1StepSize : ℝ := 1.15 / (cs1NumSamples : ℝ)

/-- Positivity of `cs1StepSize`. -/
theorem cs1StepSize_pos : 0 < cs1StepSize := by norm_num [cs1StepSize, cs1NumSamples]

/-- Numerical accuracy check `|cs1StepSize - 9.583e-2| < 1e-5` matching `t = 9.583 × 10⁻²`
reported in Section 6.1. -/
theorem cs1StepSize_approx : |cs1StepSize - 9.583e-2| < 1e-5 := by
  norm_num [cs1StepSize, cs1NumSamples]

/-- Inexact gradient stopping tolerance `ε = 10⁻⁶` used in Sections 6.1 and 6.2. -/
@[expose, nolint defsWithUnderscore]
def cs1StopTol : ℝ := 1e-6

/-- Positivity of `cs1StopTol`. -/
theorem cs1StopTol_pos : 0 < cs1StopTol := by norm_num [cs1StopTol]

/-- Adaptive state-tolerance factor `γ₁ = 10⁻³` for Case Study 1 IBFGS.
-/
@[expose, nolint defsWithUnderscore]
def cs1IbfgsGamma1 : ℝ := 1e-3

/-- Adaptive adjoint-tolerance factor `γ₂ = 10⁻³` for Case Study 1 IBFGS. -/
@[expose, nolint defsWithUnderscore]
def cs1IbfgsGamma2 : ℝ := 1e-3

/-- Admissibility of the Section 6.1 experimental parameters on all tested grid sizes
`16 ≤ M ≤ 128`: `0 < cs1StepSize`, `0 < cs1IbfgsGamma1`, `0 < cs1IbfgsGamma2`,
`cs1NumSamples < M + 1`, and invertibility of `odeStateMatrix M caseStudy1ZRef` and
`odeStateMatrix M caseStudy1Z0`. -/
theorem cs1_experiment_admissible {M : ℕ} (hM : 16 ≤ M) :
    0 < cs1StepSize ∧
      0 < cs1IbfgsGamma1 ∧
      0 < cs1IbfgsGamma2 ∧
      cs1NumSamples < M + 1 ∧
      IsUnit (odeStateMatrix M caseStudy1ZRef) ∧
      IsUnit (odeStateMatrix M caseStudy1Z0) :=
  ⟨cs1StepSize_pos, by norm_num [cs1IbfgsGamma1], by norm_num [cs1IbfgsGamma2],
    by dsimp [cs1NumSamples]; omega, caseStudy1ZRef_isUnit (by omega), caseStudy1Z0_isUnit M⟩

/-- Grid-dependent sample count `n_s = 4 (M + 1) + 2` in Case Study 2.
-/
@[expose, nolint defsWithUnderscore]
def cs2NumSamples (M : ℕ) : ℕ := 4 * (M + 1) + 2

/-- Mesh-dependent constant step size `t = 3.5 / (n_s - 2)` in Case Study 2. -/
@[expose, nolint defsWithUnderscore]
def cs2StepSize (M : ℕ) : ℝ := 3.5 / ((cs2NumSamples M : ℝ) - 2)

/-- Simplification `cs2StepSize M = 3.5 / (4 * (M + 1))`. -/
theorem cs2StepSize_eq (M : ℕ) : cs2StepSize M = 3.5 / (4 * ((M : ℝ) + 1)) := by
  rw [cs2StepSize, cs2NumSamples]
  push_cast
  ring_nf

/-- Positivity of `cs2StepSize M` for every `M : ℕ`. -/
theorem cs2StepSize_pos (M : ℕ) : 0 < cs2StepSize M := by
  rw [cs2StepSize_eq]
  positivity

/-- Adaptive state-tolerance factor `γ₁ = 10⁻¹` for Case Study 2 IBFGS.
-/
@[expose, nolint defsWithUnderscore]
def cs2IbfgsGamma1 : ℝ := 1e-1

/-- Adaptive adjoint-tolerance factor `γ₂ = 10⁻¹` for Case Study 2 IBFGS. -/
@[expose, nolint defsWithUnderscore]
def cs2IbfgsGamma2 : ℝ := 1e-1

/-- Admissibility of the Section 6.2 experimental parameters on all tested grid sizes
`16 ≤ M ≤ 128`: `0 < cs2StepSize M`, `0 < cs2IbfgsGamma1`, `0 < cs2IbfgsGamma2`,
`cs2NumSamples M ≤ M * M`, and invertibility of `laplaceStateMatrix M` and
`laplaceStateMatrixFlat M`. -/
theorem cs2_experiment_admissible {M : ℕ} (hM : 16 ≤ M) :
    0 < cs2StepSize M ∧
      0 < cs2IbfgsGamma1 ∧
      0 < cs2IbfgsGamma2 ∧
      cs2NumSamples M ≤ M * M ∧
      IsUnit (laplaceStateMatrix M) ∧
      IsUnit (laplaceStateMatrixFlat M) := by
  refine ⟨cs2StepSize_pos M, by norm_num [cs2IbfgsGamma1], by norm_num [cs2IbfgsGamma2], ?_,
    laplaceStateMatrix_isUnit M, laplaceStateMatrixFlat_isUnit M⟩
  rw [cs2NumSamples]
  nlinarith

end WitnessesAndSetup

end Papers.arxiv_2510_17581

end
