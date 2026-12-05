module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "Solution Theory of
   Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces", arXiv:2503.18656,
   https://arxiv.org/abs/2503.18656. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18656.AdditiveSDE
public import Papers.arxiv_2503_18656.EllipticRegularity

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Policy Iteration in Spectral Barron Spaces (Algorithm 1, Lemma 3.7, Propositions 3.8 & 3.9)

This module formalizes Assumption A (`asp:coef`), the classical linearized and nonlinear HJB
equations (`eq:HJB_qd`, `eq:HJB_equiv`, `eq:lin_HJB`), Lemma 3.7 (`lmm:barron_adm`), Algorithm 1
(`alg:HJB_2nd_ord`), Proposition 3.8 (`prop:ply_iter_spec_barron`), and the sharp repaired
Proposition 3.9 (`prop:bdd_iterates`) together with a genuine spectral-Barron counterexample to
the unguarded boundary case `c = 0`, from Ye Feng and Jianfeng Lu,
*Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
(`arXiv:2503.18656`).

All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_18656.AssumptionA`: standing coefficient assumption (`asp:coef`).
* `Papers.arxiv_2503_18656.IsLinearizedHJBSol`, `Papers.arxiv_2503_18656.IsHJBSol`,
  `Papers.arxiv_2503_18656.optimalFeedbackControl`,
  `Papers.arxiv_2503_18656.isHJBSol_iff_optimalControl`, and
  `Papers.arxiv_2503_18656.isHJBSol_iff_inf`: classical linearized and nonlinear HJB predicates
  and pointwise quadratic minimization equivalence.
* `Papers.arxiv_2503_18656.barronDrift`, `Papers.arxiv_2503_18656.barronRunningCost`,
  `Papers.arxiv_2503_18656.solveLinearizedHJB`, and
  `Papers.arxiv_2503_18656.lmm_barron_adm`: Barron-level linearized HJB solver and Lemma 3.7.
* `Papers.arxiv_2503_18656.policyIterU`, `Papers.arxiv_2503_18656.policyIterV`,
  `Papers.arxiv_2503_18656.vecEvalPi_policyUpdateBarron`, and
  `Papers.arxiv_2503_18656.prop_ply_iter_spec_barron`: Algorithm 1 and Proposition 3.8.
* `Papers.arxiv_2503_18656.propBddIteratesH`, `Papers.arxiv_2503_18656.prop_bdd_iterates`,
  `Papers.arxiv_2503_18656.gammaThreshold`, and
  `Papers.arxiv_2503_18656.exists_large_gamma_bdd_iterates`: Proposition 3.9 (repaired sharp
  form) and explicit large-discount threshold.
* `Papers.arxiv_2503_18656.gaussianBarron` and
  `Papers.arxiv_2503_18656.prop_bdd_iterates_counterexample`: explicit nonzero Gaussian
  spectral Barron element and counterexample to the boundary case `c = 0` of Proposition 3.9.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real Complex ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Matrix

/-! ### Standing Assumption A and Classical HJB Predicates -/

/-- **Assumption A** (`asp:coef`, Section 2): the coefficients `f`, `g`, `ℓ` belong to
`𝓑ˢ(ℝᵈ)` (encoded by their types) and `‖g‖_{𝓑ˢ(ℝᵈ)} > 0`. -/
def AssumptionA {d m : ℕ} {s : ℝ} (_f : Fin d → BarronSpace d s)
    (g : Fin d → Fin m → BarronSpace d s) (_ℓ : BarronSpace d s) : Prop :=
  0 < matNorm g

/-- Characterization of `AssumptionA`. -/
@[simp]
theorem assumptionA_iff {d m : ℕ} {s : ℝ} (f : Fin d → BarronSpace d s)
    (g : Fin d → Fin m → BarronSpace d s) (ℓ : BarronSpace d s) :
    AssumptionA f g ℓ ↔ 0 < matNorm g := by
  rfl

/-- Coordinate-function evaluation `x ↦ (u₁(x), …, u_m(x)) ∈ Fin m → ℝ` of a vector-valued
spectral Barron function `u : Fin m → 𝓑ˢ(ℝᵈ)`. -/
def vecEvalPi {d m : ℕ} {s : ℝ} (u : Fin m → BarronSpace d s) (x : Euc d) : Fin m → ℝ :=
  (vecEval u x).ofLp

/-- Unapplied definitional characterization of `vecEvalPi`. -/
theorem vecEvalPi_def {d m : ℕ} {s : ℝ} (u : Fin m → BarronSpace d s) :
    vecEvalPi u = fun x ↦ (vecEval u x).ofLp := by
  rfl

/-- Coordinate evaluation of `vecEvalPi`. -/
@[simp]
theorem vecEvalPi_apply {d m : ℕ} {s : ℝ} (u : Fin m → BarronSpace d s) (x : Euc d) (j : Fin m) :
    vecEvalPi u x j = (u j).eval x :=
  vecEval_ofLp u x j

/-- Identification of `vecEvalPi u x` with `(vecEval u x).ofLp`. -/
theorem vecEvalPi_eq_ofLp {d m : ℕ} {s : ℝ} (u : Fin m → BarronSpace d s) (x : Euc d) :
    vecEvalPi u x = (vecEval u x).ofLp := by
  rfl

/-- Classical linearized HJB equation (`eq:lin_HJB`, `alg:1_solve_ghjb_2nd`):
`V ∈ C²(ℝᵈ)` and `-γ V(x) + ∇V(x) · (f(x) + g(x) u(x)) + ΔV(x) + ℓ(x) + ‖u(x)‖_R² = 0`
for every `x ∈ ℝᵈ`. -/
def IsLinearizedHJBSol {d m : ℕ} (γ : ℝ)
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) (V : Euc d → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧
  ∀ x : Euc d, -γ * V x + fderiv ℝ V x (controlledDrift f g u x) + laplacian V x +
    ℓ x + dotProduct (u x) (R.mulVec (u x)) = 0

/-- Characterization of `IsLinearizedHJBSol`. -/
@[simp]
theorem isLinearizedHJBSol_iff {d m : ℕ} (γ : ℝ)
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) (V : Euc d → ℝ) :
    IsLinearizedHJBSol γ f g ℓ R u V ↔
      ContDiff ℝ 2 V ∧
      ∀ x : Euc d, -γ * V x + fderiv ℝ V x (controlledDrift f g u x) + laplacian V x +
        ℓ x + dotProduct (u x) (R.mulVec (u x)) = 0 := by
  rfl

/-- Classical HJB equation (`eq:HJB_qd` / `eq:HJB_equiv`, Section 2):
`V ∈ C²(ℝᵈ)` and `-γ V(x) + ∇V(x) · f(x) + ΔV(x) + ℓ(x) - (1/4) (g(x)ᵀ ∇V(x))ᵀ R⁻¹ (g(x)ᵀ ∇V(x))
= 0` for every `x ∈ ℝᵈ`. -/
def IsHJBSol {d m : ℕ} (γ : ℝ)
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (V : Euc d → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧
  ∀ x : Euc d, -γ * V x + fderiv ℝ V x (f x) + laplacian V x + ℓ x +
    (-(1 / 4 : ℝ)) *
      dotProduct (fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j))
        (R⁻¹.mulVec (fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j))) = 0

/-- Characterization of `IsHJBSol`. -/
@[simp]
theorem isHJBSol_iff {d m : ℕ} (γ : ℝ)
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (V : Euc d → ℝ) :
    IsHJBSol γ f g ℓ R V ↔
      ContDiff ℝ 2 V ∧
      ∀ x : Euc d, -γ * V x + fderiv ℝ V x (f x) + laplacian V x + ℓ x +
        (-(1 / 4 : ℝ)) *
          dotProduct (fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j))
            (R⁻¹.mulVec (fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j))) = 0 := by
  rfl

/-- Pointwise optimal feedback control `u*(x) = -(1/2) R⁻¹ (g(x)ᵀ ∇V(x))` associated with `V`. -/
def optimalFeedbackControl {d m : ℕ} (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (V : Euc d → ℝ) (x : Euc d) : Fin m → ℝ :=
  -(1 / 2 : ℝ) •
    R⁻¹.mulVec (fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j))

/-- Unapplied definitional characterization of `optimalFeedbackControl`. -/
theorem optimalFeedbackControl_def {d m : ℕ} (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (V : Euc d → ℝ) :
    optimalFeedbackControl g R V = fun x ↦
      -(1 / 2 : ℝ) •
        R⁻¹.mulVec (fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j)) := by
  rfl

/-- Pointwise evaluation of `optimalFeedbackControl`. -/
@[simp]
theorem optimalFeedbackControl_apply {d m : ℕ} (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (V : Euc d → ℝ) (x : Euc d) :
    optimalFeedbackControl g R V x =
      -(1 / 2 : ℝ) •
        R⁻¹.mulVec (fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j)) := by
  rfl

/-! ### Quadratic Completing-the-Square Identities -/

private lemma fderiv_toLp_mulVec {d m : ℕ} (V : Euc d → ℝ) (M : Matrix (Fin d) (Fin m) ℝ)
    (a : Fin m → ℝ) (x : Euc d) :
    fderiv ℝ V x (WithLp.toLp 2 (M.mulVec a)) =
      dotProduct a (fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ M k j)) := by
  have hvec : WithLp.toLp 2 (M.mulVec a) =
      ∑ j : Fin m, a j • (WithLp.toLp 2 fun k ↦ M k j) := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hvec, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]

private lemma posDef_transpose_eq {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    Rᵀ = R := by
  ext i j
  have h := congrFun (congrFun hR.isHermitian i) j
  simpa [Matrix.conjTranspose] using h

private lemma posDef_mul_inv {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    R * R⁻¹ = 1 :=
  Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR.det_pos.ne')

private lemma posDef_dotProduct_mulVec_comm {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) (a b : Fin m → ℝ) :
    dotProduct a (R.mulVec b) = dotProduct b (R.mulVec a) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm]
  congr 1
  rw [← Matrix.mulVec_transpose, posDef_transpose_eq hR]

private lemma posDef_complete_square {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (v a : Fin m → ℝ) :
    dotProduct a v + dotProduct a (R.mulVec a) =
      dotProduct (a - -(1 / 2 : ℝ) • R⁻¹.mulVec v)
          (R.mulVec (a - -(1 / 2 : ℝ) • R⁻¹.mulVec v)) +
        (-(1 / 4 : ℝ)) * dotProduct v (R⁻¹.mulVec v) := by
  set ustar : Fin m → ℝ := -(1 / 2 : ℝ) • R⁻¹.mulVec v
  have hRu : R.mulVec ustar = -(1 / 2 : ℝ) • v := by
    dsimp only [ustar]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, posDef_mul_inv hR, Matrix.one_mulVec]
  have hquad_sub :
      dotProduct (a - ustar) (R.mulVec (a - ustar)) =
        dotProduct a (R.mulVec a) - 2 * dotProduct a (R.mulVec ustar) +
          dotProduct ustar (R.mulVec ustar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      posDef_dotProduct_mulVec_comm hR ustar a]
    ring
  have hcross : dotProduct a (R.mulVec ustar) = -(1 / 2 : ℝ) * dotProduct a v := by
    rw [hRu, dotProduct_smul, smul_eq_mul]
  have hself : dotProduct ustar (R.mulVec ustar) =
      (1 / 4 : ℝ) * dotProduct v (R⁻¹.mulVec v) := by
    rw [hRu]
    dsimp only [ustar]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]
    ring
  rw [hquad_sub, hcross, hself]
  ring

/-- For `R.PosDef`, the optimal feedback control `u*(x) = -(1/2) R⁻¹ g(x)ᵀ ∇V(x)` achieves the
pointwise global minimum over `a ∈ ℝᵐ` of the Hamiltonian in `eq:HJB_qd`. -/
theorem optimalFeedbackControl_le {d m : ℕ}
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (V : Euc d → ℝ) (x : Euc d) (a : Fin m → ℝ) :
    fderiv ℝ V x (controlledDrift f g (optimalFeedbackControl g R V) x) + ℓ x +
        dotProduct (optimalFeedbackControl g R V x)
          (R.mulVec (optimalFeedbackControl g R V x)) ≤
      fderiv ℝ V x (controlledDrift f g (fun _ ↦ a) x) + ℓ x +
        dotProduct a (R.mulVec a) := by
  set v : Fin m → ℝ := fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j)
  have hu : optimalFeedbackControl g R V x = -(1 / 2 : ℝ) • R⁻¹.mulVec v := rfl
  have hsq_u := posDef_complete_square hR v (-(1 / 2 : ℝ) • R⁻¹.mulVec v)
  have hsq_a := posDef_complete_square hR v a
  have hnonneg : 0 ≤ dotProduct (a - -(1 / 2 : ℝ) • R⁻¹.mulVec v)
      (R.mulVec (a - -(1 / 2 : ℝ) • R⁻¹.mulVec v)) := by
    simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg
      (a - -(1 / 2 : ℝ) • R⁻¹.mulVec v)
  simp only [controlledDrift_apply, map_add, fderiv_toLp_mulVec]
  change fderiv ℝ V x (f x) + dotProduct (optimalFeedbackControl g R V x) v + ℓ x +
      dotProduct (optimalFeedbackControl g R V x) (R.mulVec (optimalFeedbackControl g R V x)) ≤
    fderiv ℝ V x (f x) + dotProduct a v + ℓ x + dotProduct a (R.mulVec a)
  rw [sub_self, zero_dotProduct, zero_add] at hsq_u
  rw [hu]
  linarith

/-- Equivalence between the nonlinear HJB equation (`eq:HJB_equiv`) and the linearized HJB
equation evaluated at the optimal feedback control `u* = -(1/2) R⁻¹ gᵀ ∇V`. -/
theorem isHJBSol_iff_optimalControl {d m : ℕ} (γ : ℝ)
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (V : Euc d → ℝ) :
    IsHJBSol γ f g ℓ R V ↔
      IsLinearizedHJBSol γ f g ℓ R (optimalFeedbackControl g R V) V := by
  simp only [isHJBSol_iff, isLinearizedHJBSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  set v : Fin m → ℝ := fun j ↦ fderiv ℝ V x (WithLp.toLp 2 fun k ↦ g x k j)
  have hu : optimalFeedbackControl g R V x = -(1 / 2 : ℝ) • R⁻¹.mulVec v := rfl
  have hsq := posDef_complete_square hR v (-(1 / 2 : ℝ) • R⁻¹.mulVec v)
  rw [sub_self, zero_dotProduct, zero_add] at hsq
  simp only [controlledDrift_apply, map_add, fderiv_toLp_mulVec]
  change (-γ * V x + fderiv ℝ V x (f x) + laplacian V x + ℓ x +
      (-(1 / 4 : ℝ)) * dotProduct v (R⁻¹.mulVec v) = 0) ↔
    (-γ * V x + (fderiv ℝ V x (f x) + dotProduct (optimalFeedbackControl g R V x) v) +
      laplacian V x + ℓ x +
      dotProduct (optimalFeedbackControl g R V x)
        (R.mulVec (optimalFeedbackControl g R V x)) = 0)
  rw [hu]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsHJBSol` and the pointwise infimum form (`eq:HJB_qd`) of the HJB
equation for positive definite `R`. -/
theorem isHJBSol_iff_inf {d m : ℕ} (γ : ℝ)
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (V : Euc d → ℝ) :
    IsHJBSol γ f g ℓ R V ↔
      ContDiff ℝ 2 V ∧
      ∀ x : Euc d, -γ * V x +
        (⨅ a : Fin m → ℝ,
          (fderiv ℝ V x (controlledDrift f g (fun _ ↦ a) x) + laplacian V x +
            ℓ x + dotProduct a (R.mulVec a))) = 0 := by
  rw [isHJBSol_iff_optimalControl γ f g ℓ hR V, isLinearizedHJBSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  let H : (Fin m → ℝ) → ℝ := fun a ↦
    fderiv ℝ V x (controlledDrift f g (fun _ ↦ a) x) + laplacian V x +
      ℓ x + dotProduct a (R.mulVec a)
  have hmin : IsLeast (Set.range H) (H (optimalFeedbackControl g R V x)) := by
    refine ⟨⟨optimalFeedbackControl g R V x, rfl⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    dsimp only [H]
    have hle := optimalFeedbackControl_le f g ℓ hR V x a
    have hdrift : controlledDrift f g (fun _ ↦ optimalFeedbackControl g R V x) x =
        controlledDrift f g (optimalFeedbackControl g R V) x := by
      simp [controlledDrift_apply]
    rw [hdrift]
    linarith
  have hinf : (⨅ a : Fin m → ℝ, H a) = H (optimalFeedbackControl g R V x) := hmin.csInf_eq
  have hdrift : controlledDrift f g (fun _ ↦ optimalFeedbackControl g R V x) x =
      controlledDrift f g (optimalFeedbackControl g R V) x := by
    simp [controlledDrift_apply]
  change (-γ * V x + fderiv ℝ V x (controlledDrift f g (optimalFeedbackControl g R V) x) +
      laplacian V x + ℓ x +
      dotProduct (optimalFeedbackControl g R V x)
        (R.mulVec (optimalFeedbackControl g R V x)) = 0) ↔
    (-γ * V x + (⨅ a : Fin m → ℝ, H a) = 0)
  rw [hinf]
  dsimp only [H]
  rw [hdrift]
  constructor <;> intro h <;> linarith

/-! ### Barron-Level Drift, Running Cost, and Linearized HJB Solver -/

/-- Closed-loop drift `f + g u` in spectral Barron space `𝓑ˢ(ℝᵈ)` (`s ≥ 0`). -/
def barronDrift {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (u : Fin m → BarronSpace d s) : Fin d → BarronSpace d s :=
  fun k ↦ f k + matVecMul hs g u k

/-- Unapplied definitional characterization of `barronDrift`. -/
theorem barronDrift_def {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (u : Fin m → BarronSpace d s) :
    barronDrift hs f g u = fun k ↦ f k + matVecMul hs g u k := by
  rfl

/-- Componentwise evaluation of `barronDrift`. -/
@[simp]
theorem barronDrift_apply {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (u : Fin m → BarronSpace d s) (k : Fin d) :
    barronDrift hs f g u k = f k + matVecMul hs g u k := by
  rfl

/-- Pointwise evaluation of `barronDrift` matches `controlledDrift`. -/
theorem vecEval_barronDrift {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (u : Fin m → BarronSpace d s) (x : Euc d) :
    vecEval (barronDrift hs f g u) x =
      controlledDrift (vecEval f) (matEval g) (vecEvalPi u) x := by
  ext k
  rw [vecEval_ofLp, barronDrift_apply, BarronSpace.eval_add hs, controlledDrift_apply,
    PiLp.add_apply, vecEval_ofLp]
  congr 1
  have h1 : (matVecMul hs g u k).eval x = (vecEval (matVecMul hs g u) x).ofLp k :=
    (vecEval_ofLp _ x k).symm
  rw [h1, vecEval_matVecMul hs g u x k]
  simp only [Matrix.mulVec, dotProduct, vecEvalPi_apply, vecEval_ofLp]

/-- Spectral Barron norm bound for `barronDrift`:
`‖f + g u‖_{𝓑ˢ} ≤ ‖f‖_{𝓑ˢ} + ‖g‖_{𝓑ˢ} ‖u‖_{𝓑ˢ}`. -/
theorem vecNorm_barronDrift_le {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (u : Fin m → BarronSpace d s) :
    vecNorm (barronDrift hs f g u) ≤ vecNorm f + matNorm g * vecNorm u :=
  (vecNorm_add_le f (matVecMul hs g u)).trans
    (add_le_add_right (vecNorm_matVecMul_le hs g u) (vecNorm f))

/-- Running cost `ℓ + ⟨u, u⟩_R` in spectral Barron space `𝓑ˢ(ℝᵈ)` (`s ≥ 0`). -/
def barronRunningCost {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) : BarronSpace d s :=
  ℓ + quadFormBarron hs R u

/-- Definitional characterization of `barronRunningCost`. -/
theorem barronRunningCost_def {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) :
    barronRunningCost hs ℓ R u = ℓ + quadFormBarron hs R u := by
  rfl

/-- Pointwise evaluation of `barronRunningCost` matches `ℓ(x) + u(x)ᵀ R u(x)`. -/
theorem eval_barronRunningCost {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) (x : Euc d) :
    (barronRunningCost hs ℓ R u).eval x =
      ℓ.eval x + dotProduct (vecEvalPi u x) (R.mulVec (vecEvalPi u x)) := by
  rw [barronRunningCost_def, BarronSpace.eval_add hs, eval_quadFormBarron hs R u x]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, vecEvalPi_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Unique spectral Barron solution `V_u ∈ 𝓑^{s+1}(ℝᵈ)` to the linearized HJB equation
(`eq:lin_HJB`) for `u ∈ 𝓑ˢ(ℝᵈ)` (`s ≥ 1`, `γ > 0`). -/
def solveLinearizedHJB {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) : BarronSpace d (s + 1) :=
  ellipticSolveCLM hs hγ (fun k ↦ -(barronDrift (by linarith) f g u k))
    (barronRunningCost (by linarith) ℓ R u)

/-- Definitional characterization of `solveLinearizedHJB`. -/
theorem solveLinearizedHJB_def {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) :
    solveLinearizedHJB hs hγ f g ℓ R u =
      ellipticSolveCLM hs hγ (fun k ↦ -(barronDrift (by linarith) f g u k))
        (barronRunningCost (by linarith) ℓ R u) := by
  rfl

private lemma vecEval_neg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (b : Fin d → BarronSpace d s)
    (x : Euc d) :
    vecEval (fun k ↦ -(b k)) x = -vecEval b x := by
  ext k
  rw [vecEval_ofLp, PiLp.neg_apply, vecEval_ofLp, BarronSpace.eval_neg hs]

private lemma vecNorm_neg {d : ℕ} {s : ℝ} (b : Fin d → BarronSpace d s) :
    vecNorm (fun k ↦ -(b k)) = vecNorm b := by
  simp only [vecNorm_def, norm_neg]

/-- `solveLinearizedHJB` is a classical solution to the linearized HJB equation (`eq:lin_HJB`). -/
theorem solveLinearizedHJB_isLinearizedHJBSol {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) :
    IsLinearizedHJBSol γ (vecEval f) (matEval g) ℓ.eval R (vecEvalPi u)
      (solveLinearizedHJB hs hγ f g ℓ R u).eval := by
  refine ⟨BarronSpace.contDiff_eval_nat 2 (by linarith : (2 : ℝ) ≤ s + 1) _, fun x ↦ ?_⟩
  have hpde := ellipticSolveCLM_pde hs hγ
    (fun k ↦ -(barronDrift (by linarith) f g u k))
    (barronRunningCost (by linarith) ℓ R u) x
  rw [vecEval_neg (by linarith : 0 ≤ s), map_neg, vecEval_barronDrift,
    eval_barronRunningCost] at hpde
  change -γ * (solveLinearizedHJB hs hγ f g ℓ R u).eval x +
      fderiv ℝ (solveLinearizedHJB hs hγ f g ℓ R u).eval x
        (controlledDrift (vecEval f) (matEval g) (vecEvalPi u) x) +
      laplacian (solveLinearizedHJB hs hγ f g ℓ R u).eval x + ℓ.eval x +
      dotProduct (vecEvalPi u x) (R.mulVec (vecEvalPi u x)) = 0
  rw [solveLinearizedHJB_def]
  linarith

/-- Uniqueness of classical solutions in `𝓑^{s+1}(ℝᵈ)` to the linearized HJB equation. -/
theorem solveLinearizedHJB_unique {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) {V : BarronSpace d (s + 1)}
    (hV : IsLinearizedHJBSol γ (vecEval f) (matEval g) ℓ.eval R (vecEvalPi u)
      V.eval) :
    V = solveLinearizedHJB hs hγ f g ℓ R u := by
  rw [solveLinearizedHJB_def]
  refine ellipticSolveCLM_unique hs hγ (fun k ↦ -(barronDrift (by linarith) f g u k))
    (barronRunningCost (by linarith) ℓ R u) fun x ↦ ?_
  rw [vecEval_neg (by linarith : 0 ≤ s), map_neg, vecEval_barronDrift, eval_barronRunningCost]
  linarith [hV.2 x]

/-! ### Lemma 3.7 (`lmm:barron_adm`) -/

/-- Every spectral Barron feedback control `u ∈ 𝓑ˢ(ℝᵈ)` (`s ≥ 1`) is admissible in the sense of
Definition 2 (`def:adm_fd`). -/
theorem isAdmissibleFeedbackControl_barron {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) :
    IsAdmissibleFeedbackControl γ (vecEval f) (matEval g) ℓ.eval R
      (vecEvalPi u) := by
  have hs0 : 0 ≤ s := by linarith
  have hgn : ∀ i j, ‖g i j‖ ≤ matNorm g := fun i j ↦ by
    rw [matNorm_def]
    exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (g i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (g r k))
        (Finset.mem_univ i))
  have hun : ∀ j, ‖u j‖ ≤ vecNorm u := fun j ↦ by
    rw [vecNorm_def]
    exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (u k)) (Finset.mem_univ j)
  refine isAdmissibleFeedbackControl_of_bounded_lipschitz hγ
    (L_f := ⟨vecNorm f, vecNorm_nonneg f⟩)
    (L_g := ⟨matNorm g, matNorm_nonneg g⟩)
    (L_u := ⟨vecNorm u, vecNorm_nonneg u⟩)
    (M_g := matNorm g) (M_u := vecNorm u) (M_ℓ := ‖ℓ‖)
    (BarronSpace.lipschitzWith_vecEval hs f)
    (fun i j ↦ by
      have heq : (fun z ↦ matEval g z i j) = (g i j).eval :=
        funext fun z ↦ matEval_apply g z i j
      rw [heq]
      exact (BarronSpace.lipschitzWith_eval_of_one_le hs (g i j)).weaken (hgn i j))
    (fun i j z ↦ by
      rw [matEval_apply]
      exact (BarronSpace.prop_barron_embed_linfty hs0 (g i j) z).trans (hgn i j))
    (fun j ↦ by
      have heq : (fun z ↦ vecEvalPi u z j) = (u j).eval :=
        funext fun z ↦ vecEvalPi_apply u z j
      rw [heq]
      exact (BarronSpace.lipschitzWith_eval_of_one_le hs (u j)).weaken (hun j))
    (fun j z ↦ by
      rw [vecEvalPi_apply]
      exact (BarronSpace.prop_barron_embed_linfty hs0 (u j) z).trans (hun j))
    (BarronSpace.continuous_eval hs0 ℓ)
    (BarronSpace.prop_barron_embed_linfty hs0 ℓ)

/-- Probabilistic Feynman–Kac representation of the linearized HJB solution:
`V_u(x) = J(x, u)` for every `x ∈ ℝᵈ` (`lmm:barron_adm`). -/
theorem solveLinearizedHJB_eq_cost {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) (x : Euc d) :
    (solveLinearizedHJB hs hγ f g ℓ R u).eval x =
      costFunctional γ ℓ.eval R (vecEvalPi u)
        (sdeSol d (controlledDrift (vecEval f) (matEval g) (vecEvalPi u)) x) := by
  set V := solveLinearizedHJB hs hγ f g ℓ R u
  have hb_eq : controlledDrift (vecEval f) (matEval g) (vecEvalPi u) =
      vecEval (barronDrift (by linarith) f g u) :=
    funext fun z ↦ (vecEval_barronDrift (by linarith) f g u z).symm
  have hb_lip : LipschitzWith ⟨vecNorm (barronDrift (by linarith) f g u), vecNorm_nonneg _⟩
      (controlledDrift (vecEval f) (matEval g) (vecEvalPi u)) := by
    rw [hb_eq]
    exact BarronSpace.lipschitzWith_vecEval hs (barronDrift (by linarith) f g u)
  have hb_bdd : ∀ z, ‖controlledDrift (vecEval f) (matEval g) (vecEvalPi u) z‖ ≤
      vecNorm (barronDrift (by linarith) f g u) := fun z ↦ by
    rw [hb_eq]
    exact norm_vecEval_le_vecNorm (by linarith) _ z
  have hsol := solveLinearizedHJB_isLinearizedHJBSol hs hγ f g ℓ R u
  rw [costFunctional_apply]
  refine feynmanKac_eq_of_pde_eq hb_lip hb_bdd hγ hsol.1
    (BarronSpace.prop_barron_embed_linfty (by linarith : 0 ≤ s + 1) V)
    (BarronSpace.norm_fderiv_eval_le (by linarith : 0 ≤ s) V)
    (BarronSpace.norm_fderiv_fderiv_eval_le_of_two_le (by linarith : (2 : ℝ) ≤ s + 1) V)
    (r := fun z ↦ ℓ.eval z + dotProduct (vecEvalPi u z) (R.mulVec (vecEvalPi u z)))
    (fun z ↦ ?_) x
  have hz := hsol.2 z
  rw [laplacian_def] at hz
  linarith

/-- **Lemma 3.7** (`lmm:barron_adm`): for `s ≥ 1`, `γ > 0`, and `u ∈ 𝓑ˢ(ℝᵈ)`, `u` is an admissible
feedback control, the linearized HJB equation (`eq:lin_HJB`) admits a unique solution
`V_u ∈ 𝓑^{s+1}(ℝᵈ)` (given by `solveLinearizedHJB`), and `V_u(x) = J(x, u)` for all `x ∈ ℝᵈ`. -/
theorem lmm_barron_adm {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) :
    IsAdmissibleFeedbackControl γ (vecEval f) (matEval g) ℓ.eval R
        (vecEvalPi u) ∧
      (∃! V : BarronSpace d (s + 1),
        IsLinearizedHJBSol γ (vecEval f) (matEval g) ℓ.eval R (vecEvalPi u)
          V.eval) ∧
      ∀ x : Euc d, (solveLinearizedHJB hs hγ f g ℓ R u).eval x =
        costFunctional γ ℓ.eval R (vecEvalPi u)
          (sdeSol d
            (controlledDrift (vecEval f) (matEval g) (vecEvalPi u)) x) :=
  ⟨isAdmissibleFeedbackControl_barron hs hγ f g ℓ R u,
    ⟨solveLinearizedHJB hs hγ f g ℓ R u,
      solveLinearizedHJB_isLinearizedHJBSol hs hγ f g ℓ R u,
      fun _ hV ↦ solveLinearizedHJB_unique hs hγ f g ℓ R u hV⟩,
    solveLinearizedHJB_eq_cost hs hγ f g ℓ R u⟩

/-! ### Algorithm 1 (`alg:HJB_2nd_ord`) and Proposition 3.8 (`prop:ply_iter_spec_barron`) -/

/-- Policy iteration control sequence `{u^{(i)}} ⊂ 𝓑ˢ(ℝᵈ)` generated by Algorithm 1
(`alg:HJB_2nd_ord`). -/
def policyIterU {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → BarronSpace d s) : ℕ → (Fin m → BarronSpace d s)
  | 0 => u₀
  | i + 1 =>
      policyUpdateBarron (by linarith) R g
        (solveLinearizedHJB hs hγ f g ℓ R (policyIterU hs hγ f g ℓ R u₀ i))

/-- Initial iterate of `policyIterU`. -/
@[simp]
theorem policyIterU_zero {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → BarronSpace d s) :
    policyIterU hs hγ f g ℓ R u₀ 0 = u₀ := by
  rfl

/-- Step recurrence of `policyIterU`. -/
@[simp]
theorem policyIterU_succ {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → BarronSpace d s) (i : ℕ) :
    policyIterU hs hγ f g ℓ R u₀ (i + 1) =
      policyUpdateBarron (by linarith) R g
        (solveLinearizedHJB hs hγ f g ℓ R (policyIterU hs hγ f g ℓ R u₀ i)) := by
  rfl

/-- Policy iteration value-function sequence `{V^{(i)}} ⊂ 𝓑^{s+1}(ℝᵈ)` generated by Algorithm 1
(`alg:HJB_2nd_ord`). -/
def policyIterV {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → BarronSpace d s) (i : ℕ) : BarronSpace d (s + 1) :=
  solveLinearizedHJB hs hγ f g ℓ R (policyIterU hs hγ f g ℓ R u₀ i)

/-- Unapplied definitional characterization of `policyIterV`. -/
theorem policyIterV_def {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → BarronSpace d s) :
    policyIterV hs hγ f g ℓ R u₀ =
      fun i ↦ solveLinearizedHJB hs hγ f g ℓ R (policyIterU hs hγ f g ℓ R u₀ i) := by
  rfl

/-- Pointwise evaluation of `policyIterV`. -/
@[simp]
theorem policyIterV_apply {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → BarronSpace d s) (i : ℕ) :
    policyIterV hs hγ f g ℓ R u₀ i =
      solveLinearizedHJB hs hγ f g ℓ R (policyIterU hs hγ f g ℓ R u₀ i) := by
  rfl

/-- Pointwise algebraic identity for the Barron policy improvement operator
(`alg:2_update_ctrl_2nd`): `(policyUpdateBarron hs R g V)(x) = -(1/2) R⁻¹ (g(x)ᵀ ∇V(x))`. -/
theorem vecEvalPi_policyUpdateBarron {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (R : Matrix (Fin m) (Fin m) ℝ) (g : Fin d → Fin m → BarronSpace d s)
    (V : BarronSpace d (s + 1)) (x : Euc d) :
    vecEvalPi (policyUpdateBarron hs R g V) x =
      -(1 / 2 : ℝ) •
        R⁻¹.mulVec (fun j ↦ fderiv ℝ V.eval x (WithLp.toLp 2 fun k ↦ (g k j).eval x)) := by
  ext i
  rw [vecEvalPi_apply, policyUpdateBarron_apply, BarronSpace.eval_smul hs, eval_sum hs]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BarronSpace.eval_smul hs, eval_sum hs, BarronSpace.fderiv_eval_apply hs V x]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [BarronSpace.eval_mul hs]

/-- Coordinatewise `vecEval` form of `vecEvalPi_policyUpdateBarron`. -/
theorem vecEval_policyUpdateBarron {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (R : Matrix (Fin m) (Fin m) ℝ) (g : Fin d → Fin m → BarronSpace d s)
    (V : BarronSpace d (s + 1)) (x : Euc d) :
    (vecEval (policyUpdateBarron hs R g V) x).ofLp =
      -(1 / 2 : ℝ) •
        R⁻¹.mulVec (fun j ↦ fderiv ℝ V.eval x (WithLp.toLp 2 fun k ↦ (g k j).eval x)) :=
  vecEvalPi_policyUpdateBarron hs R g V x

/-- One-step pointwise monotonicity of policy iteration (`prop:ply_iter_spec_barron`):
`V^{(i+1)}(x) ≤ V^{(i)}(x)` for every `x ∈ ℝᵈ` and `i ∈ ℕ`. -/
theorem policyIterV_succ_le {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (u₀ : Fin m → BarronSpace d s) (x : Euc d) (i : ℕ) :
    (policyIterV hs hγ f g ℓ R u₀ (i + 1)).eval x ≤
      (policyIterV hs hγ f g ℓ R u₀ i).eval x := by
  set u_i := policyIterU hs hγ f g ℓ R u₀ i
  set u_next := policyIterU hs hγ f g ℓ R u₀ (i + 1)
  set V_i := solveLinearizedHJB hs hγ f g ℓ R u_i
  set V_next := solveLinearizedHJB hs hγ f g ℓ R u_next
  change V_next.eval x ≤ V_i.eval x
  set b_next := controlledDrift (vecEval f) (matEval g) (vecEvalPi u_next)
  have hb_eq : b_next = vecEval (barronDrift (by linarith) f g u_next) :=
    funext fun z ↦ (vecEval_barronDrift (by linarith) f g u_next z).symm
  have hb_lip : LipschitzWith ⟨vecNorm (barronDrift (by linarith) f g u_next), vecNorm_nonneg _⟩
      b_next := by
    rw [hb_eq]
    exact BarronSpace.lipschitzWith_vecEval hs _
  have hb_bdd : ∀ z, ‖b_next z‖ ≤ vecNorm (barronDrift (by linarith) f g u_next) := fun z ↦ by
    rw [hb_eq]
    exact norm_vecEval_le_vecNorm (by linarith) _ z
  have hsol_i := solveLinearizedHJB_isLinearizedHJBSol hs hγ f g ℓ R u_i
  have hsol_next := solveLinearizedHJB_isLinearizedHJBSol hs hγ f g ℓ R u_next
  obtain ⟨hinner_i, houter_i, hfk_i⟩ := feynmanKac_identity hb_lip hb_bdd hγ hsol_i.1
    (BarronSpace.prop_barron_embed_linfty (by linarith : 0 ≤ s + 1) V_i)
    (BarronSpace.norm_fderiv_eval_le (by linarith : 0 ≤ s) V_i)
    (BarronSpace.norm_fderiv_fderiv_eval_le_of_two_le (by linarith : (2 : ℝ) ≤ s + 1) V_i) x
  obtain ⟨hinner_n, houter_n, hfk_n⟩ := feynmanKac_identity hb_lip hb_bdd hγ hsol_next.1
    (BarronSpace.prop_barron_embed_linfty (by linarith : 0 ≤ s + 1) V_next)
    (BarronSpace.norm_fderiv_eval_le (by linarith : 0 ≤ s) V_next)
    (BarronSpace.norm_fderiv_fderiv_eval_le_of_two_le (by linarith : (2 : ℝ) ≤ s + 1) V_next) x
  have hgen_le : ∀ z : Euc d,
      -γ * V_i.eval z + fderiv ℝ V_i.eval z (b_next z) +
          ∑ k : Fin d, fderiv ℝ (fderiv ℝ V_i.eval) z
            (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) ≤
        -γ * V_next.eval z + fderiv ℝ V_next.eval z (b_next z) +
          ∑ k : Fin d, fderiv ℝ (fderiv ℝ V_next.eval) z
            (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
    intro z
    have hpde_i := hsol_i.2 z
    have hpde_n := hsol_next.2 z
    rw [laplacian_def] at hpde_i hpde_n
    have hopt_eq : vecEvalPi u_next z = optimalFeedbackControl (matEval g) R V_i.eval z := by
      change vecEvalPi (policyUpdateBarron (by linarith) R g V_i) z = _
      rw [vecEvalPi_policyUpdateBarron, optimalFeedbackControl_apply]
      simp only [matEval_apply]
    have hmin := optimalFeedbackControl_le (vecEval f) (matEval g) ℓ.eval hR
      V_i.eval z (vecEvalPi u_i z)
    have hdrift_n :
        controlledDrift (vecEval f) (matEval g)
          (optimalFeedbackControl (matEval g) R V_i.eval) z = b_next z := by
      simp [b_next, controlledDrift_apply, hopt_eq]
    have hdrift_i :
        controlledDrift (vecEval f) (matEval g) (fun _ ↦ vecEvalPi u_i z) z =
          controlledDrift (vecEval f) (matEval g) (vecEvalPi u_i) z := by
      simp [controlledDrift_apply]
    rw [hdrift_n, hdrift_i, ← hopt_eq] at hmin
    change -γ * V_i.eval z + fderiv ℝ V_i.eval z (b_next z) +
        ∑ k : Fin d, fderiv ℝ (fderiv ℝ V_i.eval) z
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) ≤
      -γ * V_next.eval z + fderiv ℝ V_next.eval z (b_next z) +
        ∑ k : Fin d, fderiv ℝ (fderiv ℝ V_next.eval) z
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
    linarith
  have hint_le :
      (∫ ω, (∫ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) *
          (-γ * V_i.eval (sdeSol d b_next x t ω) +
            fderiv ℝ V_i.eval (sdeSol d b_next x t ω) (b_next (sdeSol d b_next x t ω)) +
            ∑ k : Fin d, fderiv ℝ (fderiv ℝ V_i.eval) (sdeSol d b_next x t ω)
              (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∂TauCeti.nnvolume)
        ∂(multiWienerMeasure (Fin d))) ≤
      ∫ ω, (∫ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) *
          (-γ * V_next.eval (sdeSol d b_next x t ω) +
            fderiv ℝ V_next.eval (sdeSol d b_next x t ω) (b_next (sdeSol d b_next x t ω)) +
            ∑ k : Fin d, fderiv ℝ (fderiv ℝ V_next.eval) (sdeSol d b_next x t ω)
              (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∂TauCeti.nnvolume)
        ∂(multiWienerMeasure (Fin d)) :=
    integral_mono houter_i houter_n fun ω ↦
      integral_mono (hinner_i ω) (hinner_n ω) fun t ↦
        mul_le_mul_of_nonneg_left (hgen_le (sdeSol d b_next x t ω)) (Real.exp_nonneg _)
  rw [← hfk_i, ← hfk_n] at hint_le
  linarith

/-- For every `x ∈ ℝᵈ`, the policy iteration value sequence `i ↦ V^{(i)}(x)` is antitone. -/
theorem antitone_policyIterV_eval {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (u₀ : Fin m → BarronSpace d s) (x : Euc d) :
    Antitone (fun i : ℕ ↦ (policyIterV hs hγ f g ℓ R u₀ i).eval x) :=
  antitone_nat_of_succ_le (policyIterV_succ_le hs hγ f g ℓ hR u₀ x)

/-- **Proposition 3.8** (`prop:ply_iter_spec_barron`): for `s ≥ 1`, `γ > 0`, `R.PosDef`, and
`u₀ ∈ 𝓑ˢ(ℝᵈ)`, Algorithm 1 generates sequences `{u^{(i)}} ⊂ 𝓑ˢ(ℝᵈ)` and
`{V^{(i)}} ⊂ 𝓑^{s+1}(ℝᵈ)` such that every `u^{(i)}` is admissible, every `V^{(i)}` solves the
linearized HJB equation (`alg:1_solve_ghjb_2nd`), every step satisfies the policy improvement
identity (`alg:2_update_ctrl_2nd`), and `{V^{(i)}(x)}` is pointwise decreasing in `i`. -/
theorem prop_ply_iter_spec_barron {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (u₀ : Fin m → BarronSpace d s) :
    (∀ i : ℕ,
      IsAdmissibleFeedbackControl γ (vecEval f) (matEval g) ℓ.eval R
        (vecEvalPi (policyIterU hs hγ f g ℓ R u₀ i))) ∧
    (∀ i : ℕ,
      IsLinearizedHJBSol γ (vecEval f) (matEval g) ℓ.eval R
        (vecEvalPi (policyIterU hs hγ f g ℓ R u₀ i))
        (policyIterV hs hγ f g ℓ R u₀ i).eval) ∧
    (∀ (i : ℕ) (x : Euc d),
      vecEvalPi (policyIterU hs hγ f g ℓ R u₀ (i + 1)) x =
        -(1 / 2 : ℝ) •
          R⁻¹.mulVec (fun j ↦ fderiv ℝ (policyIterV hs hγ f g ℓ R u₀ i).eval x
            (WithLp.toLp 2 fun k ↦ (g k j).eval x))) ∧
    (∀ x : Euc d, Antitone (fun i : ℕ ↦ (policyIterV hs hγ f g ℓ R u₀ i).eval x)) :=
  ⟨fun i ↦ isAdmissibleFeedbackControl_barron hs hγ f g ℓ R (policyIterU hs hγ f g ℓ R u₀ i),
    fun i ↦ solveLinearizedHJB_isLinearizedHJBSol hs hγ f g ℓ R (policyIterU hs hγ f g ℓ R u₀ i),
    fun i x ↦ vecEvalPi_policyUpdateBarron (by linarith) R g (policyIterV hs hγ f g ℓ R u₀ i) x,
    antitone_policyIterV_eval hs hγ f g ℓ hR u₀⟩

/-! ### Proposition 3.9 (`prop:bdd_iterates`) — Sharp Repaired Form -/

/-- Auxiliary rational iteration map `h(x) = (a + b x²) / (c - d x)` from Proposition 3.9. -/
def propBddIteratesH (a b c d_coef x : ℝ) : ℝ :=
  (a + b * x ^ 2) / (c - d_coef * x)

/-- Unapplied definitional characterization of `propBddIteratesH`. -/
theorem propBddIteratesH_def (a b c d_coef : ℝ) :
    propBddIteratesH a b c d_coef = fun x ↦ (a + b * x ^ 2) / (c - d_coef * x) := by
  rfl

/-- Pointwise evaluation of `propBddIteratesH`. -/
@[simp]
theorem propBddIteratesH_apply (a b c d_coef x : ℝ) :
    propBddIteratesH a b c d_coef x = (a + b * x ^ 2) / (c - d_coef * x) := by
  rfl

/-- Sharp algebraic fixed-point and invariance lemma for `h(x) = (a + b x²) / (c - d x)`. -/
theorem propBddIterates_fixedPoint {a b c d_coef : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d_coef)
    (hdisc : 4 * a * (b + d_coef) ≤ c ^ 2) :
    let x₀ : ℝ := (c + Real.sqrt (c ^ 2 - 4 * a * (b + d_coef))) / (2 * (b + d_coef))
    0 < x₀ ∧ x₀ < c / d_coef ∧ propBddIteratesH a b c d_coef x₀ = x₀ ∧
      ∀ x : ℝ, 0 ≤ x → x < x₀ →
        0 ≤ propBddIteratesH a b c d_coef x ∧ propBddIteratesH a b c d_coef x < x₀ := by
  intro x₀
  have hbd_pos : 0 < b + d_coef := add_pos hb hd
  have hsqrt_nonneg : 0 ≤ Real.sqrt (c ^ 2 - 4 * a * (b + d_coef)) := Real.sqrt_nonneg _
  have hx₀_pos : 0 < x₀ := div_pos (by linarith) (by positivity)
  have hsqrt_le : Real.sqrt (c ^ 2 - 4 * a * (b + d_coef)) ≤ c := by
    calc Real.sqrt (c ^ 2 - 4 * a * (b + d_coef))
        ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = c := Real.sqrt_sq hc.le
  have hx₀_lt : x₀ < c / d_coef := by
    have h1 : x₀ ≤ c / (b + d_coef) := by
      dsimp only [x₀]
      rw [div_le_div_iff₀ (by positivity) hbd_pos]
      nlinarith
    have h2 : c / (b + d_coef) < c / d_coef :=
      div_lt_div_of_pos_left hc hd (by linarith)
    exact lt_of_le_of_lt h1 h2
  have hden₀ : 0 < c - d_coef * x₀ := by
    have hmul : d_coef * x₀ < c := (lt_div_iff₀' hd).mp hx₀_lt
    linarith
  have hfix : propBddIteratesH a b c d_coef x₀ = x₀ := by
    rw [propBddIteratesH_apply, div_eq_iff hden₀.ne']
    set r : ℝ := Real.sqrt (c ^ 2 - 4 * a * (b + d_coef))
    have hr_sq : r ^ 2 = c ^ 2 - 4 * a * (b + d_coef) := Real.sq_sqrt (sub_nonneg.mpr hdisc)
    have hquad : (b + d_coef) * x₀ ^ 2 - c * x₀ + a = 0 := by
      change (b + d_coef) * ((c + r) / (2 * (b + d_coef))) ^ 2 -
        c * ((c + r) / (2 * (b + d_coef))) + a = 0
      field_simp [hbd_pos.ne']
      nlinarith
    nlinarith
  refine ⟨hx₀_pos, hx₀_lt, hfix, fun x hx0 hxx₀ ↦ ?_⟩
  have hdenx : 0 < c - d_coef * x := by nlinarith
  refine ⟨div_nonneg (by positivity) hdenx.le, ?_⟩
  rw [← hfix, propBddIteratesH_apply, propBddIteratesH_apply, div_lt_div_iff₀ hdenx hden₀]
  have hdiff : (a + b * x₀ ^ 2) * (c - d_coef * x) - (a + b * x ^ 2) * (c - d_coef * x₀) =
      (x₀ - x) * (a * d_coef + b * (c * x + (c - d_coef * x) * x₀)) := by
    ring
  have hpos_factor : 0 < a * d_coef + b * (c * x + (c - d_coef * x) * x₀) := by
    have h1 : 0 ≤ a * d_coef := mul_nonneg ha hd.le
    have h2 : 0 ≤ c * x := mul_nonneg hc.le hx0
    have h3 : 0 < (c - d_coef * x) * x₀ := mul_pos hdenx hx₀_pos
    nlinarith
  have hprod : 0 < (x₀ - x) * (a * d_coef + b * (c * x + (c - d_coef * x) * x₀)) :=
    mul_pos (sub_pos.mpr hxx₀) hpos_factor
  linarith

/-- **Proposition 3.9** (`prop:bdd_iterates`, sharp repaired form): under `s ≥ 1`, `γ > 0`,
Assumption A (`0 < matNorm g`), constants `C_R1, C_R2 > 0` satisfying Lemmas 3.5 and 3.6, the
large-discount inequality (`asp:large_gamma`), and the sharp non-degeneracy condition
`0 < 2 * (√(1 + γ) - 1) - ‖f‖_{𝓑ˢ}`, there exists a fixed point `x₀ ∈ (0, c / d)` of `h` such
that for every initial control `u₀ ∈ 𝓑ˢ(ℝᵈ)` with `‖u₀‖_{𝓑ˢ} < x₀`, the iterates of Algorithm 1
satisfy `‖u^{(i)}‖_{𝓑ˢ} < x₀` and `‖V^{(i)}‖_{𝓑^{s+1}} ≤ (C_{R,2} ‖g‖_{𝓑ˢ})⁻¹ x₀` for all `i`. -/
theorem prop_bdd_iterates {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (hg : 0 < matNorm g)
    {C_R1 C_R2 : ℝ} (hC1 : 0 < C_R1) (hC2 : 0 < C_R2)
    (hquad : ∀ u : Fin m → BarronSpace d s,
      ‖quadFormBarron (by linarith) R u‖ ≤ C_R1 * (vecNorm u) ^ 2)
    (hupd : ∀ V : BarronSpace d (s + 1),
      vecNorm (policyUpdateBarron (by linarith) R g V) ≤ C_R2 * matNorm g * ‖V‖)
    (hlarge : vecNorm f + 2 * matNorm g * Real.sqrt ‖ℓ‖ *
      Real.sqrt (C_R1 * C_R2 ^ 2 + C_R2) ≤ 2 * (Real.sqrt (1 + γ) - 1))
    (hc_pos : 0 < 2 * (Real.sqrt (1 + γ) - 1) - vecNorm f) :
    let a : ℝ := C_R2 * matNorm g * ‖ℓ‖
    let b : ℝ := C_R1 * C_R2 * matNorm g
    let c : ℝ := 2 * (Real.sqrt (1 + γ) - 1) - vecNorm f
    let d_coef : ℝ := matNorm g
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < c / d_coef ∧ propBddIteratesH a b c d_coef x₀ = x₀ ∧
      ∀ u₀ : Fin m → BarronSpace d s, vecNorm u₀ < x₀ →
        (∀ i : ℕ, vecNorm (policyIterU hs hγ f g ℓ R u₀ i) < x₀) ∧
        (∀ i : ℕ, ‖policyIterV hs hγ f g ℓ R u₀ i‖ ≤ (C_R2 * matNorm g)⁻¹ * x₀) ∧
        (⨆ i : ℕ, vecNorm (policyIterU hs hγ f g ℓ R u₀ i)) ≤ x₀ ∧
        (⨆ i : ℕ, ‖policyIterV hs hγ f g ℓ R u₀ i‖) ≤ (C_R2 * matNorm g)⁻¹ * x₀ := by
  intro a b c d_coef
  have ha : 0 ≤ a := by positivity
  have hb : 0 < b := by positivity
  have hdisc : 4 * a * (b + d_coef) ≤ c ^ 2 := by
    have hle : 2 * matNorm g * Real.sqrt ‖ℓ‖ * Real.sqrt (C_R1 * C_R2 ^ 2 + C_R2) ≤ c := by
      dsimp only [c]; linarith
    have hsq : (2 * matNorm g * Real.sqrt ‖ℓ‖ * Real.sqrt (C_R1 * C_R2 ^ 2 + C_R2)) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have hℓ_sq : (Real.sqrt ‖ℓ‖) ^ 2 = ‖ℓ‖ := Real.sq_sqrt (norm_nonneg ℓ)
    have hC_sq : (Real.sqrt (C_R1 * C_R2 ^ 2 + C_R2)) ^ 2 = C_R1 * C_R2 ^ 2 + C_R2 :=
      Real.sq_sqrt (by positivity)
    have heq : (2 * matNorm g * Real.sqrt ‖ℓ‖ * Real.sqrt (C_R1 * C_R2 ^ 2 + C_R2)) ^ 2 =
        4 * a * (b + d_coef) := by
      calc (2 * matNorm g * Real.sqrt ‖ℓ‖ * Real.sqrt (C_R1 * C_R2 ^ 2 + C_R2)) ^ 2
          = 4 * (matNorm g) ^ 2 * (Real.sqrt ‖ℓ‖) ^ 2 *
              (Real.sqrt (C_R1 * C_R2 ^ 2 + C_R2)) ^ 2 := by ring
        _ = 4 * (matNorm g) ^ 2 * ‖ℓ‖ * (C_R1 * C_R2 ^ 2 + C_R2) := by rw [hℓ_sq, hC_sq]
        _ = 4 * a * (b + d_coef) := by dsimp only [a, b, d_coef]; ring
    linarith
  obtain ⟨hx₀_pos, hx₀_lt, hfix, hmono⟩ := propBddIterates_fixedPoint ha hb hc_pos hg hdisc
  set x₀ : ℝ := (c + Real.sqrt (c ^ 2 - 4 * a * (b + d_coef))) / (2 * (b + d_coef))
  refine ⟨x₀, hx₀_pos, hx₀_lt, hfix, fun u₀ hu₀ ↦ ?_⟩
  have hstepV : ∀ u : Fin m → BarronSpace d s, vecNorm u < x₀ →
      ‖solveLinearizedHJB hs hγ f g ℓ R u‖ ≤
        (C_R2 * matNorm g)⁻¹ * propBddIteratesH a b c d_coef (vecNorm u) := by
    intro u hu
    have hdu : d_coef * vecNorm u < c := by
      have hx_mul : d_coef * x₀ < c := (lt_div_iff₀' hg).mp hx₀_lt
      nlinarith
    have hden_pos : 0 < c - d_coef * vecNorm u := sub_pos.mpr hdu
    have hdrift_le : vecNorm (fun k ↦ -(barronDrift (by linarith) f g u k)) ≤
        vecNorm f + matNorm g * vecNorm u := by
      rw [vecNorm_neg]
      exact vecNorm_barronDrift_le (by linarith) f g u
    have hsmall : vecNorm (fun k ↦ -(barronDrift (by linarith) f g u k)) <
        2 * (Real.sqrt (1 + γ) - 1) := by
      dsimp only [c, d_coef] at hdu
      linarith
    have hsharp := norm_ellipticSolveCLM_sharp_le hs hγ
      (fun k ↦ -(barronDrift (by linarith) f g u k)) hsmall
      (barronRunningCost (by linarith) ℓ R u)
    have hnum : ‖barronRunningCost (by linarith) ℓ R u‖ ≤ ‖ℓ‖ + C_R1 * (vecNorm u) ^ 2 :=
      (norm_add_le ℓ (quadFormBarron (by linarith) R u)).trans
        (add_le_add_right (hquad u) ‖ℓ‖)
    have hden_ge : c - d_coef * vecNorm u ≤
        2 * (Real.sqrt (1 + γ) - 1) - vecNorm (fun k ↦ -(barronDrift (by linarith) f g u k)) := by
      dsimp only [c, d_coef]
      linarith
    have hCg_pos : 0 < C_R2 * matNorm g := mul_pos hC2 hg
    calc ‖solveLinearizedHJB hs hγ f g ℓ R u‖
        ≤ ‖barronRunningCost (by linarith) ℓ R u‖ /
            (2 * (Real.sqrt (1 + γ) - 1) -
              vecNorm (fun k ↦ -(barronDrift (by linarith) f g u k))) := hsharp
      _ ≤ (‖ℓ‖ + C_R1 * (vecNorm u) ^ 2) / (c - d_coef * vecNorm u) :=
          div_le_div₀ (by positivity) hnum hden_pos hden_ge
      _ = (C_R2 * matNorm g)⁻¹ * propBddIteratesH a b c d_coef (vecNorm u) := by
          rw [propBddIteratesH_apply]
          dsimp only [a, b]
          field_simp [hCg_pos.ne', hden_pos.ne']
  have hu_bound : ∀ i : ℕ, vecNorm (policyIterU hs hγ f g ℓ R u₀ i) < x₀ := by
    intro i
    induction i with
    | zero => simpa using hu₀
    | succ i ih =>
      have hCg_pos : 0 < C_R2 * matNorm g := mul_pos hC2 hg
      have hV := hstepV (policyIterU hs hγ f g ℓ R u₀ i) ih
      have hh := (hmono (vecNorm (policyIterU hs hγ f g ℓ R u₀ i)) (vecNorm_nonneg _) ih).2
      calc vecNorm (policyIterU hs hγ f g ℓ R u₀ (i + 1))
          ≤ C_R2 * matNorm g *
              ‖solveLinearizedHJB hs hγ f g ℓ R (policyIterU hs hγ f g ℓ R u₀ i)‖ := hupd _
        _ ≤ C_R2 * matNorm g *
              ((C_R2 * matNorm g)⁻¹ *
                propBddIteratesH a b c d_coef (vecNorm (policyIterU hs hγ f g ℓ R u₀ i))) :=
            mul_le_mul_of_nonneg_left hV hCg_pos.le
        _ = propBddIteratesH a b c d_coef (vecNorm (policyIterU hs hγ f g ℓ R u₀ i)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hCg_pos.ne', one_mul]
        _ < x₀ := hh
  have hV_bound : ∀ i : ℕ, ‖policyIterV hs hγ f g ℓ R u₀ i‖ ≤ (C_R2 * matNorm g)⁻¹ * x₀ := by
    intro i
    have hui := hu_bound i
    have hV := hstepV (policyIterU hs hγ f g ℓ R u₀ i) hui
    have hh := (hmono (vecNorm (policyIterU hs hγ f g ℓ R u₀ i)) (vecNorm_nonneg _) hui).2
    have hCg_inv_nonneg : 0 ≤ (C_R2 * matNorm g)⁻¹ := inv_nonneg.mpr (mul_pos hC2 hg).le
    exact hV.trans (mul_le_mul_of_nonneg_left hh.le hCg_inv_nonneg)
  refine ⟨hu_bound, hV_bound, ciSup_le fun i ↦ (hu_bound i).le, ciSup_le hV_bound⟩

/-- Explicit positive discount threshold `gammaThreshold f g ℓ R > 0` such that every
`γ ≥ gammaThreshold f g ℓ R` satisfies both `asp:large_gamma` and the strict positivity
condition `0 < 2 * (√(1 + γ) - 1) - ‖f‖_{𝓑ˢ}` of Proposition 3.9. -/
def gammaThreshold {d m : ℕ} {s : ℝ} (f : Fin d → BarronSpace d s)
    (g : Fin d → Fin m → BarronSpace d s) (ℓ : BarronSpace d s)
    (R : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  let M : ℝ := vecNorm f +
    2 * matNorm g * Real.sqrt ‖ℓ‖ * Real.sqrt (constCR1 R * (constCR2 R) ^ 2 + constCR2 R) + 1
  (M / 2 + 1) ^ 2 - 1

/-- Positivity of `gammaThreshold f g ℓ R`. -/
theorem gammaThreshold_pos {d m : ℕ} {s : ℝ} (f : Fin d → BarronSpace d s)
    (g : Fin d → Fin m → BarronSpace d s) (ℓ : BarronSpace d s)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    0 < gammaThreshold f g ℓ R := by
  unfold gammaThreshold
  have hf0 : 0 ≤ vecNorm f := vecNorm_nonneg f
  have hg0 : 0 ≤ matNorm g := matNorm_nonneg g
  have hprod : 0 ≤ 2 * matNorm g * Real.sqrt ‖ℓ‖ *
      Real.sqrt (constCR1 R * (constCR2 R) ^ 2 + constCR2 R) := by
    positivity
  have hM : 1 ≤ vecNorm f +
      2 * matNorm g * Real.sqrt ‖ℓ‖ * Real.sqrt (constCR1 R * (constCR2 R) ^ 2 + constCR2 R) + 1 :=
    by linarith
  nlinarith

/-- Corollary of Proposition 3.9: for any `f, g, ℓ` satisfying Assumption A (`0 < matNorm g`)
and `R.PosDef`, every discount factor `γ ≥ gammaThreshold f g ℓ R` is positive and yields a
positive fixed point `x₀ > 0` such that the policy iteration starting at `u₀ = 0` (or any
`u₀` with `vecNorm u₀ < x₀`) is uniformly bounded in `𝓑ˢ(ℝᵈ)` and `𝓑^{s+1}(ℝᵈ)`. -/
theorem exists_large_gamma_bdd_iterates {d m : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (hA : AssumptionA f g ℓ) {γ : ℝ} (hγ_ge : gammaThreshold f g ℓ R ≤ γ) :
    ∃ hγ : 0 < γ, ∃ x₀ : ℝ, 0 < x₀ ∧
      x₀ < (2 * (Real.sqrt (1 + γ) - 1) - vecNorm f) / matNorm g ∧
      ∀ u₀ : Fin m → BarronSpace d s, vecNorm u₀ < x₀ →
        (∀ i : ℕ, vecNorm (policyIterU hs hγ f g ℓ R u₀ i) < x₀) ∧
        (∀ i : ℕ, ‖policyIterV hs hγ f g ℓ R u₀ i‖ ≤ (constCR2 R * matNorm g)⁻¹ * x₀) := by
  have hγ : 0 < γ := lt_of_lt_of_le (gammaThreshold_pos f g ℓ R) hγ_ge
  let M : ℝ := vecNorm f +
    2 * matNorm g * Real.sqrt ‖ℓ‖ * Real.sqrt (constCR1 R * (constCR2 R) ^ 2 + constCR2 R) + 1
  have hf0 : 0 ≤ vecNorm f := vecNorm_nonneg f
  have hg0 : 0 ≤ matNorm g := matNorm_nonneg g
  have hprod : 0 ≤ 2 * matNorm g * Real.sqrt ‖ℓ‖ *
      Real.sqrt (constCR1 R * (constCR2 R) ^ 2 + constCR2 R) := by
    positivity
  have hM0 : 0 ≤ M := by
    dsimp only [M]
    linarith
  have hsq_le : (M / 2 + 1) ^ 2 ≤ 1 + γ := by
    have hth : gammaThreshold f g ℓ R = (M / 2 + 1) ^ 2 - 1 := rfl
    linarith
  have hsqrt_ge : M / 2 + 1 ≤ Real.sqrt (1 + γ) := by
    calc M / 2 + 1 = Real.sqrt ((M / 2 + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (1 + γ) := Real.sqrt_le_sqrt hsq_le
  have h2_ge : M ≤ 2 * (Real.sqrt (1 + γ) - 1) := by linarith
  have hlarge : vecNorm f + 2 * matNorm g * Real.sqrt ‖ℓ‖ *
      Real.sqrt (constCR1 R * (constCR2 R) ^ 2 + constCR2 R) ≤
      2 * (Real.sqrt (1 + γ) - 1) := by
    dsimp only [M] at h2_ge
    linarith
  have hc_pos : 0 < 2 * (Real.sqrt (1 + γ) - 1) - vecNorm f := by
    dsimp only [M] at h2_ge
    linarith
  obtain ⟨x₀, hx₀_pos, hx₀_lt, _, hiter⟩ :=
    prop_bdd_iterates hs hγ f g ℓ R (assumptionA_iff f g ℓ |>.mp hA)
      (constCR1_pos hR) (constCR2_pos hR)
      (norm_quadFormBarron_le (by linarith) R)
      (norm_policyUpdateBarron_le (by linarith) R g)
      hlarge hc_pos
  exact ⟨hγ, x₀, hx₀_pos, hx₀_lt, fun u₀ hu₀ ↦ ⟨(hiter u₀ hu₀).1, (hiter u₀ hu₀).2.1⟩⟩

/-! ### Explicit Gaussian Spectral Barron Function and Boundary Counterexample -/

private lemma integrable_exp_neg_half_norm_sq (d : ℕ) :
    Integrable (fun ξ : Euc d ↦ Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2)) (volume : Measure (Euc d)) := by
  have hpi : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2))
      (volume : Measure (Fin d → ℝ)) :=
    Integrable.fintype_prod fun _ : Fin d ↦
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → Euc d)
      (volume : Measure (Fin d → ℝ)) (volume : Measure (Euc d)) :=
    PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [← hmp.integrable_comp_emb hemb]
  refine hpi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]

private lemma integrable_gaussian_barron (d : ℕ) (s : ℝ) :
    Integrable (fun ξ : Euc d ↦
      ((barronWeight s ξ : ℝ) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2)) : ℝ) : ℂ))
      (volume : Measure (Euc d)) := by
  let k : ℕ := Nat.ceil (max s 0)
  have hsk : s ≤ (k : ℝ) := (le_max_left s 0).trans (Nat.le_ceil _)
  have hcont : Continuous (fun ξ : Euc d ↦
      ((barronWeight s ξ : ℝ) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_barronWeight s)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_norm.pow 2).neg))
  refine ((integrable_exp_neg_half_norm_sq d).const_mul (Real.exp ((k : ℝ) ^ 2 / 2))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (barronWeight_nonneg s ξ), Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hw1 : barronWeight s ξ ≤ (1 + ‖ξ‖) ^ k := by
    rw [barronWeight_def, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) hsk
  have hw2 : (1 + ‖ξ‖) ^ k ≤ Real.exp ((k : ℝ) * ‖ξ‖) := by
    calc (1 + ‖ξ‖) ^ k ≤ (Real.exp ‖ξ‖) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖ξ‖]) k
      _ = Real.exp ((k : ℝ) * ‖ξ‖) := (Real.exp_nat_mul ‖ξ‖ k).symm
  have hexp_bound : (k : ℝ) * ‖ξ‖ - ‖ξ‖ ^ 2 ≤ (k : ℝ) ^ 2 / 2 + (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) := by
    nlinarith [sq_nonneg (‖ξ‖ - (k : ℝ))]
  calc barronWeight s ξ * Real.exp (-(‖ξ‖ ^ 2))
      ≤ Real.exp ((k : ℝ) * ‖ξ‖) * Real.exp (-(‖ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (hw1.trans hw2) (Real.exp_nonneg _)
    _ = Real.exp ((k : ℝ) * ‖ξ‖ - ‖ξ‖ ^ 2) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp ((k : ℝ) ^ 2 / 2 + (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2)) := Real.exp_le_exp.mpr hexp_bound
    _ = Real.exp ((k : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) := Real.exp_add _ _

private lemma hermitian_gaussian_barron (d : ℕ) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      ((Real.exp (-(‖-ξ‖ ^ 2)) : ℝ) : ℂ) =
        starRingEnd ℂ ((Real.exp (-(‖ξ‖ ^ 2)) : ℝ) : ℂ) :=
  Filter.Eventually.of_forall fun ξ ↦ by rw [norm_neg, Complex.conj_ofReal]

/-- Explicit nonzero Gaussian element `gaussianBarron d s ∈ 𝓑ˢ(ℝᵈ)` whose Fourier transform is
`ξ ↦ exp(-‖ξ‖²)`. -/
def gaussianBarron (d : ℕ) (s : ℝ) : BarronSpace d s :=
  BarronSpace.ofHat (s := s) (fun ξ : Euc d ↦ ((Real.exp (-(‖ξ‖ ^ 2)) : ℝ) : ℂ))
    (integrable_gaussian_barron d s) (hermitian_gaussian_barron d)

/-- The Fourier transform of `gaussianBarron d s` equals `ξ ↦ exp(-‖ξ‖²)` a.e. -/
theorem hat_gaussianBarron_ae (d : ℕ) (s : ℝ) :
    (gaussianBarron d s).hat =ᵐ[volume] fun ξ : Euc d ↦ ((Real.exp (-(‖ξ‖ ^ 2)) : ℝ) : ℂ) :=
  BarronSpace.hat_ofHat_ae _ (integrable_gaussian_barron d s) (hermitian_gaussian_barron d)

/-- `gaussianBarron d s` has strictly positive spectral Barron norm for every `d : ℕ` and
`s : ℝ`. -/
theorem norm_gaussianBarron_pos (d : ℕ) (s : ℝ) : 0 < ‖gaussianBarron d s‖ := by
  unfold gaussianBarron
  rw [BarronSpace.norm_ofHat]
  have heq : (fun ξ : Euc d ↦ ‖((Real.exp (-(‖ξ‖ ^ 2)) : ℝ) : ℂ)‖ * (1 + ‖ξ‖) ^ s) =
      fun ξ : Euc d ↦ Real.exp (-(‖ξ‖ ^ 2)) * barronWeight s ξ := by
    ext ξ
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), barronWeight_def]
  rw [heq]
  have hint : Integrable (fun ξ : Euc d ↦ Real.exp (-(‖ξ‖ ^ 2)) * barronWeight s ξ)
      (volume : Measure (Euc d)) := by
    refine (integrable_gaussian_barron d s).norm.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (barronWeight_nonneg s ξ),
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  have hcont : Continuous (fun ξ : Euc d ↦ Real.exp (-(‖ξ‖ ^ 2)) * barronWeight s ξ) :=
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul (continuous_barronWeight s)
  have hnonneg : 0 ≤ fun ξ : Euc d ↦ Real.exp (-(‖ξ‖ ^ 2)) * barronWeight s ξ := fun ξ ↦
    mul_nonneg (Real.exp_nonneg _) (barronWeight_nonneg s ξ)
  have hne : (fun ξ : Euc d ↦ Real.exp (-(‖ξ‖ ^ 2)) * barronWeight s ξ) (0 : Euc d) ≠ 0 :=
    (mul_pos (Real.exp_pos _) (barronWeight_pos s 0)).ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnonneg hne

/-- **Case 1 Counterexample** to the unguarded boundary case `c = 0` of Proposition 3.9
(`prop:bdd_iterates`, `main.tex:493-515`): there exist `f, g, ℓ ∈ 𝓑¹(ℝ¹)` (with `ℓ ≥ 0`),
`R = I₁` positive definite, and `γ = 3 > 0` satisfying Assumption A (`0 < matNorm g`) and the
literal large-discount inequality (`asp:large_gamma`), yet `(0, c / d) = (0, 0) = ∅`, so no
`x₀ ∈ (0, c / d)` exists. -/
theorem prop_bdd_iterates_counterexample :
    ∃ (f : Fin 1 → BarronSpace 1 1) (g : Fin 1 → Fin 1 → BarronSpace 1 1)
      (ℓ : BarronSpace 1 1) (R : Matrix (Fin 1) (Fin 1) ℝ) (γ : ℝ),
      0 < γ ∧ R.PosDef ∧ AssumptionA f g ℓ ∧ (∀ x : Euc 1, 0 ≤ ℓ.eval x) ∧
      vecNorm f + 2 * matNorm g * Real.sqrt ‖ℓ‖ *
          Real.sqrt (constCR1 R * (constCR2 R) ^ 2 + constCR2 R) ≤
        2 * (Real.sqrt (1 + γ) - 1) ∧
      ¬ ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < (2 * (Real.sqrt (1 + γ) - 1) - vecNorm f) / matNorm g := by
  let g₀ : BarronSpace 1 1 := gaussianBarron 1 1
  have hg₀_pos : 0 < ‖g₀‖ := norm_gaussianBarron_pos 1 1
  let f : Fin 1 → BarronSpace 1 1 := fun _ ↦ (2 / ‖g₀‖) • g₀
  let g : Fin 1 → Fin 1 → BarronSpace 1 1 := fun _ _ ↦ g₀
  let ℓ : BarronSpace 1 1 := 0
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let γ : ℝ := 3
  have hf_norm : vecNorm f = 2 := by
    simp only [vecNorm_def, Fin.sum_univ_one, f, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hg₀_pos)]
    exact div_mul_cancel₀ 2 hg₀_pos.ne'
  have hg_norm : matNorm g = ‖g₀‖ := by
    simp only [matNorm_def, Fin.sum_univ_one, g]
  have hsqrt4 : Real.sqrt (1 + γ) = 2 := by
    have h4 : (1 + γ : ℝ) = 2 ^ 2 := by norm_num [γ]
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨f, g, ℓ, R, γ, by norm_num [γ], Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · rw [assumptionA_iff, hg_norm]
    exact hg₀_pos
  · intro x
    simp [ℓ]
  · simp only [ℓ, norm_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero, hf_norm, hsqrt4]
    norm_num
  · rintro ⟨x₀, hx₀_pos, hx₀_lt⟩
    rw [hf_norm, hsqrt4] at hx₀_lt
    norm_num at hx₀_lt
    linarith

end Papers.arxiv_2503_18656

end
end
