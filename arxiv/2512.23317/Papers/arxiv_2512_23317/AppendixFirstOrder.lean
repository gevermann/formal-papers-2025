module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23317.Defs
public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.Analysis.Matrix.HenriciPerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Block

import PaperLib.Dynamics.DiscreteStability.Jury
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Appendix B: First-Order Reformulations and Spectral Limits

Formalization of Appendix B of Ushiyama, Sato, and Matsuo,
*"Essential Convergence Rates of Continuous-Time Models for Optimization Methods"*
(`arXiv:2512.23317`):

1. **Systems `\eqref{sysx}` and `\eqref{sysv}`**: `sysXVec`, `sysVVec`, exact Jacobians `sysXJac`
   and `sysVJac` (`hasFDerivAt_sysXVec`, `jacobian_sysXVec_eq`, `hasFDerivAt_sysVVec`,
   `jacobian_sysVVec_eq`), and ODE equivalence (`isOdeSolution_sysXVec_iff_sysVVec`).
2. **Case 1 Counterexample (`app_firstorder_counterexample`, `..._vecField`)**: `ceA t =
   [[1, (t+1)⁻¹], [0, (t+1)⁻¹⁰]]` on `f(x) = x^2 / 2` satisfies `(A⁻¹)' A → 0`, `sysXJac` has
   spectrum `{±i}`, while `sysVJac` has eigenvalues of modulus `≥ √((t+1)^8 + 1) → ∞`.
3. **Sharp Repairs**: time-independent invariance (`app_firstorder_time_independent`) and
   bounded-similarity convergence via Schur + Henrici (`app_firstorder_repaired_henrici`).
4. **NAG Verification (`app_firstorder_nag_verification`)**: `nagA(t)` for `α(t) = t^2 / L`,
   matching `\eqref{NAG}` and proving asymptotic eigenvalue coincidence.

## Formalization Notes

* **Sign typo (`arxiv.tex` L1235, L1240)**: prints `+a₂ ∇²f(x)` instead of `-a₂ ∇²f(x)`.
* **Missing boundedness (`arxiv.tex` L1170–1173)**: `(A⁻¹)' A → O` alone fails
  (`app_firstorder_counterexample`); boundedness of `A⁻¹ J_X A` repairs it
  (`app_firstorder_repaired_henrici`).
* **Coefficient typo (`arxiv.tex` L1257)**: prints `(α̇)²/(2α) ∇f(x)` instead of
  `(α̇)²/(4α) ∇f(x)` (`\eqref{NAG}` / `\eqref{NAGLODE}`); `(A⁻¹)' A = [[0,0],[(a'/a)I,-(a'/a)I]]`.
-/

public section

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2512_23317

/-! ### 1. Matrix calculus helpers and Systems `\eqref{sysx}` and `\eqref{sysv}` -/

section Helpers

private noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := AddMonoidHomClass.continuous_of_bound
    ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix m n ℝ →ₗ[ℝ] ℝ) 1 fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j

private lemma hasDerivAt_matrix_iff_entrywise {n : Type*} [Finite n]
    {A : ℝ → Matrix n n ℝ} {A₀ : Matrix n n ℝ} {t : ℝ} :
    HasDerivAt A A₀ t ↔ ∀ i j : n, HasDerivAt (fun s ↦ A s i j) (A₀ i j) t := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  refine ⟨fun hA i j ↦ (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hA, fun h ↦ ?_⟩
  have heq : ∀ M : Matrix n n ℝ, ∑ i : n, ∑ j : n, M i j • Matrix.single i j (1 : ℝ) = M := by
    intro M; ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hia])
      (fun ha ↦ False.elim (ha (Finset.mem_univ a))),
      Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb])
      (fun hb ↦ False.elim (hb (Finset.mem_univ b)))]
    simp
  have hsum : HasDerivAt
      (fun s ↦ ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, A s i j • Matrix.single i j (1 : ℝ))
      (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, A₀ i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  rwa [show (fun s ↦ ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
      A s i j • Matrix.single i j (1 : ℝ)) = A from
    funext fun s ↦ heq (A s), heq A₀] at hsum

private lemma tendsto_matrix_iff_entrywise {n : Type*}
    {A : ℝ → Matrix n n ℝ} {l : Filter ℝ} {L : Matrix n n ℝ} :
    Tendsto A l (𝓝 L) ↔ ∀ i j : n, Tendsto (fun t ↦ A t i j) l (𝓝 (L i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private noncomputable def projInlCLM (d : ℕ) : (Fin d ⊕ Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ({ toFun := fun z ↦ z ∘ Sum.inl, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl } : (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).toContinuousLinearMap

private noncomputable def projInrCLM (d : ℕ) : (Fin d ⊕ Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ({ toFun := fun z ↦ z ∘ Sum.inr, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl } : (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).toContinuousLinearMap

private noncomputable def sumElimCLM (d : ℕ) :
    (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d ⊕ Fin d → ℝ) :=
  ({ toFun := fun p ↦ Sum.elim p.1 p.2, map_add' := fun _ _ ↦ by ext (i | i) <;> rfl,
     map_smul' := fun _ _ ↦ by ext (i | i) <;> rfl } :
    (Fin d → ℝ) × (Fin d → ℝ) →ₗ[ℝ] (Fin d ⊕ Fin d → ℝ)).toContinuousLinearMap

private noncomputable def mulVecCLM {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : (n → ℝ) →L[ℝ] (n → ℝ) :=
  (Matrix.toLin' M).toContinuousLinearMap

end Helpers

section SystemsXAndV

/-- For `C^2` `f`, the coordinate gradient has derivative `Matrix.toLin'` of
`TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f (WithLp.toLp 2 x)`. -/
theorem hasFDerivAt_ofLp_gradient_of_contDiffAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : Fin d → ℝ}
    (hc2 : ContDiffAt ℝ 2 f (WithLp.toLp 2 x)) :
    HasFDerivAt (fun u : Fin d → ℝ ↦ (gradient f (WithLp.toLp 2 u)).ofLp)
      (Matrix.toLin'
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f
          (WithLp.toLp 2 x))).toContinuousLinearMap x := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hcomp : HasFDerivAt (fun u : Fin d → ℝ ↦ (gradient f (WithLp.toLp 2 u)).ofLp)
      (e.toContinuousLinearMap.comp
        ((TauCeti.hessianOperator f (WithLp.toLp 2 x)).comp e.symm.toContinuousLinearMap)) x :=
    e.hasFDerivAt.comp _ (hc2.hasFDerivAt_gradient.comp x e.symm.hasFDerivAt)
  rw [show (Matrix.toLin'
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f
          (WithLp.toLp 2 x))).toContinuousLinearMap =
      e.toContinuousLinearMap.comp
        ((TauCeti.hessianOperator f (WithLp.toLp 2 x)).comp e.symm.toContinuousLinearMap) by
    ext v i
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let H := TauCeti.hessianOperator f (WithLp.toLp 2 x)
    have hv_sum : WithLp.toLp 2 v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hMat : ∀ j : Fin d,
        TauCeti.hessianMatrix b f (WithLp.toLp 2 x) i j =
          (H (EuclideanSpace.single j 1)).ofLp i := by
      intro j
      rw [TauCeti.hessianMatrix_def, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis]
      simp [H]
    have hL : (Matrix.toLin' (TauCeti.hessianMatrix b f (WithLp.toLp 2 x))).toContinuousLinearMap
        v i = ∑ j : Fin d, TauCeti.hessianMatrix b f (WithLp.toLp 2 x) i j * v j := by
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have hR : (e.toContinuousLinearMap.comp (H.comp e.symm.toContinuousLinearMap)) v i =
        (H (WithLp.toLp 2 v)).ofLp i := rfl
    rw [hL, hR]
    conv_rhs => rw [hv_sum, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, hMat, mul_comm]]
  exact hcomp

/-- First-order system `\eqref{sysx}` vector field on `Fin d ⊕ Fin d → ℝ`. -/
noncomputable def sysXVec {d : ℕ} (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin d ⊕ Fin d → ℝ) (t : ℝ) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim (y ∘ Sum.inr)
    (-(a₁ t • (y ∘ Sum.inr)) - a₂ t • (gradient f (WithLp.toLp 2 (y ∘ Sum.inl))).ofLp)

theorem sysXVec_def {d : ℕ} (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sysXVec a₁ a₂ f = fun y t ↦ Sum.elim (y ∘ Sum.inr)
      (-(a₁ t • (y ∘ Sum.inr)) - a₂ t • (gradient f (WithLp.toLp 2 (y ∘ Sum.inl))).ofLp) := by
  rfl

@[simp, grind =]
theorem sysXVec_apply {d : ℕ} (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin d ⊕ Fin d → ℝ) (t : ℝ) :
    sysXVec a₁ a₂ f y t = Sum.elim (y ∘ Sum.inr)
      (-(a₁ t • (y ∘ Sum.inr)) - a₂ t • (gradient f (WithLp.toLp 2 (y ∘ Sum.inl))).ofLp) := by
  rfl

/-- Exact spatial Jacobian matrix of `\eqref{sysx}`: `[[0, I], [-a₂ • H, -a₁ • I]]`. -/
def sysXJac {d : ℕ} (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 1 (-a₂ • H) (-a₁ • 1)

theorem sysXJac_def {d : ℕ} (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    sysXJac a₁ a₂ H = Matrix.fromBlocks 0 1 (-a₂ • H) (-a₁ • 1) := by rfl

theorem sysXJac_apply {d : ℕ} (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d ⊕ Fin d) :
    sysXJac a₁ a₂ H i j = Matrix.fromBlocks 0 1 (-a₂ • H) (-a₁ • 1) i j := by rfl

@[simp] theorem sysXJac_toBlocks₁₁ {d : ℕ} (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    (sysXJac a₁ a₂ H).toBlocks₁₁ = 0 := by rw [sysXJac_def, Matrix.toBlocks_fromBlocks₁₁]

@[simp] theorem sysXJac_toBlocks₁₂ {d : ℕ} (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    (sysXJac a₁ a₂ H).toBlocks₁₂ = 1 := by rw [sysXJac_def, Matrix.toBlocks_fromBlocks₁₂]

@[simp] theorem sysXJac_toBlocks₂₁ {d : ℕ} (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    (sysXJac a₁ a₂ H).toBlocks₂₁ = -a₂ • H := by rw [sysXJac_def, Matrix.toBlocks_fromBlocks₂₁]

@[simp] theorem sysXJac_toBlocks₂₂ {d : ℕ} (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    (sysXJac a₁ a₂ H).toBlocks₂₂ = -a₁ • 1 := by rw [sysXJac_def, Matrix.toBlocks_fromBlocks₂₂]

/-- Fréchet derivative of `sysXVec a₁ a₂ f · t` given coordinate Hessian `H`. -/
theorem hasFDerivAt_sysXVec_of_hessian {d : ℕ} (a₁ a₂ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {H : Matrix (Fin d) (Fin d) ℝ}
    {y : Fin d ⊕ Fin d → ℝ} (t : ℝ)
    (hgrad : HasFDerivAt (fun u : Fin d → ℝ ↦ (gradient f (WithLp.toLp 2 u)).ofLp)
      (Matrix.toLin' H).toContinuousLinearMap (y ∘ Sum.inl)) :
    HasFDerivAt (fun z ↦ sysXVec a₁ a₂ f z t)
      (Matrix.toLin' (sysXJac (a₁ t) (a₂ t) H)).toContinuousLinearMap y := by
  have h1 := (projInrCLM d).hasFDerivAt (x := y)
  have h2 := ((h1.const_smul (a₁ t)).neg).sub
    ((HasFDerivAt.comp (g := fun u ↦ (gradient f (WithLp.toLp 2 u)).ofLp) y hgrad
      (projInlCLM d).hasFDerivAt).const_smul (a₂ t))
  have hpair := (sumElimCLM d).hasFDerivAt.comp y (h1.prodMk h2)
  rwa [show (sumElimCLM d).comp ((projInrCLM d).prod ((-(a₁ t • projInrCLM d)) -
      a₂ t • ((Matrix.toLin' H).toContinuousLinearMap.comp (projInlCLM d)))) =
      (Matrix.toLin' (sysXJac (a₁ t) (a₂ t) H)).toContinuousLinearMap by
    ext z (i | i) <;> simp [sumElimCLM, projInrCLM, projInlCLM, sysXJac_def,
      Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_add_neg, add_comm]] at hpair

/-- Fréchet derivative of `sysXVec a₁ a₂ f · t` for `C^2` objectives (exact `-a₂ • H` sign). -/
theorem hasFDerivAt_sysXVec {d : ℕ} (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {y : Fin d ⊕ Fin d → ℝ} (t : ℝ) (hc2 : ContDiffAt ℝ 2 f (WithLp.toLp 2 (y ∘ Sum.inl))) :
    HasFDerivAt (fun z ↦ sysXVec a₁ a₂ f z t)
      (Matrix.toLin' (sysXJac (a₁ t) (a₂ t)
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f
          (WithLp.toLp 2 (y ∘ Sum.inl))))).toContinuousLinearMap y :=
  hasFDerivAt_sysXVec_of_hessian a₁ a₂ f t (hasFDerivAt_ofLp_gradient_of_contDiffAt hc2)

/-- Exact coordinate Jacobian matrix of `sysXVec a₁ a₂ f · t` for `C^2` objectives. -/
theorem jacobian_sysXVec_eq {d : ℕ} (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {y : Fin d ⊕ Fin d → ℝ} (t : ℝ) (hc2 : ContDiffAt ℝ 2 f (WithLp.toLp 2 (y ∘ Sum.inl))) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin d ⊕ Fin d)) (Pi.basisFun ℝ (Fin d ⊕ Fin d))
        (fderiv ℝ (fun z ↦ sysXVec a₁ a₂ f z t) y : (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] _) =
      sysXJac (a₁ t) (a₂ t)
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f
          (WithLp.toLp 2 (y ∘ Sum.inl))) := by
  rw [(hasFDerivAt_sysXVec a₁ a₂ f t hc2).fderiv, LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix'_toLin' _

/-- Transformed first-order vector field `\eqref{sysv}` on `Fin d ⊕ Fin d → ℝ`. -/
noncomputable def sysVVec {d : ℕ}
    (A Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin d ⊕ Fin d → ℝ) (t : ℝ) : Fin d ⊕ Fin d → ℝ :=
  (AinvDeriv t * A t) *ᵥ y + Ainv t *ᵥ (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 1 0
    (-(a₁ t) • 1) *ᵥ (A t *ᵥ y)) -
    Ainv t *ᵥ Sum.elim 0 (a₂ t • (gradient f (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))).ofLp)

theorem sysVVec_def {d : ℕ}
    (A Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sysVVec A Ainv AinvDeriv a₁ a₂ f = fun y t ↦ (AinvDeriv t * A t) *ᵥ y +
      Ainv t *ᵥ (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 1 0 (-(a₁ t) • 1) *ᵥ
        (A t *ᵥ y)) -
      Ainv t *ᵥ Sum.elim 0 (a₂ t • (gradient f (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))).ofLp) := by
  rfl

@[simp, grind =]
theorem sysVVec_apply {d : ℕ}
    (A Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin d ⊕ Fin d → ℝ) (t : ℝ) :
    sysVVec A Ainv AinvDeriv a₁ a₂ f y t = (AinvDeriv t * A t) *ᵥ y +
      Ainv t *ᵥ (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 1 0 (-(a₁ t) • 1) *ᵥ
        (A t *ᵥ y)) -
      Ainv t *ᵥ Sum.elim 0 (a₂ t • (gradient f (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))).ofLp) := by
  rfl

/-- Compact form `sysVVec ... y t = (AinvDeriv t * A t) *ᵥ y + Ainv t *ᵥ sysXVec ...`. -/
theorem sysVVec_eq {d : ℕ}
    (A Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin d ⊕ Fin d → ℝ) (t : ℝ) :
    sysVVec A Ainv AinvDeriv a₁ a₂ f y t =
      (AinvDeriv t * A t) *ᵥ y + Ainv t *ᵥ sysXVec a₁ a₂ f (A t *ᵥ y) t := by
  rw [sysVVec_apply, add_sub_assoc, ← Matrix.mulVec_sub]; congr 2
  rw [Matrix.fromBlocks_mulVec, sysXVec_apply]
  ext (i | i) <;> simp [sub_eq_add_neg, neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Spatial Jacobian matrix of `\eqref{sysv}`: `AinvDeriv * A + Ainv * sysXJac a₁ a₂ H * A`. -/
def sysVJac {d : ℕ} (A Ainv AinvDeriv : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  AinvDeriv * A + Ainv * sysXJac a₁ a₂ H * A

theorem sysVJac_def {d : ℕ} (A Ainv AinvDeriv : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    sysVJac A Ainv AinvDeriv a₁ a₂ H = AinvDeriv * A + Ainv * sysXJac a₁ a₂ H * A := by rfl

theorem sysVJac_apply {d : ℕ} (A Ainv AinvDeriv : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d ⊕ Fin d) :
    sysVJac A Ainv AinvDeriv a₁ a₂ H i j =
      (AinvDeriv * A) i j + (Ainv * sysXJac a₁ a₂ H * A) i j := by rfl

/-- Fréchet derivative of `sysVVec ... · t` at `y` for `C^2` objectives. -/
theorem hasFDerivAt_sysVVec {d : ℕ}
    (A Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {y : Fin d ⊕ Fin d → ℝ} (t : ℝ)
    (hc2 : ContDiffAt ℝ 2 f (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))) :
    HasFDerivAt (fun z ↦ sysVVec A Ainv AinvDeriv a₁ a₂ f z t)
      (Matrix.toLin' (sysVJac (A t) (Ainv t) (AinvDeriv t) (a₁ t) (a₂ t)
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f
          (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))))).toContinuousLinearMap y := by
  rw [show (fun z ↦ sysVVec A Ainv AinvDeriv a₁ a₂ f z t) =
      fun z ↦ (AinvDeriv t * A t) *ᵥ z + Ainv t *ᵥ sysXVec a₁ a₂ f (A t *ᵥ z) t from
    funext fun z ↦ sysVVec_eq A Ainv AinvDeriv a₁ a₂ f z t]
  have h1 : HasFDerivAt (fun z ↦ (AinvDeriv t * A t) *ᵥ z) (mulVecCLM (AinvDeriv t * A t)) y :=
    by simpa [mulVecCLM] using (mulVecCLM (AinvDeriv t * A t)).hasFDerivAt
  have hA : HasFDerivAt (fun z ↦ A t *ᵥ z) (mulVecCLM (A t)) y := by
    simpa [mulVecCLM] using (mulVecCLM (A t)).hasFDerivAt
  have hAinv : HasFDerivAt (fun z ↦ Ainv t *ᵥ z) (mulVecCLM (Ainv t))
      (sysXVec a₁ a₂ f (A t *ᵥ y) t) := by
    simpa [mulVecCLM] using (mulVecCLM (Ainv t)).hasFDerivAt
  have hsum := h1.add (hAinv.comp y ((hasFDerivAt_sysXVec a₁ a₂ f t hc2).comp y hA))
  rwa [show mulVecCLM (AinvDeriv t * A t) + (mulVecCLM (Ainv t)).comp
      ((Matrix.toLin' (sysXJac (a₁ t) (a₂ t)
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f
          (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))))).toContinuousLinearMap.comp
            (mulVecCLM (A t))) =
      (Matrix.toLin' (sysVJac (A t) (Ainv t) (AinvDeriv t) (a₁ t) (a₂ t)
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f
          (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))))).toContinuousLinearMap by
    ext z i; simp [mulVecCLM, sysVJac_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]] at hsum

/-- Exact coordinate Jacobian matrix of `sysVVec ... · t` at `y` for `C^2` objectives. -/
theorem jacobian_sysVVec_eq {d : ℕ}
    (A Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a₁ a₂ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {y : Fin d ⊕ Fin d → ℝ} (t : ℝ)
    (hc2 : ContDiffAt ℝ 2 f (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin d ⊕ Fin d)) (Pi.basisFun ℝ (Fin d ⊕ Fin d))
        (fderiv ℝ (fun z ↦ sysVVec A Ainv AinvDeriv a₁ a₂ f z t) y :
          (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] _) =
      sysVJac (A t) (Ainv t) (AinvDeriv t) (a₁ t) (a₂ t)
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f
          (WithLp.toLp 2 ((A t *ᵥ y) ∘ Sum.inl))) := by
  rw [(hasFDerivAt_sysVVec A Ainv AinvDeriv a₁ a₂ f t hc2).fderiv, LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix'_toLin' _

private lemma hasDerivAt_mulVec {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {y : ℝ → (n → ℝ)} {y' : n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ M s *ᵥ y s) (M' *ᵥ y t + M t *ᵥ y') t := by
  classical
  rw [hasDerivAt_pi]; intro i
  have hM_ent := hasDerivAt_matrix_iff_entrywise.1 hM; have hy_ent := hasDerivAt_pi.1 hy
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Pi.add_apply, Pi.mul_apply] using
    HasDerivAt.fun_sum fun j _ ↦ (hM_ent i j).mul (hy_ent j)

private lemma continuousWithinAt_mulVec {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {y : ℝ → (n → ℝ)} {st : Set ℝ} {t : ℝ}
    (hM : ContinuousWithinAt M st t) (hy : ContinuousWithinAt y st t) :
    ContinuousWithinAt (fun r ↦ M r *ᵥ y r) st t := by
  classical
  rw [continuousWithinAt_pi]; intro i
  have hM_ent := (continuousWithinAt_pi.trans (forall_congr' fun _ ↦ continuousWithinAt_pi)).1 hM
  have hy_ent := continuousWithinAt_pi.1 hy
  have hsum : ∀ s : Finset n, ContinuousWithinAt (fun r ↦ ∑ j ∈ s, M r i j * y r j) st t :=
    fun s ↦ s.induction_on (by simpa using continuousWithinAt_const) fun j s hjs ih ↦ by
      simpa only [Finset.sum_insert hjs] using ((hM_ent i j).fun_mul (hy_ent j)).fun_add ih
  exact hsum Finset.univ

private lemma hasDerivAt_inv_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A A' Ainv AinvDeriv : ℝ → Matrix n n ℝ}
    (hA_deriv : ∀ t > 0, HasDerivAt A (A' t) t) (hAinv_mul : ∀ t ≥ 0, Ainv t * A t = 1)
    (hAinvDeriv : ∀ t > 0, AinvDeriv t * A t = -Ainv t * A' t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt Ainv (AinvDeriv t) t := by
  let u₀ : (Matrix n n ℝ)ˣ :=
    ⟨A t, Ainv t, mul_eq_one_comm.1 (hAinv_mul t ht.le), hAinv_mul t ht.le⟩
  have hev : (fun s ↦ Ring.inverse (A s)) =ᶠ[𝓝 t] Ainv :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ Ring.inverse_unit
      ⟨A s, Ainv s, mul_eq_one_comm.1 (hAinv_mul s hs.le), hAinv_mul s hs.le⟩
  have hEq : AinvDeriv t = -(Ainv t * A' t * Ainv t) := calc
    AinvDeriv t = (AinvDeriv t * A t) * Ainv t := by
      rw [Matrix.mul_assoc, mul_eq_one_comm.1 (hAinv_mul t ht.le), Matrix.mul_one]
    _ = -(Ainv t * A' t * Ainv t) := by rw [hAinvDeriv t ht]; simp [Matrix.mul_assoc]
  exact hEq ▸ (((hasFDerivAt_ringInverse (𝕜 := ℝ) u₀).comp_hasDerivAt t
    (hA_deriv t ht)).congr_of_eventuallyEq hev.symm).congr_deriv rfl

private lemma continuousWithinAt_inv_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A Ainv : ℝ → Matrix n n ℝ} (hA_cont : ContinuousWithinAt A (Set.Ici 0) 0)
    (hAinv_mul : ∀ t ≥ 0, Ainv t * A t = 1) : ContinuousWithinAt Ainv (Set.Ici 0) 0 := by
  let u₀ : (Matrix n n ℝ)ˣ :=
    ⟨A 0, Ainv 0, mul_eq_one_comm.1 (hAinv_mul 0 le_rfl), hAinv_mul 0 le_rfl⟩
  have hc : ContinuousAt Ring.inverse (A 0) := NormedRing.inverse_continuousAt u₀
  refine (hc.comp_continuousWithinAt hA_cont).congr (fun s hs ↦ ?_) (Ring.inverse_unit u₀).symm
  exact (Ring.inverse_unit ⟨A s, Ainv s, mul_eq_one_comm.1 (hAinv_mul s hs), hAinv_mul s hs⟩).symm

/-- Forward ODE equivalence: if `y_v` solves `\eqref{sysv}`, `y_x t = A t *ᵥ y_v t` solves
`\eqref{sysx}`. -/
theorem isOdeSolution_sysXVec_of_sysVVec {d : ℕ}
    {A A' Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {a₁ a₂ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {v₀ : Fin d ⊕ Fin d → ℝ} {y_x y_v : ℝ → (Fin d ⊕ Fin d → ℝ)}
    (hA_cont : ContinuousWithinAt A (Set.Ici 0) 0) (hA_deriv : ∀ t > 0, HasDerivAt A (A' t) t)
    (hAinv_mul : ∀ t ≥ 0, Ainv t * A t = 1)
    (hAinvDeriv : ∀ t > 0, AinvDeriv t * A t = -Ainv t * A' t)
    (hxy : ∀ t ≥ 0, y_x t = A t *ᵥ y_v t)
    (hv : IsOdeSolution (sysVVec A Ainv AinvDeriv a₁ a₂ f) v₀ y_v) :
    IsOdeSolution (sysXVec a₁ a₂ f) (A 0 *ᵥ v₀) y_x := by
  rw [isOdeSolution_iff] at hv ⊢
  refine ⟨by rw [hxy 0 le_rfl, hv.1],
    (continuousWithinAt_mulVec hA_cont hv.2.1).congr (fun t ht ↦ hxy t ht) (hxy 0 le_rfl),
    fun t ht ↦ ?_⟩
  have hdv := (hv.2.2 t ht).hasDerivAt (Ioi_mem_nhds ht)
  have hev : (fun s ↦ A s *ᵥ y_v s) =ᶠ[𝓝 t] y_x :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hxy s hs.le).symm
  have hAAinv : A t * Ainv t = 1 := mul_eq_one_comm.1 (hAinv_mul t ht.le)
  have hderiv_eq : A' t *ᵥ y_v t + A t *ᵥ sysVVec A Ainv AinvDeriv a₁ a₂ f (y_v t) t =
      sysXVec a₁ a₂ f (y_x t) t := by
    rw [sysVVec_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAinvDeriv t ht]
    rw [show A t * (-Ainv t * A' t) = -A' t by simp [← Matrix.mul_assoc, hAAinv], hAAinv,
      Matrix.one_mulVec, Matrix.neg_mulVec, hxy t ht.le]; abel
  exact (((hasDerivAt_mulVec (hA_deriv t ht) hdv).congr_of_eventuallyEq hev.symm).congr_deriv
    hderiv_eq).hasDerivWithinAt

/-- Backward ODE equivalence: if `y_x` solves `\eqref{sysx}`, `y_v t = Ainv t *ᵥ y_x t` solves
`\eqref{sysv}`. -/
theorem isOdeSolution_sysVVec_of_sysXVec {d : ℕ}
    {A A' Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {a₁ a₂ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : Fin d ⊕ Fin d → ℝ} {y_x y_v : ℝ → (Fin d ⊕ Fin d → ℝ)}
    (hA_cont : ContinuousWithinAt A (Set.Ici 0) 0) (hA_deriv : ∀ t > 0, HasDerivAt A (A' t) t)
    (hAinv_mul : ∀ t ≥ 0, Ainv t * A t = 1)
    (hAinvDeriv : ∀ t > 0, AinvDeriv t * A t = -Ainv t * A' t)
    (hxy : ∀ t ≥ 0, y_x t = A t *ᵥ y_v t)
    (hx : IsOdeSolution (sysXVec a₁ a₂ f) x₀ y_x) :
    IsOdeSolution (sysVVec A Ainv AinvDeriv a₁ a₂ f) (Ainv 0 *ᵥ x₀) y_v := by
  rw [isOdeSolution_iff] at hx ⊢
  have hyx : ∀ t ≥ 0, y_v t = Ainv t *ᵥ y_x t := fun t ht ↦ by
    rw [hxy t ht, Matrix.mulVec_mulVec, hAinv_mul t ht, Matrix.one_mulVec]
  refine ⟨by rw [hyx 0 le_rfl, hx.1],
    (continuousWithinAt_mulVec (continuousWithinAt_inv_of_mul_eq_one hA_cont hAinv_mul)
      hx.2.1).congr (fun t ht ↦ hyx t ht) (hyx 0 le_rfl),
    fun t ht ↦ ?_⟩
  have hdx := (hx.2.2 t ht).hasDerivAt (Ioi_mem_nhds ht)
  have hdAinv := hasDerivAt_inv_of_mul_eq_one hA_deriv hAinv_mul hAinvDeriv ht
  have hev : (fun s ↦ Ainv s *ᵥ y_x s) =ᶠ[𝓝 t] y_v :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hyx s hs.le).symm
  have hderiv_eq : AinvDeriv t *ᵥ y_x t + Ainv t *ᵥ sysXVec a₁ a₂ f (y_x t) t =
      sysVVec A Ainv AinvDeriv a₁ a₂ f (y_v t) t := by
    rw [sysVVec_eq, hxy t ht.le, Matrix.mulVec_mulVec]
  exact (((hasDerivAt_mulVec hdAinv hdx).congr_of_eventuallyEq hev.symm).congr_deriv
    hderiv_eq).hasDerivWithinAt

/-- Bidirectional ODE solution equivalence between `\eqref{sysx}` and `\eqref{sysv}`. -/
theorem isOdeSolution_sysXVec_iff_sysVVec {d : ℕ}
    {A A' Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {a₁ a₂ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ v₀ : Fin d ⊕ Fin d → ℝ} {y_x y_v : ℝ → (Fin d ⊕ Fin d → ℝ)}
    (hA_cont : ContinuousWithinAt A (Set.Ici 0) 0) (hA_deriv : ∀ t > 0, HasDerivAt A (A' t) t)
    (hAinv_mul : ∀ t ≥ 0, Ainv t * A t = 1)
    (hAinvDeriv : ∀ t > 0, AinvDeriv t * A t = -Ainv t * A' t)
    (hx₀ : x₀ = A 0 *ᵥ v₀) (hxy : ∀ t ≥ 0, y_x t = A t *ᵥ y_v t) :
    IsOdeSolution (sysXVec a₁ a₂ f) x₀ y_x ↔
      IsOdeSolution (sysVVec A Ainv AinvDeriv a₁ a₂ f) v₀ y_v := by
  refine ⟨fun hx ↦ ?_, fun hv ↦ ?_⟩
  · have hv := isOdeSolution_sysVVec_of_sysXVec hA_cont hA_deriv hAinv_mul hAinvDeriv hxy hx
    rwa [show Ainv 0 *ᵥ x₀ = v₀ by rw [hx₀, Matrix.mulVec_mulVec, hAinv_mul 0 le_rfl,
      Matrix.one_mulVec]] at hv
  · exact hx₀ ▸ isOdeSolution_sysXVec_of_sysVVec hA_cont hA_deriv hAinv_mul hAinvDeriv hxy hv

end SystemsXAndV

/-! ### 2. Case 1 Counterexample to the Literal Appendix B Proposition -/

section Counterexample

/-- Counterexample similarity matrix `A(t) = [[1, (t+1)⁻¹], [0, (t+1)⁻¹⁰]]` on `Fin 1 ⊕ Fin 1`. -/
noncomputable def ceA (t : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 1 ((t + 1)⁻¹ • 1) 0 (((t + 1) ^ 10)⁻¹ • 1)

theorem ceA_def (t : ℝ) :
    ceA t = Matrix.fromBlocks 1 ((t + 1)⁻¹ • 1) 0 (((t + 1) ^ 10)⁻¹ • 1) := by rfl

/-- Exact inverse `ceAinv t = [[1, -(t+1)^9], [0, (t+1)^10]]` for `t ≠ -1`. -/
noncomputable def ceAinv (t : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 1 ((-(t + 1) ^ 9) • 1) 0 (((t + 1) ^ 10) • 1)

theorem ceAinv_def (t : ℝ) :
    ceAinv t = Matrix.fromBlocks 1 ((-(t + 1) ^ 9) • 1) 0 (((t + 1) ^ 10) • 1) := by rfl

/-- Derivative `ceAinvDeriv t = [[0, -9(t+1)^8], [0, 10(t+1)^9]]` of `ceAinv`. -/
noncomputable def ceAinvDeriv (t : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 ((-9 * (t + 1) ^ 8) • 1) 0 ((10 * (t + 1) ^ 9) • 1)

theorem ceAinvDeriv_def (t : ℝ) :
    ceAinvDeriv t = Matrix.fromBlocks 0 ((-9 * (t + 1) ^ 8) • 1) 0 ((10 * (t + 1) ^ 9) • 1) := by
  rfl

/-- Derivative `ceA' t = [[0, -(t+1)⁻²], [0, -10(t+1)⁻¹¹]]` of `ceA`. -/
noncomputable def ceA' (t : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 ((-((t + 1) ^ 2)⁻¹) • 1) 0 ((-10 * ((t + 1) ^ 11)⁻¹) • 1)

theorem ceA'_def (t : ℝ) :
    ceA' t = Matrix.fromBlocks 0 ((-((t + 1) ^ 2)⁻¹) • 1) 0 ((-10 * ((t + 1) ^ 11)⁻¹) • 1) := by
  rfl

private lemma ceA_mul_ceAinv {t : ℝ} (ht : 0 ≤ t) :
    ceA t * ceAinv t = 1 ∧ ceAinv t * ceA t = 1 := by
  have hs : t + 1 ≠ 0 := by linarith
  have hs10 : (t + 1) ^ 10 ≠ 0 := pow_ne_zero 10 hs
  constructor
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [ceA_def, ceAinv_def, Matrix.mul_apply, Fintype.sum_sum_type] <;>
      field_simp [hs, hs10]
    ring
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [ceA_def, ceAinv_def, Matrix.mul_apply, Fintype.sum_sum_type] <;>
      field_simp [hs, hs10]
    ring

private lemma hasDerivAt_ceAinv (t : ℝ) : HasDerivAt ceAinv (ceAinvDeriv t) t := by
  rw [hasDerivAt_matrix_iff_entrywise]
  have hs : HasDerivAt (fun r : ℝ ↦ r + 1) 1 t := by simpa using (hasDerivAt_id t).add_const 1
  rintro (i | i) (j | j) <;>
    (obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0)
  · simp only [ceAinv_def, ceAinvDeriv_def, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
    exact hasDerivAt_const t (1 : ℝ)
  · have hfn : (fun s ↦ ceAinv s (Sum.inl 0) (Sum.inr 0)) = fun s ↦ -((s + 1) ^ 9) := by
      ext s; simp [ceAinv_def]
    have hdv : ceAinvDeriv t (Sum.inl 0) (Sum.inr 0) = -9 * (t + 1) ^ 8 := by simp [ceAinvDeriv_def]
    rw [hfn, hdv]
    exact ((hs.pow 9).neg).congr_deriv (by ring)
  · simp only [ceAinv_def, ceAinvDeriv_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact hasDerivAt_const t (0 : ℝ)
  · have hfn : (fun s ↦ ceAinv s (Sum.inr 0) (Sum.inr 0)) = fun s ↦ (s + 1) ^ 10 := by
      ext s; simp [ceAinv_def]
    have hdv : ceAinvDeriv t (Sum.inr 0) (Sum.inr 0) = 10 * (t + 1) ^ 9 := by
      simp [ceAinvDeriv_def]
    rw [hfn, hdv]
    exact (hs.pow 10).congr_deriv (by ring)

private lemma hasDerivAt_ceA {t : ℝ} (ht : 0 ≤ t) : HasDerivAt ceA (ceA' t) t := by
  have hs_ne : t + 1 ≠ 0 := by linarith
  have hs : HasDerivAt (fun r : ℝ ↦ r + 1) 1 t := by simpa using (hasDerivAt_id t).add_const 1
  rw [hasDerivAt_matrix_iff_entrywise]
  rintro (i | i) (j | j) <;>
    (obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0)
  · simp only [ceA_def, ceA'_def, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
    exact hasDerivAt_const t (1 : ℝ)
  · have hfn : (fun s ↦ ceA s (Sum.inl 0) (Sum.inr 0)) = fun s ↦ (s + 1)⁻¹ := by
      ext s; simp [ceA_def]
    have hdv : ceA' t (Sum.inl 0) (Sum.inr 0) = -((t + 1) ^ 2)⁻¹ := by simp [ceA'_def]
    rw [hfn, hdv]
    exact (hs.inv hs_ne).congr_deriv (by field_simp [hs_ne])
  · simp only [ceA_def, ceA'_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact hasDerivAt_const t (0 : ℝ)
  · have hfn : (fun s ↦ ceA s (Sum.inr 0) (Sum.inr 0)) = fun s ↦ ((s + 1) ^ 10)⁻¹ := by
      ext s; simp [ceA_def]
    have hdv : ceA' t (Sum.inr 0) (Sum.inr 0) = -10 * ((t + 1) ^ 11)⁻¹ := by simp [ceA'_def]
    rw [hfn, hdv]
    exact ((hs.pow 10).inv (pow_ne_zero 10 hs_ne)).congr_deriv
      (by simp only [Pi.pow_apply]; field_simp [hs_ne]; ring)

private lemma ceAinvDeriv_mul_ceA {t : ℝ} (ht : 0 ≤ t) :
    ceAinvDeriv t * ceA t =
      Matrix.fromBlocks 0 ((-9 * ((t + 1) ^ 2)⁻¹) • 1) 0 ((10 * (t + 1)⁻¹) • 1) := by
  have hs : t + 1 ≠ 0 := by linarith
  have hs10 : (t + 1) ^ 10 ≠ 0 := pow_ne_zero 10 hs
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ceAinvDeriv_def, ceA_def, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    field_simp [hs, hs10]

private lemma ceAinvDeriv_mul_ceA_eq_neg {t : ℝ} (ht : 0 ≤ t) :
    ceAinvDeriv t * ceA t = -ceAinv t * ceA' t := by
  have hs : t + 1 ≠ 0 := by linarith
  have hs10 : (t + 1) ^ 10 ≠ 0 := pow_ne_zero 10 hs
  rw [ceAinvDeriv_mul_ceA ht]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ceAinv_def, ceA'_def, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    field_simp [hs, hs10]
  ring

private lemma tendsto_ceAinvDeriv_mul_ceA :
    Tendsto (fun t ↦ ceAinvDeriv t * ceA t) atTop (𝓝 0) := by
  rw [tendsto_matrix_iff_entrywise]
  have h1 : Tendsto (fun t : ℝ ↦ (t + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun t : ℝ ↦ -9 * ((t + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))).const_mul (-9 : ℝ)
  have h10 : Tendsto (fun t : ℝ ↦ 10 * (t + 1)⁻¹) atTop (𝓝 0) := by
    simpa using h1.const_mul (10 : ℝ)
  have hev : ∀ᶠ t in atTop, ceAinvDeriv t * ceA t = Matrix.fromBlocks 0
      ((-9 * ((t + 1) ^ 2)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 ((10 * (t + 1)⁻¹) • 1) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ceAinvDeriv_mul_ceA ht
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j
  · exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun t ht ↦ by simp [ht])
  · exact h2.congr' (hev.mono fun t ht ↦ by simp [ht])
  · exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun t ht ↦ by simp [ht])
  · exact h10.congr' (hev.mono fun t ht ↦ by simp [ht])

private lemma mem_spectrum_ofReal_iff_aeval_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map Complex.ofReal) ↔ Polynomial.aeval z M.charpoly = 0 := by
  change z ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔ _
  rw [← Dynamics.complexifiedSpectrum_toLin'_eq_spectrum_map]
  exact Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly M z

private lemma reindex_finSum_map_ofReal {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (e : n₁ ≃ n₂) (M : Matrix n₁ n₁ ℝ) :
    spectrum ℂ (M.map Complex.ofReal) = spectrum ℂ ((Matrix.reindex e e M).map Complex.ofReal) := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have h := (AlgEquiv.spectrum_eq φ (M.map Complex.ofReal)).symm
  rwa [show φ (M.map Complex.ofReal) = (Matrix.reindex e e M).map Complex.ofReal by
    ext i j; simp [φ]] at h

private lemma reindex_fromBlocks_fin1_entries (a b c d : ℝ) :
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv (m := 1) (n := 1)
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.reindex e e
      (Matrix.fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (c • 1) (d • 1))
    M 0 0 = a ∧ M 0 1 = b ∧ M 1 0 = c ∧ M 1 1 = d := by
  intro e M
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [M, e, finSumFinEquiv, Fin.addCases]

private lemma trace_reindex_fromBlocks_fin1 (a b c d : ℝ) :
    (Matrix.reindex (finSumFinEquiv (m := 1) (n := 1)) (finSumFinEquiv (m := 1) (n := 1))
      (Matrix.fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (c • 1) (d • 1))).trace = a + d := by
  obtain ⟨h00, _, _, h11⟩ := reindex_fromBlocks_fin1_entries a b c d
  rw [Matrix.trace_fin_two, h00, h11]

private lemma det_reindex_fromBlocks_fin1 (a b c d : ℝ) :
    (Matrix.reindex (finSumFinEquiv (m := 1) (n := 1)) (finSumFinEquiv (m := 1) (n := 1))
      (Matrix.fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (c • 1) (d • 1))).det = a * d - b * c := by
  obtain ⟨h00, h01, h10, h11⟩ := reindex_fromBlocks_fin1_entries a b c d
  rw [Matrix.det_fin_two, h00, h01, h10, h11]

private lemma ce_sysXJac_spectrum_eq :
    spectrum ℂ ((sysXJac 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal) =
      {Complex.I, -Complex.I} := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv (m := 1) (n := 1)
  rw [reindex_finSum_map_ofReal e]
  have hM : sysXJac 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.fromBlocks
      ((0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((-1 : ℝ) • 1) ((0 : ℝ) • 1) := by simp [sysXJac_def]
  have hcp : (Matrix.reindex e e (sysXJac 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ))).charpoly =
      Polynomial.X ^ 2 + 1 := by
    rw [hM, Matrix.charpoly_fin_two, trace_reindex_fromBlocks_fin1, det_reindex_fromBlocks_fin1]
    simp
  ext z
  rw [mem_spectrum_ofReal_iff_aeval_charpoly, hcp]
  simp only [map_add, map_pow, Polynomial.aeval_X, map_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rw [show z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) by linear_combination Complex.I_sq,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma ce_sysVJac_trace_det {t : ℝ} (ht : 0 ≤ t) :
    let J := sysVJac (ceA t) (ceAinv t) (ceAinvDeriv t) 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.reindex
      (finSumFinEquiv (m := 1) (n := 1)) (finSumFinEquiv (m := 1) (n := 1)) J
    M.trace = 10 / (t + 1) ∧ M.det = (t + 1) ^ 8 + 1 := by
  have hs : t + 1 ≠ 0 := by linarith
  have hs10 : (t + 1) ^ 10 ≠ 0 := pow_ne_zero 10 hs
  intro J M
  have hJ : J = Matrix.fromBlocks (((t + 1) ^ 9) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((((t + 1) ^ 10)⁻¹ + (t + 1) ^ 8 - 9 * ((t + 1) ^ 2)⁻¹) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((-((t + 1) ^ 10)) • 1) ((-((t + 1) ^ 9) + 10 * (t + 1)⁻¹) • 1) := by
    dsimp only [J]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [sysVJac_def, ceA_def, ceAinv_def, ceAinvDeriv_def, sysXJac_def, Matrix.mul_apply,
        Fintype.sum_sum_type] <;> field_simp [hs, hs10] <;> ring
  dsimp only [M]
  rw [hJ, trace_reindex_fromBlocks_fin1, det_reindex_fromBlocks_fin1]
  constructor
  · field_simp [hs, hs10]; ring
  · field_simp [hs, hs10]; ring

private lemma min_norm_le_sqrt_of_mul_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b ≤ c) :
    a ≤ Real.sqrt c ∨ b ≤ Real.sqrt c := by
  rcases le_total a b with hle | hle
  · left; exact Real.le_sqrt_of_sq_le (by nlinarith)
  · right; exact Real.le_sqrt_of_sq_le (by nlinarith)

private lemma max_norm_ge_sqrt_of_mul_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a * b) :
    Real.sqrt c ≤ b ∨ Real.sqrt c ≤ a := by
  rcases le_total a b with hle | hle
  · left; exact Real.sqrt_le_iff.2 ⟨hb, by nlinarith⟩
  · right; exact Real.sqrt_le_iff.2 ⟨ha, by nlinarith⟩

private lemma norm_sq_of_sq_eq_neg_aux {w : ℂ} {m d : ℝ} (hd : 0 ≤ d)
    (hw : (w - (m : ℂ)) ^ 2 = -(d : ℂ)) : ‖w‖ ^ 2 = m ^ 2 + d := by
  have hsq : (w - (m : ℂ)) ^ 2 = (Complex.I * (Real.sqrt d : ℂ)) ^ 2 := by
    rw [hw, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hd]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · rw [← Complex.normSq_eq_norm_sq, show w = (m : ℂ) + (Real.sqrt d : ℂ) * Complex.I by
      linear_combination h, Complex.normSq_add_mul_I, Real.sq_sqrt hd]
  · rw [← Complex.normSq_eq_norm_sq, show w = (m : ℂ) + ((-Real.sqrt d : ℝ) : ℂ) * Complex.I by
      push_cast; linear_combination h, Complex.normSq_add_mul_I, neg_sq, Real.sq_sqrt hd]

/-- **Case 1 counterexample**: without uniform boundedness of
`A⁻¹ J_X A`, `(A⁻¹)' A → 0` alone does not imply asymptotic eigenvalue coincidence. -/
theorem app_firstorder_counterexample :
    (∀ t ≥ 0, ceA t * ceAinv t = 1 ∧ ceAinv t * ceA t = 1) ∧
    (∀ t ≥ 0, HasDerivAt ceAinv (ceAinvDeriv t) t ∧ HasDerivAt ceA (ceA' t) t ∧
      ceAinvDeriv t * ceA t = -ceAinv t * ceA' t) ∧
    Tendsto (fun t ↦ ceAinvDeriv t * ceA t) atTop (𝓝 0) ∧
    (∀ z ∈ spectrum ℂ ((sysXJac 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal),
      ‖z‖ = 1) ∧
    (∀ t ≥ 0, ∃ z ∈ spectrum ℂ ((sysVJac (ceA t) (ceAinv t) (ceAinvDeriv t) 0 1
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal),
      Real.sqrt ((t + 1) ^ 8 + 1) ≤ ‖z‖) ∧
    (∀ t ≥ 1, ∀ z ∈ spectrum ℂ ((sysVJac (ceA t) (ceAinv t) (ceAinvDeriv t) 0 1
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal),
      ‖z‖ = Real.sqrt ((t + 1) ^ 8 + 1)) ∧
    Tendsto (fun t : ℝ ↦ Real.sqrt ((t + 1) ^ 8 + 1)) atTop atTop := by
  refine ⟨fun t ht ↦ ceA_mul_ceAinv ht,
    fun t ht ↦ ⟨hasDerivAt_ceAinv t, hasDerivAt_ceA ht, ceAinvDeriv_mul_ceA_eq_neg ht⟩,
    tendsto_ceAinvDeriv_mul_ceA, ?_, ?_, ?_, ?_⟩
  · intro z hz; rw [ce_sysXJac_spectrum_eq] at hz; rcases hz with rfl | rfl <;> simp
  · intro t ht
    let J := sysVJac (ceA t) (ceAinv t) (ceAinvDeriv t) 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv (m := 1) (n := 1)
    obtain ⟨htr, hdet⟩ := ce_sysVJac_trace_det ht
    let tr : ℝ := 10 / (t + 1); let dt : ℝ := (t + 1) ^ 8 + 1
    let Δ : ℂ := ((tr ^ 2 - 4 * dt : ℝ) : ℂ)
    have hdeg : 0 < (Polynomial.X ^ 2 - Polynomial.C Δ).degree := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; decide
    obtain ⟨w, hw⟩ := Complex.exists_root hdeg
    have hw_sq : w ^ 2 = Δ := by simpa [sub_eq_zero] using hw
    let z₁ : ℂ := ((tr : ℂ) + w) / 2; let z₂ : ℂ := ((tr : ℂ) - w) / 2
    have hmem : ∀ z : ℂ, z ^ 2 - (tr : ℂ) * z + (dt : ℂ) = 0 →
        z ∈ spectrum ℂ (J.map Complex.ofReal) := fun z hz ↦ by
      rw [reindex_finSum_map_ofReal e J, mem_spectrum_ofReal_iff_aeval_charpoly,
        Matrix.charpoly_fin_two, htr, hdet]; simpa [tr, dt] using hz
    have hz₁_mem := hmem z₁ (by rw [show z₁ ^ 2 - (tr : ℂ) * z₁ + (dt : ℂ) = (w ^ 2 - Δ) / 4 by
      simp only [z₁, Δ]; push_cast; ring, hw_sq, sub_self, zero_div])
    have hz₂_mem := hmem z₂ (by rw [show z₂ ^ 2 - (tr : ℂ) * z₂ + (dt : ℂ) = (w ^ 2 - Δ) / 4 by
      simp only [z₂, Δ]; push_cast; ring, hw_sq, sub_self, zero_div])
    have hnorm_prod : dt ≤ ‖z₁‖ * ‖z₂‖ := by
      have hprod : z₁ * z₂ = (dt : ℂ) := by
        rw [← sub_eq_zero, show z₁ * z₂ - (dt : ℂ) = -(w ^ 2 - Δ) / 4 by
          simp only [z₁, z₂, Δ]; push_cast; ring, hw_sq, sub_self, neg_zero, zero_div]
      rw [← norm_mul, hprod, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rcases max_norm_ge_sqrt_of_mul_eq (norm_nonneg z₁) (norm_nonneg z₂) hnorm_prod with h | h
    · exact ⟨z₂, hz₂_mem, h⟩
    · exact ⟨z₁, hz₁_mem, h⟩
  · intro t ht z hz
    let J := sysVJac (ceA t) (ceAinv t) (ceAinvDeriv t) 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv (m := 1) (n := 1)
    obtain ⟨htr, hdet⟩ := ce_sysVJac_trace_det (by linarith : 0 ≤ t)
    rw [reindex_finSum_map_ofReal e J, mem_spectrum_ofReal_iff_aeval_charpoly,
      Matrix.charpoly_fin_two, htr, hdet] at hz
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap] at hz
    have hd_nonneg : 0 ≤ (t + 1) ^ 8 + 1 - 25 / (t + 1) ^ 2 := by
      have : (2 : ℝ) ^ 8 ≤ (t + 1) ^ 8 := by gcongr; linarith
      have : (4 : ℝ) ≤ (t + 1) ^ 2 := by nlinarith
      have : 25 / (t + 1) ^ 2 ≤ 25 / 4 := by gcongr
      linarith
    have hs : t + 1 ≠ 0 := by linarith
    have hsC : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast hs
    have hnsq := norm_sq_of_sq_eq_neg_aux (m := 5 / (t + 1)) hd_nonneg (by
      push_cast at hz ⊢; field_simp [hsC] at hz ⊢; linear_combination (↑t + 1) * hz)
    rw [← Real.sqrt_sq (norm_nonneg z),
      show ‖z‖ ^ 2 = (t + 1) ^ 8 + 1 by rw [hnsq]; field_simp [hs]; ring]
  · refine Filter.tendsto_atTop.2 fun b ↦ ?_
    have hg : Tendsto (fun t : ℝ ↦ (t + 1) ^ 8 + 1) atTop atTop := ((tendsto_pow_atTop
      (by norm_num)).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).atTop_add
      tendsto_const_nhds
    exact (hg.eventually_ge_atTop (b ^ 2)).mono fun t ht ↦ Real.le_sqrt_of_sq_le ht

/-- Vector-field spectral radius version of `app_firstorder_counterexample`. -/
theorem app_firstorder_counterexample_vecField (x y : Fin 1 ⊕ Fin 1 → ℝ) :
    (∀ t : ℝ, vecFieldSpectralRadius
        (sysXVec (fun _ ↦ 0) (fun _ ↦ 1) (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2))
        x t = 1) ∧
    Tendsto (fun t ↦ vecFieldSpectralRadius (sysVVec ceA ceAinv ceAinvDeriv (fun _ ↦ 0)
        (fun _ ↦ 1) (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)) y t) atTop atTop := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient f z = z := fun z ↦ by
    have hgrad : HasGradientAt f z z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt z using 1
      ext w; simp
    exact hgrad.gradient
  have hhess : ∀ u : Fin 1 → ℝ,
      TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 1) ℝ) f (WithLp.toLp 2 u) = 1 :=
    fun u ↦ by
      rw [TauCeti.hessianMatrix_def,
        show TauCeti.hessianOperator f (WithLp.toLp 2 u) = ContinuousLinearMap.id ℝ _ by
          rw [← TauCeti.fderiv_gradient, show gradient f = id from funext hf_grad, fderiv_id]]
      exact LinearMap.toMatrix_id (v₁ := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis)
  have hc2 : ∀ z : EuclideanSpace ℝ (Fin 1), ContDiffAt ℝ 2 f z := fun _ ↦
    ((contDiff_norm_sq ℝ).div_const 2).contDiffAt
  constructor
  · intro t
    have hspec : Dynamics.complexifiedSpectrum (vecFieldJacobian
        (sysXVec (fun _ ↦ 0) (fun _ ↦ 1) f) x t) =
        spectrum ℂ ((sysXJac 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal) := by
      rw [vecFieldJacobian_def, (hasFDerivAt_sysXVec (fun _ ↦ 0) (fun _ ↦ 1) f t
        (hc2 _)).fderiv, hhess]
      change Dynamics.complexifiedSpectrum
        (Matrix.toLin' (sysXJac 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ))) = _
      rw [Dynamics.complexifiedSpectrum_toLin'_eq_spectrum_map]; rfl
    rw [vecFieldSpectralRadius_def, linearSpectralRadius_def, hspec, ce_sysXJac_spectrum_eq,
      Set.image_pair]; simp
  · have hbound : ∀ᶠ t in atTop, Real.sqrt ((t + 1) ^ 8 + 1) ≤
        vecFieldSpectralRadius (sysVVec ceA ceAinv ceAinvDeriv (fun _ ↦ 0) (fun _ ↦ 1) f)
          y t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hspec : Dynamics.complexifiedSpectrum (vecFieldJacobian
          (sysVVec ceA ceAinv ceAinvDeriv (fun _ ↦ 0) (fun _ ↦ 1) f) y t) =
          spectrum ℂ ((sysVJac (ceA t) (ceAinv t) (ceAinvDeriv t) 0 1
            (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal) := by
        rw [vecFieldJacobian_def, (hasFDerivAt_sysVVec ceA ceAinv ceAinvDeriv
          (fun _ ↦ 0) (fun _ ↦ 1) f t (hc2 _)).fderiv, hhess]
        change Dynamics.complexifiedSpectrum (Matrix.toLin' _) = _
        rw [Dynamics.complexifiedSpectrum_toLin'_eq_spectrum_map]; rfl
      obtain ⟨z, hz, hznorm⟩ := app_firstorder_counterexample.2.2.2.2.1 t ht
      rw [vecFieldSpectralRadius_def]; exact le_linearSpectralRadius_of_mem (hspec ▸ hz) hznorm
    exact tendsto_atTop_mono' atTop hbound app_firstorder_counterexample.2.2.2.2.2.2

end Counterexample

/-! ### 3. Sharp Repairs: Time-Independent Invariance and Henrici Perturbation -/

section SharpRepairs

private lemma spectrum_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A Ainv M : Matrix n n ℂ} (hinv : Ainv * A = 1) :
    spectrum ℂ (Ainv * M * A) = spectrum ℂ M := by
  have hinv' : A * Ainv = 1 := mul_eq_one_comm.1 hinv
  have hA : IsUnit A := isUnit_iff_exists.2 ⟨Ainv, hinv', hinv⟩
  have hAinv : IsUnit Ainv := isUnit_iff_exists.2 ⟨A, hinv, hinv'⟩
  have hunit_conj : ∀ X : Matrix n n ℂ, IsUnit (Ainv * X * A) ↔ IsUnit X := fun X ↦
    ⟨fun h ↦ (show A * (Ainv * X * A) * Ainv = X by
      simp only [Matrix.mul_assoc, hinv', Matrix.mul_one, ← Matrix.mul_assoc A Ainv,
        Matrix.one_mul]) ▸ (hA.mul h).mul hAinv, fun h ↦ (hAinv.mul h).mul hA⟩
  ext z; rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  rw [show z • (1 : Matrix n n ℂ) - Ainv * M * A = Ainv * (z • (1 : Matrix n n ℂ) - M) * A by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hinv],
    hunit_conj]

/-- Spectral invariance for `Matrix.map Complex.ofReal` under `Ainv * A = 1`. -/
theorem spectrum_conj_map_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A Ainv M : Matrix n n ℝ} (hinv : Ainv * A = 1) :
    spectrum ℂ ((Ainv * M * A).map Complex.ofReal) = spectrum ℂ (M.map Complex.ofReal) := by
  have hinvC : Ainv.map Complex.ofRealHom * A.map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul, hinv]; ext i j; simp [Matrix.one_apply]
  change spectrum ℂ ((Ainv * M * A).map Complex.ofRealHom) = spectrum ℂ (M.map Complex.ofRealHom)
  rw [Matrix.map_mul, Matrix.map_mul]; exact spectrum_conj_of_mul_eq_one hinvC

/-- **Sharp repair 1 (time-independent similarity)**: `AinvDeriv = 0` and `Ainv * A = 1` give
identical complex spectra for `sysVJac` and `sysXJac`. -/
theorem app_firstorder_time_independent {d : ℕ}
    {A Ainv AinvDeriv : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hderiv : AinvDeriv = 0) (hinv : Ainv * A = 1)
    (a₁ a₂ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    spectrum ℂ ((sysVJac A Ainv AinvDeriv a₁ a₂ H).map Complex.ofReal) =
      spectrum ℂ ((sysXJac a₁ a₂ H).map Complex.ofReal) := by
  rw [sysVJac_def, hderiv, Matrix.zero_mul, zero_add]; exact spectrum_conj_map_of_mul_eq_one hinv

private lemma l2_opNorm_reindex_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (E : Matrix m m ℂ) :
    ‖Matrix.reindex e e E‖ ≤ ‖E‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.reindex e e E)).opNorm_le_bound
    (norm_nonneg E) fun x ↦ ?_
  let y : EuclideanSpace ℂ m := WithLp.toLp 2 (fun i ↦ x.ofLp (e i))
  have hy_norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp (by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.sum_comp])
  have hEy : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.reindex e e E)) x‖ =
      ‖(Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) E) y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
        Matrix.submatrix_apply, y]
      rw [← e.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by simp [e.symm_apply_apply])
  rw [hEy, ← hy_norm]; exact E.l2_opNorm_mulVec y

private lemma l2_opNorm_reindex_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℂ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e M) ?_
  have h := l2_opNorm_reindex_le e.symm (Matrix.reindex e e M)
  rwa [show Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M by ext i j; simp] at h

private lemma false_of_isEmpty_mem_spectrum {n : Type} [Fintype n] [DecidableEq n]
    (hne : ¬Nonempty n) {A : Matrix n n ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : False := by
  have : IsEmpty n := not_nonempty_iff.1 hne
  exact spectrum.mem_iff.1 hμ
    ((show algebraMap ℂ (Matrix n n ℂ) μ - A = 1 by ext i; exact isEmptyElim i) ▸ isUnit_one)

private lemma exists_mem_spectrum_norm_sub_le_of_norm_le {n : Type} [Fintype n] [DecidableEq n]
    {B E : Matrix n n ℂ} {C : ℝ} (hB : ‖B‖ ≤ C) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (B + E)) :
    ∃ lam ∈ spectrum ℂ B, ‖lam - μ‖ ≤
      max (‖E‖ * ∑ k ∈ Finset.range (Fintype.card n), (2 * C) ^ k)
        ((‖E‖ * ∑ k ∈ Finset.range (Fintype.card n), (2 * C) ^ k) ^
          (1 / (Fintype.card n : ℝ))) := by
  by_cases hne : Nonempty n
  · let : Nonempty n := hne
    let e := Fintype.equivFin n; let φ := Matrix.reindexAlgEquiv ℂ ℂ e
    let B' := Matrix.reindex e e B; let E' := Matrix.reindex e e E
    have hμ' : μ ∈ spectrum ℂ (B' + E') := by
      rw [← show φ (B + E) = B' + E' from map_add φ B E, AlgEquiv.spectrum_eq φ (B + E)]; exact hμ
    obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular B'
    let T := star U * B' * U; let D := Matrix.diagonal (fun i ↦ T i i); let N := T - D
    have hN : ∀ i j : Fin (Fintype.card n), j ≤ i → N i j = 0 := fun i j hji ↦ by
      rcases hji.eq_or_lt with rfl | hlt
      · simp [N, D]
      · simp [N, D, Matrix.diagonal_apply_ne _ hlt.ne', show T i j = 0 from hT hlt]
    have hT_norm : ‖T‖ = ‖B‖ := by
      change ‖((⟨star U, Unitary.star_mem hU⟩ : unitary (Matrix _ _ ℂ)) : Matrix _ _ ℂ) *
        B' * ((⟨U, hU⟩ : unitary (Matrix _ _ ℂ)) : Matrix _ _ ℂ)‖ = ‖B‖
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_reindex_eq]
    have hD_norm : ‖D‖ ≤ C := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg ((norm_nonneg B).trans hB)).2 fun i ↦
        (Matrix.norm_apply_le_l2_opNorm T i i).trans (hT_norm.symm ▸ hB)
    have hN_norm : ‖N‖ ≤ 2 * C := (norm_sub_le T D).trans (by linarith [hT_norm.symm ▸ hB, hD_norm])
    obtain ⟨lam, hlam, hdist⟩ := Matrix.henrici_exists_mem_spectrum_norm_sub_le
      hU (add_sub_cancel D T).symm (Matrix.isDiag_diagonal _) hN hμ'
    refine ⟨lam, (AlgEquiv.spectrum_eq φ B).symm ▸ hlam, hdist.trans ?_⟩
    set θ' := ‖E'‖ * ∑ k ∈ Finset.range (Fintype.card (Fin (Fintype.card n))), ‖N‖ ^ k
    set θ := ‖E‖ * ∑ k ∈ Finset.range (Fintype.card n), (2 * C) ^ k
    have hθ_le : θ' ≤ θ := by
      dsimp only [θ', θ]
      rw [Fintype.card_fin, l2_opNorm_reindex_eq e E]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg N) hN_norm k) (norm_nonneg E)
    have hpow_le : θ' ^ (1 / (Fintype.card n : ℝ)) ≤ θ ^ (1 / (Fintype.card n : ℝ)) :=
      Real.rpow_le_rpow (mul_nonneg (norm_nonneg E')
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg N) _)) hθ_le (by positivity)
    simp only [Fintype.card_fin]; exact max_le_max hθ_le hpow_le
  · exact False.elim (false_of_isEmpty_mem_spectrum hne hμ)

private lemma eventually_norm_sub_lt_of_tendsto_zero {n : Type} [Fintype n] [DecidableEq n]
    {B E : ℝ → Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C) (hB : ∀ᶠ t in atTop, ‖B t‖ ≤ C)
    (hE : Tendsto E atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ μ ∈ spectrum ℂ (B t + E t), ∃ lam ∈ spectrum ℂ (B t), ‖lam - μ‖ < ε := by
  by_cases hne : Nonempty n
  · let : Nonempty n := hne
    let m : ℕ := Fintype.card n; have hm_pos : 0 < m := Fintype.card_pos
    let K : ℝ := ∑ k ∈ Finset.range m, (2 * C) ^ k
    have hK_pos : 0 < K := by
      have : (1 : ℝ) ≤ K := (Finset.single_le_sum (fun k _ ↦ pow_nonneg (by positivity) k)
        (Finset.mem_range.2 hm_pos)).trans_eq' (by simp); linarith
    let δ : ℝ := min (ε / 2) ((ε / 2) ^ m)
    have hδ_pos : 0 < δ := lt_min (by linarith) (pow_pos (by linarith) m)
    have hsmall : ∀ᶠ t in atTop, ‖E t‖ < δ / K := (by simpa using hE.norm :
      Tendsto (fun t ↦ ‖E t‖) atTop (𝓝 0)).eventually (gt_mem_nhds (div_pos hδ_pos hK_pos))
    filter_upwards [hB, hsmall] with t hBt hEt μ hμ
    obtain ⟨lam, hlam, hle⟩ := exists_mem_spectrum_norm_sub_le_of_norm_le hBt hμ
    refine ⟨lam, hlam, hle.trans_lt ?_⟩
    set θ : ℝ := ‖E t‖ * K
    have hθ_lt : θ < δ :=
      (mul_lt_mul_of_pos_right hEt hK_pos).trans_eq (div_mul_cancel₀ _ hK_pos.ne')
    have h1 : θ < ε := hθ_lt.trans_le ((min_le_left _ _).trans (by linarith))
    have h2 : θ ^ (1 / (m : ℝ)) < ε := by
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
      have hexp : ((ε / 2) ^ m) ^ (1 / (m : ℝ)) = ε / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          mul_one_div_cancel hm_r.ne', Real.rpow_one]
      have hlt1 := Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) hK_pos.le) hθ_lt.le
        (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      have hlt2 := Real.rpow_le_rpow hδ_pos.le (min_le_right (ε / 2) ((ε / 2) ^ m))
        (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      linarith [hlt1.trans (hlt2.trans_eq hexp)]
    exact max_lt h1 h2
  · filter_upwards with t μ hμ; exact False.elim (false_of_isEmpty_mem_spectrum hne hμ)

/-- **Sharp repair 2 (bounded-similarity Henrici perturbation)**: if `Ainv t * A t = 1`
eventually, `(Ainv t * sysXJac ... * A t).map Complex.ofReal` is uniformly bounded, and
`(AinvDeriv t * A t).map Complex.ofReal → 0`, then the complex spectra of `sysVJac` and
`sysXJac` converge to each other in Hausdorff distance. -/
theorem app_firstorder_repaired_henrici {d : ℕ}
    {A Ainv AinvDeriv : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {a₁ a₂ : ℝ → ℝ} {H : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hAinv_mul : ∀ᶠ t in atTop, Ainv t * A t = 1)
    (hB_bdd : ∃ C T : ℝ, ∀ t ≥ T,
      ‖(Ainv t * sysXJac (a₁ t) (a₂ t) (H t) * A t).map Complex.ofReal‖ ≤ C)
    (hE_tendsto : Tendsto (fun t ↦ (AinvDeriv t * A t).map Complex.ofReal) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ t in atTop,
      (∀ μ ∈ spectrum ℂ ((sysVJac (A t) (Ainv t) (AinvDeriv t) (a₁ t) (a₂ t)
          (H t)).map Complex.ofReal),
        ∃ lam ∈ spectrum ℂ ((sysXJac (a₁ t) (a₂ t) (H t)).map Complex.ofReal), ‖lam - μ‖ < ε) ∧
      (∀ lam ∈ spectrum ℂ ((sysXJac (a₁ t) (a₂ t) (H t)).map Complex.ofReal),
        ∃ μ ∈ spectrum ℂ ((sysVJac (A t) (Ainv t) (AinvDeriv t) (a₁ t) (a₂ t)
            (H t)).map Complex.ofReal), ‖μ - lam‖ < ε) := by
  obtain ⟨C, T, hCT⟩ := hB_bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCT T le_rfl)
  let B := fun t ↦ (Ainv t * sysXJac (a₁ t) (a₂ t) (H t) * A t).map Complex.ofReal
  let E := fun t ↦ (AinvDeriv t * A t).map Complex.ofReal
  let V := fun t ↦ (sysVJac (A t) (Ainv t) (AinvDeriv t) (a₁ t) (a₂ t) (H t)).map Complex.ofReal
  have hV_eq : ∀ t, V t = B t + E t := fun t ↦ by ext i j; simp [V, B, E, sysVJac_def, add_comm]
  have hB_ev : ∀ᶠ t in atTop, ‖B t‖ ≤ C := (eventually_ge_atTop T).mono hCT
  have hE1 : ∀ᶠ t in atTop, ‖E t‖ ≤ 1 := (by simpa using hE_tendsto.norm :
    Tendsto (fun t ↦ ‖E t‖) atTop (𝓝 0)).eventually (Iic_mem_nhds zero_lt_one)
  have hV_ev : ∀ᶠ t in atTop, ‖V t‖ ≤ C + 1 := by
    filter_upwards [hB_ev, hE1] with t hBt hEt
    rw [hV_eq t]; exact (norm_add_le _ _).trans (add_le_add hBt hEt)
  have hE_neg : Tendsto (fun t ↦ -E t) atTop (𝓝 0) := by simpa using hE_tendsto.neg
  intro ε hε
  filter_upwards [hAinv_mul, eventually_norm_sub_lt_of_tendsto_zero hC0 hB_ev hE_tendsto hε,
    eventually_norm_sub_lt_of_tendsto_zero (by linarith) hV_ev hE_neg hε] with t ht_inv hf hb
  have hspecB := spectrum_conj_map_of_mul_eq_one (M := sysXJac (a₁ t) (a₂ t) (H t)) ht_inv
  refine ⟨fun μ hμ ↦ ?_, fun lam hlam ↦ ?_⟩
  · change μ ∈ spectrum ℂ (V t) at hμ; rw [hV_eq t] at hμ
    obtain ⟨lam, hlam, hdist⟩ := hf μ hμ; exact ⟨lam, hspecB ▸ hlam, hdist⟩
  · rw [← hspecB] at hlam
    change lam ∈ spectrum ℂ (B t) at hlam
    rw [show B t = V t + (-E t) by rw [hV_eq t]; abel] at hlam
    exact hb lam hlam

end SharpRepairs

/-! ### 4. NAG Similarity Matrix Verification -/

section NAGVerification

/-- NAG similarity matrix `A(a) = [[I, 0], [-a I, a I]]` on `Fin d ⊕ Fin d`. -/
noncomputable def nagA {d : ℕ} (a : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 (-a • 1) (a • 1)

theorem nagA_def {d : ℕ} (a : ℝ) :
    nagA (d := d) a = Matrix.fromBlocks 1 0 (-a • 1) (a • 1) := by rfl

/-- Inverse of the NAG similarity matrix: `nagAinv(a) = [[I, 0], [I, a⁻¹ I]]`. -/
noncomputable def nagAinv {d : ℕ} (a : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 1 (a⁻¹ • 1)

theorem nagAinv_def {d : ℕ} (a : ℝ) :
    nagAinv (d := d) a = Matrix.fromBlocks 1 0 1 (a⁻¹ • 1) := by rfl

/-- Derivative `[[0, 0], [0, (-a' / a²) I]]` of `nagAinv (a t)`. -/
noncomputable def nagAinvDeriv {d : ℕ} (a a' : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 0 0 ((-a' / a ^ 2) • 1)

theorem nagAinvDeriv_def {d : ℕ} (a a' : ℝ) :
    nagAinvDeriv (d := d) a a' = Matrix.fromBlocks 0 0 0 ((-a' / a ^ 2) • 1) := by rfl

/-- `nagA a` and `nagAinv a` are two-sided inverses whenever `a ≠ 0`. -/
theorem nagA_mul_nagAinv {d : ℕ} {a : ℝ} (ha : a ≠ 0) :
    nagA (d := d) a * nagAinv (d := d) a = 1 ∧
      nagAinv (d := d) a * nagA (d := d) a = 1 := by
  constructor
  · rw [nagA_def, nagAinv_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_one, Matrix.mul_one, neg_smul, neg_add_cancel]
    · rw [Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ ha, one_smul]
  · rw [nagA_def, nagAinv_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · rw [Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_neg,
        inv_mul_cancel₀ ha, neg_smul, one_smul, add_neg_cancel]
    · rw [Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ ha, one_smul]

/-- Exact block formula `(A⁻¹)' A = [[0, 0], [(a'/a) I, (-a'/a) I]]` for `a ≠ 0`. -/
theorem nagAinvDeriv_mul_nagA {d : ℕ} {a a' : ℝ} (ha : a ≠ 0) :
    nagAinvDeriv (d := d) a a' * nagA (d := d) a =
      Matrix.fromBlocks 0 0 ((a' / a) • 1) (-(a' / a) • 1) := by
  simp only [nagAinvDeriv_def, nagA_def, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
  congr 1 <;> congr 1 <;> field_simp [ha]

/-- Derivative of `t ↦ nagAinv (a t)`. -/
theorem hasDerivAt_nagAinv {d : ℕ} {a : ℝ → ℝ} {a' t : ℝ}
    (ha : HasDerivAt a a' t) (hne : a t ≠ 0) :
    HasDerivAt (fun s ↦ nagAinv (d := d) (a s)) (nagAinvDeriv (d := d) (a t) a') t := by
  rw [hasDerivAt_matrix_iff_entrywise]
  have hinv : HasDerivAt (fun s ↦ (a s)⁻¹) (-a' / a t ^ 2) t :=
    (ha.inv hne).congr_deriv (by rw [neg_div])
  rintro (i | i) (j | j) <;> try (simp [nagAinv_def, nagAinvDeriv_def, hasDerivAt_const]; done)
  by_cases hij : i = j
  · subst hij; simpa [nagAinv_def, nagAinvDeriv_def] using hinv
  · simp [nagAinv_def, nagAinvDeriv_def, hij, hasDerivAt_const]

/-- Whenever `a(t) ≠ 0` eventually and `a'(t)/a(t) → 0`, `(A⁻¹)' A → 0` as `t → ∞`. -/
theorem tendsto_nagAinvDeriv_mul_nagA {d : ℕ} {a a' : ℝ → ℝ}
    (hne : ∀ᶠ t in atTop, a t ≠ 0) (hlim : Tendsto (fun t ↦ a' t / a t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ nagAinvDeriv (d := d) (a t) (a' t) * nagA (d := d) (a t)) atTop (𝓝 0) := by
  rw [tendsto_matrix_iff_entrywise]
  have hev : (fun t ↦ nagAinvDeriv (d := d) (a t) (a' t) * nagA (d := d) (a t)) =ᶠ[atTop]
      fun t ↦ Matrix.fromBlocks 0 0 ((a' t / a t) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (-(a' t / a t) • 1) := hne.mono fun t ht ↦ nagAinvDeriv_mul_nagA ht
  have hneg : Tendsto (fun t ↦ -(a' t / a t)) atTop (𝓝 0) := by simpa using hlim.neg
  rintro (i | i) (j | j)
  · exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun t ht ↦ by simp [ht])
  · exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun t ht ↦ by simp [ht])
  · by_cases hij : i = j
    · subst hij; exact hlim.congr' (hev.mono fun t ht ↦ by simp [ht])
    · exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun t ht ↦ by simp [ht, hij])
  · by_cases hij : i = j
    · subst hij; exact hneg.congr' (hev.mono fun t ht ↦ by simp [ht])
    · exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun t ht ↦ by simp [ht, hij])

/-- Exact block computation showing `sysVJac` for `nagA a` with `a₁ = a - a'/a` equals
`[[-a I, a I], [-(a₂/a) H, 0]]`, matching `\eqref{NAG}`. -/
theorem sysVJac_nag {d : ℕ} {a a' a₁ a₂ : ℝ} (ha : a ≠ 0) (ha₁ : a₁ = a - a' / a)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    sysVJac (nagA a) (nagAinv a) (nagAinvDeriv a a') a₁ a₂ H =
      Matrix.fromBlocks (-a • 1) (a • 1) (-(a₂ / a) • H) 0 := by
  rw [sysVJac_def, nagAinvDeriv_mul_nagA ha]
  have hX : sysXJac a₁ a₂ H * nagA a =
      Matrix.fromBlocks (-a • 1) (a • 1) (-a₂ • H + (a₁ * a) • 1) ((-a₁ * a) • 1) := by
    rw [sysXJac_def, nagA_def, Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.zero_mul, zero_add, Matrix.one_mul]
    · rw [Matrix.zero_mul, zero_add, Matrix.one_mul]
    · rw [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        neg_mul_neg, neg_smul]
    · rw [Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have hAXA : nagAinv a * sysXJac a₁ a₂ H * nagA a =
      Matrix.fromBlocks (-a • 1) (a • 1) ((a₁ - a) • 1 - (a₂ / a) • H) ((a - a₁) • 1) := by
    rw [Matrix.mul_assoc, hX, nagAinv_def, Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [ha]
      ring
    · rw [Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [ha]
      ring
  rw [hAXA, Matrix.fromBlocks_add]
  congr 1
  · rw [zero_add]
  · rw [zero_add]
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, ha₁]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.one_apply,
      smul_eq_mul, ha₁]
    ring

private lemma nonempty_spectrum_of_neZero {d : ℕ} [NeZero d] (H : Matrix (Fin d) (Fin d) ℂ) :
    (spectrum ℂ H).Nonempty := by
  have hdeg : 0 < H.charpoly.degree := Polynomial.natDegree_pos_iff_degree_pos.1
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact NeZero.pos d)
  obtain ⟨lam, hlam⟩ := Complex.exists_root hdeg
  refine ⟨lam, ?_⟩
  rwa [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']

private lemma mem_spectrum_fromBlocks_scalar_iff {d : ℕ} [NeZero d]
    (H : Matrix (Fin d) (Fin d) ℝ) (p q r s : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((Matrix.fromBlocks (p • (1 : Matrix (Fin d) (Fin d) ℝ))
        (q • (1 : Matrix (Fin d) (Fin d) ℝ)) (r • H) (s • 1)).map Complex.ofReal) ↔
      ∃ lam ∈ spectrum ℂ (H.map Complex.ofReal),
        (z - (p : ℂ)) * (z - (s : ℂ)) - (q : ℂ) * ((r : ℂ) * lam) = 0 := by
  let HC := H.map Complex.ofReal
  let MC : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
    Matrix.fromBlocks ((p : ℂ) • 1) ((q : ℂ) • 1) ((r : ℂ) • HC) ((s : ℂ) • 1)
  have hMC : (Matrix.fromBlocks (p • (1 : Matrix (Fin d) (Fin d) ℝ))
      (q • (1 : Matrix (Fin d) (Fin d) ℝ)) (r • H) (s • 1)).map Complex.ofReal = MC := by
    ext (i | i) (j | j) <;> simp [MC, HC, Matrix.one_apply] <;> split_ifs <;> simp
  rw [hMC, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  have hneH := nonempty_spectrum_of_neZero HC
  constructor
  · rintro ⟨w, hw_ne, hw_eq⟩
    let u := w ∘ Sum.inl; let v := w ∘ Sum.inr
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h; push Not at h
      exact hw_ne (funext fun i ↦ match i with
        | .inl k => congrFun h.1 k | .inr k => congrFun h.2 k)
    have hr1 : (p : ℂ) • u + (q : ℂ) • v = z • u := by
      ext i; simpa [MC, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, u, v]
        using congrFun hw_eq (Sum.inl i)
    have hr2 : (r : ℂ) • (HC *ᵥ u) + (s : ℂ) • v = z • v := by
      ext i; simpa [MC, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, u, v]
        using congrFun hw_eq (Sum.inr i)
    by_cases hq : (q : ℂ) = 0
    · obtain ⟨lam, hlam⟩ := hneH
      by_cases hu : u = 0
      · have h0 := (smul_eq_zero.1 (by rw [sub_smul, show (s : ℂ) • v = z • v by
          simpa [hu] using hr2, sub_self] : (z - (s : ℂ)) • v = 0)).resolve_right
          (huv.resolve_left (not_not.2 hu))
        exact ⟨lam, hlam, by rw [hq, sub_eq_zero.1 h0]; ring⟩
      · have h0 := (smul_eq_zero.1 (by rw [sub_smul, ← hr1, hq, zero_smul, add_zero, sub_self] :
          (z - (p : ℂ)) • u = 0)).resolve_right hu
        exact ⟨lam, hlam, by rw [hq, sub_eq_zero.1 h0]; ring⟩
    · have hu : u ≠ 0 := fun hu0 ↦ by
        rw [hu0, smul_zero, zero_add, smul_zero] at hr1
        exact (smul_eq_zero.1 hr1).elim hq (fun hv ↦ huv.elim (· hu0) (· hv))
      have hqv : (q : ℂ) • v = (z - (p : ℂ)) • u := by rw [sub_smul, ← hr1]; abel
      have hcomb : ((q : ℂ) * (r : ℂ)) • (HC *ᵥ u) = ((z - (p : ℂ)) * (z - (s : ℂ))) • u := by
        have hq2 := congr_arg ((q : ℂ) • ·) hr2
        rw [smul_add, smul_comm (q : ℂ) (s : ℂ), smul_comm (q : ℂ) z, hqv, smul_smul, smul_smul,
          smul_smul] at hq2
        rw [show ((z - (p : ℂ)) * (z - (s : ℂ))) • u =
          (z * (z - (p : ℂ))) • u - ((s : ℂ) * (z - (p : ℂ))) • u by
          rw [← sub_smul]; congr 1; ring, eq_sub_iff_add_eq, hq2]
      by_cases hqr : (q : ℂ) * (r : ℂ) = 0
      · obtain ⟨lam, hlam⟩ := hneH; rw [hqr, zero_smul] at hcomb
        have h0 := (smul_eq_zero.1 hcomb.symm).resolve_right hu
        exact ⟨lam, hlam, by rw [(mul_eq_zero.1 hqr).resolve_left hq, zero_mul, mul_zero,
          sub_zero, h0]⟩
      · refine ⟨((z - (p : ℂ)) * (z - (s : ℂ))) / ((q : ℂ) * (r : ℂ)),
          Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨u, hu, ?_⟩, ?_⟩
        · rw [← inv_smul_smul₀ hqr (HC *ᵥ u), hcomb, smul_smul, inv_mul_eq_div]
        · rw [← mul_assoc, mul_div_cancel₀ _ hqr, sub_self]
  · rintro ⟨lam, hlam, heq⟩
    obtain ⟨u, hu_ne, hu_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hlam
    change HC *ᵥ u = lam • u at hu_eig
    by_cases hq : (q : ℂ) = 0
    · rw [hq, zero_mul, sub_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at heq
      rcases heq with rfl | rfl
      · by_cases hps : (p : ℂ) = (s : ℂ)
        · refine ⟨Sum.elim 0 u, fun h0 ↦ hu_ne (funext fun i ↦ congrFun h0 (Sum.inr i)), ?_⟩
          ext (i | i) <;> simp [MC, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, hq, hps]
        · refine ⟨Sum.elim (((p : ℂ) - (s : ℂ)) • u) (((r : ℂ) * lam) • u), fun h0 ↦ ?_, ?_⟩
          · exact (smul_eq_zero.1 (funext fun i ↦ congrFun h0 (Sum.inl i))).elim
              (fun h ↦ hps (sub_eq_zero.1 h)) hu_ne
          · ext (i | i)
            · simp [MC, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hq]
            · simp [MC, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                Matrix.mulVec_smul, hu_eig]; ring
      · refine ⟨Sum.elim 0 u, fun h0 ↦ hu_ne (funext fun i ↦ congrFun h0 (Sum.inr i)), ?_⟩
        ext (i | i) <;> simp [MC, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, hq]
    · refine ⟨Sum.elim ((q : ℂ) • u) ((z - (p : ℂ)) • u), fun h0 ↦ ?_, ?_⟩
      · exact (smul_eq_zero.1 (funext fun i ↦ congrFun h0 (Sum.inl i))).elim hq hu_ne
      · ext (i | i)
        · simp [MC, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ring
        · simp [MC, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_smul, hu_eig]; linear_combination -heq * u i

private lemma dist_quadratic_to_limit_roots {c t L : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    {lam z : ℂ} (hz : z ^ 2 + ((c / t : ℝ) : ℂ) * z + lam / (L : ℂ) = 0) :
    ∃ w : ℂ, w ^ 2 + lam / (L : ℂ) = 0 ∧
      ‖z - w‖ ≤ Real.sqrt ((c / t) * max 1 (c / t + ‖lam / (L : ℂ)‖)) := by
  have hdeg : 0 < (Polynomial.X ^ 2 + Polynomial.C (lam / (L : ℂ))).degree := by
    rw [Polynomial.degree_X_pow_add_C (by norm_num)]; decide
  obtain ⟨w, hw⟩ := Complex.exists_root hdeg
  have hw_sq : w ^ 2 + lam / (L : ℂ) = 0 := by simpa using hw
  have hzn_le : ‖z‖ ≤ max 1 (c / t + ‖lam / (L : ℂ)‖) := by
    by_cases hz1 : ‖z‖ ≤ 1
    · exact hz1.trans (le_max_left _ _)
    · push Not at hz1
      have hsq : ‖z‖ ^ 2 ≤ (c / t + ‖lam / (L : ℂ)‖) * ‖z‖ := calc
        ‖z‖ ^ 2 = ‖((c / t : ℝ) : ℂ) * z + lam / (L : ℂ)‖ := by
          rw [← norm_pow, show z ^ 2 = -(((c / t : ℝ) : ℂ) * z + lam / (L : ℂ)) by
            linear_combination hz, norm_neg]
        _ ≤ (c / t) * ‖z‖ + ‖lam / (L : ℂ)‖ := (norm_add_le _ _).trans_eq (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc ht.le)])
        _ ≤ (c / t + ‖lam / (L : ℂ)‖) * ‖z‖ := by
          rw [add_mul]; gcongr; exact le_mul_of_one_le_right (norm_nonneg _) hz1.le
      exact (show ‖z‖ ≤ c / t + ‖lam / (L : ℂ)‖ by nlinarith).trans (le_max_right _ _)
  have hprod : ‖z - w‖ * ‖z - (-w)‖ ≤ (c / t) * max 1 (c / t + ‖lam / (L : ℂ)‖) := by
    rw [← norm_mul, show (z - w) * (z - (-w)) = -(((c / t : ℝ) : ℂ) * z) by
      linear_combination hz - hw_sq, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hc ht.le)]
    exact mul_le_mul_of_nonneg_left hzn_le (div_nonneg hc ht.le)
  rcases min_norm_le_sqrt_of_mul_le (norm_nonneg (z - w)) (norm_nonneg (z - (-w))) hprod with h | h
  · exact ⟨w, hw_sq, h⟩
  · exact ⟨-w, by simpa [neg_sq] using hw_sq, h⟩

private lemma dist_limit_root_to_quadratic (c : ℝ) {t L : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    {lam w : ℂ} (hw : w ^ 2 + lam / (L : ℂ) = 0) :
    ∃ z : ℂ, z ^ 2 + ((c / t : ℝ) : ℂ) * z + lam / (L : ℂ) = 0 ∧
      ‖w - z‖ ≤ Real.sqrt ((c / t) * ‖w‖) := by
  let Δ : ℂ := ((c / (2 * t) : ℝ) : ℂ) ^ 2 - lam / (L : ℂ)
  have hdeg : 0 < (Polynomial.X ^ 2 - Polynomial.C Δ).degree := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; decide
  obtain ⟨r, hr⟩ := Complex.exists_root hdeg
  have hr_sq : r ^ 2 = Δ := by simpa [sub_eq_zero] using hr
  let z₁ : ℂ := -((c / (2 * t) : ℝ) : ℂ) + r; let z₂ : ℂ := -((c / (2 * t) : ℝ) : ℂ) - r
  have hz₁ : z₁ ^ 2 + ((c / t : ℝ) : ℂ) * z₁ + lam / (L : ℂ) = 0 := by
    rw [show z₁ ^ 2 + ((c / t : ℝ) : ℂ) * z₁ + lam / (L : ℂ) = r ^ 2 - Δ by
      simp only [z₁, Δ]; push_cast; ring, hr_sq, sub_self]
  have hz₂ : z₂ ^ 2 + ((c / t : ℝ) : ℂ) * z₂ + lam / (L : ℂ) = 0 := by
    rw [show z₂ ^ 2 + ((c / t : ℝ) : ℂ) * z₂ + lam / (L : ℂ) = r ^ 2 - Δ by
      simp only [z₂, Δ]; push_cast; ring, hr_sq, sub_self]
  have hprod : ‖w - z₁‖ * ‖w - z₂‖ ≤ (c / t) * ‖w‖ := by
    rw [← norm_mul, show (w - z₁) * (w - z₂) = ((c / t : ℝ) : ℂ) * w by
      rw [show (w - z₁) * (w - z₂) = w ^ 2 + lam / (L : ℂ) + ((c / t : ℝ) : ℂ) * w - (r ^ 2 - Δ)
        by simp only [z₁, z₂, Δ]; push_cast; ring, hw, hr_sq, sub_self, zero_add, sub_zero],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc ht.le)]
  rcases min_norm_le_sqrt_of_mul_le (norm_nonneg (w - z₁)) (norm_nonneg (w - z₂)) hprod with h | h
  · exact ⟨z₁, hz₁, h⟩
  · exact ⟨z₂, hz₂, h⟩

/-- Characterization of limit roots `w ^ 2 + r / L = 0` for `r ≥ 0` and `L > 0` as
`± i √(r / L)`. -/
theorem limit_root_eq_pm_I_sqrt {r L : ℝ} (hr : 0 ≤ r) (hL : 0 < L) (w : ℂ) :
    w ^ 2 + ((r : ℂ) / (L : ℂ)) = 0 ↔
      w = Complex.I * (Real.sqrt (r / L) : ℂ) ∨ w = -(Complex.I * (Real.sqrt (r / L) : ℂ)) := by
  have hsq : (Complex.I * (Real.sqrt (r / L) : ℂ)) ^ 2 = -((r : ℂ) / (L : ℂ)) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hr hL.le)]
    push_cast; ring
  rw [add_eq_zero_iff_eq_neg, ← hsq, sq_eq_sq_iff_eq_or_eq_neg]

/-- **NAG similarity verification**: for `α(t) = t^2 / L` (`0 < L`),
`a(t) = 2/t`, `a₁(t) = 3/t`, `a₂(t) = 1/L`, `nagA` and `nagAinv` are inverses, `(A⁻¹)' A → 0`,
`sysVJac` matches `\eqref{NAG}`, and the spectra of `sysVJac` and `sysXJac` converge to each
other and to `{w | ∃ lam, w^2 + lam / L = 0}`. -/
theorem app_firstorder_nag_verification {d : ℕ} {L : ℝ} (hL : 0 < L)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    let a : ℝ → ℝ := fun t ↦ 2 / t
    let a' : ℝ → ℝ := fun t ↦ -2 / t ^ 2
    let a₁ : ℝ → ℝ := fun t ↦ 3 / t
    let a₂ : ℝ → ℝ := fun _ ↦ 1 / L
    (∀ t > 0, nagA (d := d) (a t) * nagAinv (d := d) (a t) = 1 ∧
      nagAinv (d := d) (a t) * nagA (d := d) (a t) = 1) ∧
    (∀ t > 0, HasDerivAt (fun s ↦ nagAinv (d := d) (a s)) (nagAinvDeriv (d := d) (a t) (a' t)) t) ∧
    (∀ t > 0, nagAinvDeriv (d := d) (a t) (a' t) * nagA (d := d) (a t) =
      Matrix.fromBlocks 0 0 ((-1 / t) • 1) ((1 / t) • 1)) ∧
    Tendsto (fun t ↦ nagAinvDeriv (d := d) (a t) (a' t) * nagA (d := d) (a t)) atTop (𝓝 0) ∧
    (∀ t > 0, sysVJac (nagA (a t)) (nagAinv (a t)) (nagAinvDeriv (a t) (a' t)) (a₁ t) (a₂ t) H =
      Matrix.fromBlocks (-(2 / t) • 1) ((2 / t) • 1) (-(t / (2 * L)) • H) 0) ∧
    (∀ [NeZero d] (ε : ℝ), 0 < ε → ∀ᶠ t in atTop,
      (∀ μ ∈ spectrum ℂ ((sysVJac (nagA (a t)) (nagAinv (a t)) (nagAinvDeriv (a t) (a' t))
          (a₁ t) (a₂ t) H).map Complex.ofReal),
        ∃ z ∈ spectrum ℂ ((sysXJac (a₁ t) (a₂ t) H).map Complex.ofReal), ‖z - μ‖ < ε) ∧
      (∀ z ∈ spectrum ℂ ((sysXJac (a₁ t) (a₂ t) H).map Complex.ofReal),
        ∃ μ ∈ spectrum ℂ ((sysVJac (nagA (a t)) (nagAinv (a t)) (nagAinvDeriv (a t) (a' t))
            (a₁ t) (a₂ t) H).map Complex.ofReal), ‖μ - z‖ < ε) ∧
      (∀ μ ∈ spectrum ℂ ((sysVJac (nagA (a t)) (nagAinv (a t)) (nagAinvDeriv (a t) (a' t))
          (a₁ t) (a₂ t) H).map Complex.ofReal),
        ∃ lam ∈ spectrum ℂ (H.map Complex.ofReal), ∃ w : ℂ,
          w ^ 2 + lam / (L : ℂ) = 0 ∧ ‖w - μ‖ < ε)) := by
  intro a a' a₁ a₂
  have ha_deriv : ∀ t > 0, HasDerivAt a (a' t) t := fun t ht ↦
    (((hasDerivAt_id t).inv ht.ne').const_mul (2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [a, div_eq_mul_inv]) |>.congr_deriv
      (by simp [a', div_eq_mul_inv, neg_mul])
  have ha_ne : ∀ t > 0, a t ≠ 0 := fun t ht ↦ div_ne_zero two_ne_zero ht.ne'
  have hdiv_eq : ∀ t > 0, a' t / a t = -1 / t := fun t ht ↦ by simp [a, a']; field_simp [ht.ne']
  have ha₁_eq : ∀ t > 0, a₁ t = a t - a' t / a t := fun t ht ↦ by
    rw [hdiv_eq t ht]; simp [a, a₁]; ring
  have hV_eq : ∀ t > 0,
      sysVJac (nagA (a t)) (nagAinv (a t)) (nagAinvDeriv (a t) (a' t)) (a₁ t) (a₂ t) H =
        Matrix.fromBlocks (-(2 / t) • 1) ((2 / t) • 1) (-(t / (2 * L)) • H) 0 := fun t ht ↦ by
    rw [sysVJac_nag (ha_ne t ht) (ha₁_eq t ht) H]; congr 1
    simp only [a, a₂]; congr 1; field_simp [ht.ne', hL.ne']
  refine ⟨fun t ht ↦ nagA_mul_nagAinv (ha_ne t ht),
    fun t ht ↦ hasDerivAt_nagAinv (ha_deriv t ht) (ha_ne t ht),
    fun t ht ↦ by rw [nagAinvDeriv_mul_nagA (ha_ne t ht), hdiv_eq t ht]; simp [neg_div],
    ?_, hV_eq, ?_⟩
  · refine tendsto_nagAinvDeriv_mul_nagA ((eventually_gt_atTop (0 : ℝ)).mono ha_ne) ?_
    exact (by simpa using tendsto_inv_atTop_zero.const_mul (-1 : ℝ) :
      Tendsto (fun t : ℝ ↦ -(1 : ℝ) * t⁻¹) atTop (𝓝 0)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp only; rw [hdiv_eq t ht]; ring)
  · intro _ ε hε
    have hV_spec : ∀ t > 0, ∀ μ : ℂ, μ ∈ spectrum ℂ ((sysVJac (nagA (a t)) (nagAinv (a t))
          (nagAinvDeriv (a t) (a' t)) (a₁ t) (a₂ t) H).map Complex.ofReal) ↔
          ∃ lam ∈ spectrum ℂ (H.map Complex.ofReal),
            μ ^ 2 + ((2 / t : ℝ) : ℂ) * μ + lam / (L : ℂ) = 0 := fun t ht μ ↦ by
      rw [hV_eq t ht, ← zero_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ),
        mem_spectrum_fromBlocks_scalar_iff]
      refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
      rw [show (μ - ((-(2 / t) : ℝ) : ℂ)) * (μ - ((0 : ℝ) : ℂ)) -
          ((2 / t : ℝ) : ℂ) * (((-(t / (2 * L)) : ℝ) : ℂ) * lam) =
          μ ^ 2 + ((2 / t : ℝ) : ℂ) * μ + lam / (L : ℂ) by
        push_cast; field_simp [htC, hLC]; ring]
    have hX_spec : ∀ t : ℝ, ∀ z : ℂ,
        z ∈ spectrum ℂ ((sysXJac (a₁ t) (a₂ t) H).map Complex.ofReal) ↔
          ∃ lam ∈ spectrum ℂ (H.map Complex.ofReal),
            z ^ 2 + ((3 / t : ℝ) : ℂ) * z + lam / (L : ℂ) = 0 := fun t z ↦ by
      rw [show sysXJac (a₁ t) (a₂ t) H = Matrix.fromBlocks ((0 : ℝ) • 1) ((1 : ℝ) • 1)
          ((-(a₂ t)) • H) ((-(a₁ t)) • 1) by simp [sysXJac_def], mem_spectrum_fromBlocks_scalar_iff]
      refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
      simp only [a₁, a₂]; push_cast; ring_nf
    let HC := H.map Complex.ofReal
    have hR : ∀ lam ∈ spectrum ℂ HC, ‖lam‖ ≤ ‖HC‖ := fun lam hlam ↦ by
      obtain ⟨u, hu_ne, hu_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hlam
      let uLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 u
      have huLp_pos : 0 < ‖uLp‖ := norm_pos_iff.2 fun h0 ↦ hu_ne (congrArg WithLp.ofLp h0)
      have hmul : ‖lam‖ * ‖uLp‖ ≤ ‖HC‖ * ‖uLp‖ := by
        rw [← norm_smul, show lam • uLp = WithLp.toLp 2 (HC *ᵥ u) by ext i; simp [uLp, hu_eig]]
        exact HC.l2_opNorm_mulVec uLp
      exact le_of_mul_le_mul_right hmul huLp_pos
    let B₂ := max 1 (2 + ‖HC‖ / L); let B₃ := max 1 (3 + ‖HC‖ / L)
    let Bw := Real.sqrt (‖HC‖ / L)
    have hbound : ∀ K : ℝ, 0 ≤ K → ∀ᶠ t in atTop, Real.sqrt (K / t) < ε / 2 := fun K _ ↦ by
      have h0 : Tendsto (fun t : ℝ ↦ K / t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul K
      exact (by simpa using h0.sqrt :
        Tendsto (fun t : ℝ ↦ Real.sqrt (K / t)) atTop (𝓝 0)).eventually (gt_mem_nhds (by linarith))
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).and ((hbound (2 * B₂) (by positivity)).and
      ((hbound (3 * B₃) (by positivity)).and ((hbound (2 * Bw) (by positivity)).and
        (hbound (3 * Bw) (by positivity)))))] with t ⟨ht1, h2t, h3t, h4t, h5t⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hlam_bound : ∀ {lam : ℂ}, lam ∈ spectrum ℂ HC → ‖lam / (L : ℂ)‖ ≤ ‖HC‖ / L :=
      fun hlam ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
        exact div_le_div_of_nonneg_right (hR _ hlam) hL.le
    have hw_bound : ∀ (lam w : ℂ), lam ∈ spectrum ℂ HC → w ^ 2 + lam / (L : ℂ) = 0 →
        ‖w‖ ≤ Bw := fun lam w hlam hw ↦ Real.le_sqrt_of_sq_le (by
      rw [← norm_pow, show w ^ 2 = -(lam / (L : ℂ)) by linear_combination hw, norm_neg]
      exact hlam_bound hlam)
    have hstep1 : ∀ {c B : ℝ}, 0 ≤ c → Real.sqrt (c * B / t) < ε / 2 →
        ∀ {lam z : ℂ}, lam ∈ spectrum ℂ HC → z ^ 2 + ((c / t : ℝ) : ℂ) * z + lam / (L : ℂ) = 0 →
        max 1 (c / t + ‖lam / (L : ℂ)‖) ≤ B →
        ∃ w : ℂ, w ^ 2 + lam / (L : ℂ) = 0 ∧ ‖z - w‖ < ε / 2 :=
      fun hc hlt lam z _ hroot hmax ↦
        let ⟨w, hw, hdist⟩ := dist_quadratic_to_limit_roots hc ht0 hroot
        ⟨w, hw, (hdist.trans (Real.sqrt_le_sqrt (by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmax hc) ht0.le))).trans_lt hlt⟩
    have hstep2 : ∀ {c : ℝ}, 0 ≤ c → Real.sqrt (c * Bw / t) < ε / 2 →
        ∀ {lam w : ℂ}, lam ∈ spectrum ℂ HC → w ^ 2 + lam / (L : ℂ) = 0 →
        ∃ z : ℂ, z ^ 2 + ((c / t : ℝ) : ℂ) * z + lam / (L : ℂ) = 0 ∧ ‖w - z‖ < ε / 2 :=
      fun hc hlt lam w hlam hw ↦
        let ⟨z, hz, hdist⟩ := dist_limit_root_to_quadratic _ hc ht0 hw
        ⟨z, hz, (hdist.trans (Real.sqrt_le_sqrt (by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hw_bound lam w hlam hw) hc) ht0.le))).trans_lt hlt⟩
    refine ⟨fun μ hμ ↦ ?_, fun z hz ↦ ?_, fun μ hμ ↦ ?_⟩
    · obtain ⟨lam, hlam, hroot⟩ := (hV_spec t ht0 μ).1 hμ
      obtain ⟨w, hw, h1⟩ := hstep1 (by norm_num) h2t hlam hroot
        (max_le_max le_rfl (add_le_add (div_le_self (by norm_num) ht1) (hlam_bound hlam)))
      obtain ⟨z, hz, h2⟩ := hstep2 (by norm_num) h5t hlam hw
      refine ⟨z, (hX_spec t z).2 ⟨lam, hlam, hz⟩, ?_⟩
      calc ‖z - μ‖ ≤ ‖z - w‖ + ‖w - μ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε := by rw [norm_sub_rev z w, norm_sub_rev w μ]; linarith
    · obtain ⟨lam, hlam, hroot⟩ := (hX_spec t z).1 hz
      obtain ⟨w, hw, h1⟩ := hstep1 (by norm_num) h3t hlam hroot
        (max_le_max le_rfl (add_le_add (div_le_self (by norm_num) ht1) (hlam_bound hlam)))
      obtain ⟨μ, hμ, h2⟩ := hstep2 (by norm_num) h4t hlam hw
      refine ⟨μ, (hV_spec t ht0 μ).2 ⟨lam, hlam, hμ⟩, ?_⟩
      calc ‖μ - z‖ ≤ ‖μ - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε := by rw [norm_sub_rev μ w, norm_sub_rev w z]; linarith
    · obtain ⟨lam, hlam, hroot⟩ := (hV_spec t ht0 μ).1 hμ
      obtain ⟨w, hw, h1⟩ := hstep1 (by norm_num) h2t hlam hroot
        (max_le_max le_rfl (add_le_add (div_le_self (by norm_num) ht1) (hlam_bound hlam)))
      exact ⟨lam, hlam, w, hw, by rw [norm_sub_rev]; linarith⟩

end NAGVerification

end Papers.arxiv_2512_23317
