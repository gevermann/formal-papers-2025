module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Opper, Sebastian Reich, "Digital
   Twins: McKean--Pontryagin Control for Partially Observed Physical Twins", arXiv:2510.00937
   (v3), https://arxiv.org/abs/2510.00937v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00937.Defs
public import Papers.arxiv_2510_00937.FullyObservedAndEnKF

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Partially Observed Digital Twin McKean--Pontryagin Equations

Formalization of Section 3 of Opper and Reich, *Digital Twins:
McKean--Pontryagin Control for Partially Observed Physical Twins* (`arXiv:2510.00937`):

* **Continuous-time partially observed McKean--Pontryagin equations**: data-assimilation drift
  `dtDataAssimilationDrift` ($\beta_t^{\mathrm{DT}}$), continuous-time state and co-state evolution
  fields `dtContinuousStateVel` and `dtContinuousCostateVel` derived directly from gradients of
  `dtHamiltonianDensity` via the third-order Schwarz identity, and the exact $\epsilon \to 0$
  cancellation to the stationary co-state PDE `stationaryCostateResidual` and stationary HJB
  equation `stationaryHJBRHS`.
* **Remark 3.1 future-observation modification and discrete-time extension**: innovation-only drift
  `dtInnovationOnlyDrift` ($\tilde{\beta}_t^{\mathrm{DT}}$), modified Hamiltonian
  `dtModifiedHamiltonianDensity` with second-order term
  $\frac{1}{2}(C^{xh} R^{-1} C^{hx}) : D_x \psi(x)$, control and co-state gradient identities
  (`gradient_dtModifiedHamiltonianDensity_control`,
  `gradient_dtModifiedHamiltonianDensity_costate`), symmetric-matrix divergence identity
  `frobeniusInner_Cxh_Rinv_CxhT_eq_euclideanDiv`, modified stationary HJB right-hand side
  `modifiedStationaryHJBRHS` with modified diffusion $\Sigma + C_t^{xh} R^{-1} C_t^{hx}$, and
  discrete-time co-state dynamics `dtDiscreteDataAssimilationDrift` and `dtDiscreteCostateVel`.

## Main declarations

* `dtDataAssimilationDrift`, `dtContinuousStateVel`, `dtContinuousCostateVel`,
  `dtContinuousStateVel_eq_gradient_costate`, `dtContinuousCostateVel_eq_gradient_state`,
  `stationaryCostateResidual`, `stationary_limit_cancellation`, `stationaryHJBRHS`,
  `gradient_stationaryHJBRHS_eq`, `dtInnovationOnlyDrift`, `dtModifiedHamiltonianDensity`,
  `dtModifiedHamiltonianDensity_eq_shifted_dtHamiltonianDensity`,
  `gradient_dtModifiedHamiltonianDensity_control`,
  `gradient_dtModifiedHamiltonianDensity_costate`,
  `frobeniusInner_Cxh_Rinv_CxhT_eq_euclideanDiv`, `modifiedStationaryHJBRHS`,
  `gradient_modifiedStationaryHJBRHS_eq`, `dtDiscreteDataAssimilationDrift`,
  `dtDiscreteCostateVel`, `dtDiscreteCostateVel_eq_gradient_state`.

## Source correspondence

From `main_JCP_DT.tex` (`arXiv:2510.00937`):
* Section `\label{sec:McKean--Pontryagin}`:
  `dtDataAssimilationDrift`, `dtContinuousStateVel`, `dtContinuousCostateVel`,
  `dtContinuousStateVel_eq_gradient_costate`, `dtContinuousCostateVel_eq_gradient_state`,
  `stationaryCostateResidual`, `stationary_limit_cancellation`, `stationaryHJBRHS`,
  `gradient_stationaryHJBRHS_eq`, `dtInnovationOnlyDrift`, `dtModifiedHamiltonianDensity`,
  `dtModifiedHamiltonianDensity_eq_shifted_dtHamiltonianDensity`,
  `gradient_dtModifiedHamiltonianDensity_control`,
  `gradient_dtModifiedHamiltonianDensity_costate`,
  `frobeniusInner_Cxh_Rinv_CxhT_eq_euclideanDiv`, `modifiedStationaryHJBRHS`,
  `gradient_modifiedStationaryHJBRHS_eq`, `dtDiscreteDataAssimilationDrift`,
  `dtDiscreteCostateVel`, `dtDiscreteCostateVel_eq_gradient_state`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00937

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

private lemma toEuclideanLin_apply_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A v) i = ∑ j : Fin n, A i j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪p, Matrix.toEuclideanLin A u⟫_ℝ = ⟪Matrix.toEuclideanLin Aᵀ p, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 3. Partially Observed Digital Twin McKean--Pontryagin Equations -/

section PartiallyObservedDigitalTwin

variable {dx du dy : ℕ}

/-- Data-assimilation drift
`β_t^{DT}(x) = β_t^{SOC}(x) - C_t^{xh} R⁻¹ (ẏ_t† - (1 / 2) (h(x) + m_t^h))`
from `\label{eq:beta_DT}`. -/
def dtDataAssimilationDrift (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dx) :=
  βSOC x - Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h x + mh))

/-- Definitional unfolding of `dtDataAssimilationDrift`. -/
theorem dtDataAssimilationDrift_def
    (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) :
    dtDataAssimilationDrift βSOC Cxh R h mh yDot = fun x ↦
      βSOC x - Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h x + mh)) := by
  ext x; rw [dtDataAssimilationDrift]

@[simp, grind =]
theorem dtDataAssimilationDrift_apply
    (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (x : EuclideanSpace ℝ (Fin dx)) :
    dtDataAssimilationDrift βSOC Cxh R h mh yDot x =
      βSOC x - Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h x + mh)) := by
  rw [dtDataAssimilationDrift]

/-- Continuous-time digital twin state velocity `\label{eq:Hamiltonian ODE continuous}`a:
`Ẋ = b(X) + G(X) U^* - (1 / 2) S ∇_x log π(X) + C^{xh} R⁻¹ (ẏ† - (1 / 2) (h(X) + m^h))`. -/
def dtContinuousStateVel (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (S : Matrix (Fin dx) (Fin dx) ℝ) (π : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  twinControlledDrift b G uStar x - scoreDrift S π x +
    Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h x + mh))

/-- Definitional unfolding of `dtContinuousStateVel`. -/
theorem dtContinuousStateVel_def (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (S : Matrix (Fin dx) (Fin dx) ℝ) (π : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du)) :
    dtContinuousStateVel b G S π Cxh R h mh yDot uStar = fun x ↦
      twinControlledDrift b G uStar x - scoreDrift S π x +
        Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h x + mh)) := by
  ext x; rw [dtContinuousStateVel]

@[simp, grind =]
theorem dtContinuousStateVel_apply (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (S : Matrix (Fin dx) (Fin dx) ℝ) (π : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (x : EuclideanSpace ℝ (Fin dx)) :
    dtContinuousStateVel b G S π Cxh R h mh yDot uStar x =
      twinControlledDrift b G uStar x - scoreDrift S π x +
        Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h x + mh)) := by
  rw [dtContinuousStateVel]

/-- **Exact derivation of `\label{eq:Hamiltonian ODE continuous}`a from `\label{eq:PMPopen}`a**:
evaluating `∇_p H(x, p, U^*; β^{DT}(x))` with `β^{DT}` from `\label{eq:beta_DT}` yields
`dtContinuousStateVel`. -/
theorem dtContinuousStateVel_eq_gradient_costate
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (π : EuclideanSpace ℝ (Fin dx) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (x p : EuclideanSpace ℝ (Fin dx)) :
    gradient (fun q ↦ dtHamiltonianDensity b G c S ψ
        (dtDataAssimilationDrift (scoreDrift S π) Cxh R h mh yDot x) x q uStar) p =
      dtContinuousStateVel b G S π Cxh R h mh yDot uStar x := by
  rw [gradient_dtHamiltonianDensity_costate, dtDataAssimilationDrift_apply,
    dtContinuousStateVel_apply, twinControlledDrift_apply]
  abel

/-- Continuous-time digital twin co-state velocity `\label{eq:Hamiltonian ODE continuous}`b:
`ε⁻¹ (-γ P + (D_x(b + G U^*))ᵀ P + ∇_x c + ℒ_{β^{SOC}} ψ(X) +
  D_x ψ(X) ((1 + ε) Ẋ + β^{DT}(X) - β^{SOC}(X)))`. -/
def dtContinuousCostateVel (γ ε : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ βSOC βDT : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (uStar : EuclideanSpace ℝ (Fin du))
    (x p xDot : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  ε⁻¹ • (-γ • p +
    Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ p +
    gradient c x +
    diffusionGenVec S βSOC ψ x +
    Matrix.toEuclideanLin (euclideanJacobianMat ψ x)
      ((1 + ε) • xDot + βDT x - βSOC x))

/-- Definitional unfolding of `dtContinuousCostateVel`. -/
theorem dtContinuousCostateVel_def (γ ε : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ βSOC βDT : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (uStar : EuclideanSpace ℝ (Fin du))
    (x p : EuclideanSpace ℝ (Fin dx)) :
    dtContinuousCostateVel γ ε b G c S ψ βSOC βDT uStar x p = fun xDot ↦
      ε⁻¹ • (-γ • p +
        Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ p +
        gradient c x +
        diffusionGenVec S βSOC ψ x +
        Matrix.toEuclideanLin (euclideanJacobianMat ψ x)
          ((1 + ε) • xDot + βDT x - βSOC x)) := by
  ext xDot; rw [dtContinuousCostateVel]

@[simp, grind =]
theorem dtContinuousCostateVel_apply (γ ε : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ βSOC βDT : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (uStar : EuclideanSpace ℝ (Fin du))
    (x p xDot : EuclideanSpace ℝ (Fin dx)) :
    dtContinuousCostateVel γ ε b G c S ψ βSOC βDT uStar x p xDot =
      ε⁻¹ • (-γ • p +
        Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ p +
        gradient c x +
        diffusionGenVec S βSOC ψ x +
        Matrix.toEuclideanLin (euclideanJacobianMat ψ x)
          ((1 + ε) • xDot + βDT x - βSOC x)) := by
  rw [dtContinuousCostateVel]

/-- Differentiability of `z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z` when
`v ∈ C³` and `ψ = gradient v`. -/
private lemma differentiableAt_euclideanDiv_gradient {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 3 v)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ_eq : ψ = gradient v)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z) x := by
  have hdiv_eq : (fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z) =
      fun z ↦ ∑ j : Fin d, ∑ k : Fin d, S j k *
        ⟪TauCeti.hessianOperator v z (EuclideanSpace.single j 1),
          EuclideanSpace.single k 1⟫_ℝ := by
    ext z
    have hcont2 : ContDiffAt ℝ 2 v z := (hv.contDiffAt (x := z)).of_le (by norm_num)
    rw [hψ_eq, euclideanDiv_toEuclideanLin_gradient S hcont2, frobeniusInner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hessianMatrix_eq_inner_hessianOperator]
  rw [hdiv_eq]
  have hH_diff : DifferentiableAt ℝ (TauCeti.hessianOperator v) x :=
    ((hv.contDiffAt (x := x)).contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  refine DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦ ?_
  have h1 : DifferentiableAt ℝ
      (fun z ↦ (TauCeti.hessianOperator v z) (EuclideanSpace.single j 1)) x :=
    hH_diff.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ
      (fun z ↦ ⟪(TauCeti.hessianOperator v z) (EuclideanSpace.single j 1),
        EuclideanSpace.single k 1⟫_ℝ) x := by
    have hcoord : (fun z ↦ ⟪(TauCeti.hessianOperator v z) (EuclideanSpace.single j 1),
        EuclideanSpace.single k 1⟫_ℝ) =
        fun z ↦ ((TauCeti.hessianOperator v z) (EuclideanSpace.single j 1)) k := by
      ext z; simp [EuclideanSpace.inner_single_right]
    rw [hcoord]
    exact (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) k).differentiableAt.comp x h1
  exact h2.const_mul (S j k)

/-- Differentiability of `z ↦ ⟪F z, G z⟫_ℝ` at `x`. -/
private lemma differentiableAt_inner_pair {d m : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    DifferentiableAt ℝ (fun z ↦ ⟪F z, G z⟫_ℝ) x := by
  have heq : (fun z ↦ ⟪F z, G z⟫_ℝ) = fun z ↦ ∑ i : Fin m, F z i * G z i := by
    ext z; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hFi : DifferentiableAt ℝ (fun z ↦ F z i) x :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin m ↦ ℝ) i).differentiableAt.comp x hF
  have hGi : DifferentiableAt ℝ (fun z ↦ G z i) x :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin m ↦ ℝ) i).differentiableAt.comp x hG
  exact hFi.mul hGi

/-- Gradient of `z ↦ ⟪F z, G z⟫_ℝ` at `x`: equals
`(D_x F(x))ᵀ G(x) + (D_x G(x))ᵀ F(x)`. -/
private lemma gradient_inner_pair {d m : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    gradient (fun z ↦ ⟪F z, G z⟫_ℝ) x =
      Matrix.toEuclideanLin (euclideanJacobianMat F x)ᵀ (G x) +
        Matrix.toEuclideanLin (euclideanJacobianMat G x)ᵀ (F x) := by
  let proj : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin m ↦ ℝ) i
  have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin m, F z i * G z i)
      (∑ i : Fin m, (F x i • (proj i).comp (fderiv ℝ G x) +
        G x i • (proj i).comp (fderiv ℝ F x))) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((proj i).hasFDerivAt.comp x hF.hasFDerivAt).mul ((proj i).hasFDerivAt.comp x hG.hasFDerivAt)
  have heq : (fun z ↦ ⟪F z, G z⟫_ℝ) = fun z ↦ ∑ i : Fin m, F z i * G z i := by
    ext z; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  refine hsum.congr_fderiv ?_
  ext w
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    toDual_apply_apply, smul_eq_mul, proj, PiLp.proj_apply]
  rw [← toEuclideanLin_euclideanJacobianMat G x w, ← toEuclideanLin_euclideanJacobianMat F x w,
    inner_add_left, ← inner_toEuclideanLin_eq_transpose, ← inner_toEuclideanLin_eq_transpose]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_add_distrib]
  rw [add_comm (∑ i : Fin m, _)]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact derivation of `\label{eq:Hamiltonian ODE continuous}`b from `\label{eq:PMPopen}`b**:
along the co-state closure `p = ψ(x)` with conservative co-state field
`ψ = ∇v` (`ContDiff ℝ 3 v`), differentiating the Hamiltonian density
`\label{eq:Hamiltonian density}` with respect to `x` yields `dtContinuousCostateVel`. -/
theorem dtContinuousCostateVel_eq_gradient_state (γ ε : ℝ)
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (S : Matrix (Fin dx) (Fin dx) ℝ)
    {v : EuclideanSpace ℝ (Fin dx) → ℝ} (hv : ContDiff ℝ 3 v)
    {ψ βSOC βDT : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    (hψ_eq : ψ = gradient v) (uStar : EuclideanSpace ℝ (Fin du))
    {x : EuclideanSpace ℝ (Fin dx)}
    (hdrift : DifferentiableAt ℝ (twinControlledDrift b G uStar) x)
    (hc : DifferentiableAt ℝ c x) (hβDT : DifferentiableAt ℝ βDT x)
    (xDot : EuclideanSpace ℝ (Fin dx)) :
    ε⁻¹ • (-γ • ψ x +
      gradient (fun z ↦ dtHamiltonianDensity b G c S ψ (βDT z) z (ψ x) uStar) x +
      (1 + ε) • Matrix.toEuclideanLin (euclideanJacobianMat ψ x) xDot) =
    dtContinuousCostateVel γ ε b G c S ψ βSOC βDT uStar x (ψ x) xDot := by
  have hvx2 : ContDiffAt ℝ 2 v x := (hv.contDiffAt (x := x)).of_le (by norm_num)
  have hψ_diff : DifferentiableAt ℝ ψ x := by
    rw [hψ_eq]; exact hvx2.hasFDerivAt_gradient.differentiableAt
  have hsymm : (euclideanJacobianMat ψ x)ᵀ = euclideanJacobianMat ψ x := by
    rw [hψ_eq]; exact isSymm_euclideanJacobianMat_gradient hvx2
  have hdiv_base := differentiableAt_euclideanDiv_gradient S hv hψ_eq x
  have hdiv_diff : DifferentiableAt ℝ
      (fun z ↦ (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z) x :=
    hdiv_base.const_mul (1 / 2 : ℝ)
  let f₁ : EuclideanSpace ℝ (Fin dx) → ℝ := fun z ↦ ⟪ψ x, twinControlledDrift b G uStar z⟫_ℝ
  let f₂ : EuclideanSpace ℝ (Fin dx) → ℝ := fun z ↦ c z + (1 / 2 : ℝ) * ‖uStar‖ ^ 2
  let f₃ : EuclideanSpace ℝ (Fin dx) → ℝ := fun z ↦ ⟪βDT z, ψ z - ψ x⟫_ℝ
  let f₄ : EuclideanSpace ℝ (Fin dx) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z
  have hf₁ : DifferentiableAt ℝ f₁ x :=
    differentiableAt_inner_pair (differentiableAt_const (ψ x)) hdrift
  have hf₂ : DifferentiableAt ℝ f₂ x := hc.add (differentiableAt_const _)
  have hf₃ : DifferentiableAt ℝ f₃ x :=
    differentiableAt_inner_pair hβDT (hψ_diff.sub (differentiableAt_const _))
  have hH_eq : (fun z ↦ dtHamiltonianDensity b G c S ψ (βDT z) z (ψ x) uStar) =
      (f₁ + f₂) + (f₃ + f₄) := by
    ext z; dsimp [f₁, f₂, f₃, f₄]; rw [dtHamiltonianDensity_apply, twinControlledDrift_apply]; ring
  have hg₁ : gradient f₁ x =
      Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ (ψ x) :=
    gradient_inner_const_left (ψ x) hdrift
  have hg₂ : gradient f₂ x = gradient c x := by
    have hadd : f₂ = c + fun _ ↦ (1 / 2 : ℝ) * ‖uStar‖ ^ 2 := rfl
    rw [hadd, TauCeti.gradient_add hc (differentiableAt_const _)]; simp [gradient]
  have hg₃ : gradient f₃ x = Matrix.toEuclideanLin (euclideanJacobianMat ψ x)ᵀ (βDT x) := by
    have hfderiv_sub : fderiv ℝ (fun z ↦ ψ z - ψ x) x = fderiv ℝ ψ x := by
      ext w; simp [fderiv_sub_const]
    have hjac_sub : euclideanJacobianMat (fun z ↦ ψ z - ψ x) x = euclideanJacobianMat ψ x := by
      ext i j; simp [euclideanJacobianMat_apply, hfderiv_sub]
    have hpair : gradient (fun z ↦ ⟪βDT z, ψ z - ψ x⟫_ℝ) x =
        Matrix.toEuclideanLin (euclideanJacobianMat βDT x)ᵀ (ψ x - ψ x) +
          Matrix.toEuclideanLin (euclideanJacobianMat (fun z ↦ ψ z - ψ x) x)ᵀ (βDT x) :=
      gradient_inner_pair hβDT (hψ_diff.sub (differentiableAt_const _))
    change gradient (fun z ↦ ⟪βDT z, ψ z - ψ x⟫_ℝ) x = _
    rw [hpair, hjac_sub, sub_self, map_zero, zero_add]
  have hg₄ : gradient f₄ x =
      (1 / 2 : ℝ) •
        gradient (fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z) x := by
    have hf₄_smul : f₄ =
        (1 / 2 : ℝ) • fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z := by
      ext z; simp [f₄, smul_eq_mul]
    rw [hf₄_smul, TauCeti.gradient_const_smul (1 / 2 : ℝ), conj_trivial]
  rw [hH_eq, TauCeti.gradient_add (hf₁.add hf₂) (hf₃.add hdiv_diff),
    TauCeti.gradient_add hf₁ hf₂, TauCeti.gradient_add hf₃ hdiv_diff, hg₁, hg₂, hg₃, hg₄,
    dtContinuousCostateVel_apply]
  have hgen := smul_gradient_euclideanDiv_add_jacobian_eq_diffusionGenVec S βSOC hv hψ_eq x
  have hsplit : Matrix.toEuclideanLin (euclideanJacobianMat ψ x)ᵀ (βDT x) +
      (1 / 2 : ℝ) • gradient (fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z) x =
      diffusionGenVec S βSOC ψ x +
        Matrix.toEuclideanLin (euclideanJacobianMat ψ x) (βDT x - βSOC x) := by
    have hβ_decomp : βDT x = βSOC x + (βDT x - βSOC x) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hβ_decomp, map_add]
    rw [hsymm] at hgen ⊢
    rw [← hgen]; abel
  congr 1
  rw [hsplit]
  simp only [map_sub, map_add, map_smul]
  module

/-- Residual of the stationary co-state PDE `\label{eq:stationary}` obtained in the formal
`ε → 0` limit (with the factor `1 / 2` before `∇_x · (S ψ̂)` matching `\label{eq:HJBs}`):
`γ ψ̂ - ((D_x(b + G U^*))ᵀ ψ̂ + D_x ψ̂ (b + G U^*) + ∇_x(c + (1 / 2) ∇_x · (S ψ̂)))`. -/
def stationaryCostateResidual (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψHat : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (uStar : EuclideanSpace ℝ (Fin du)) (x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dx) :=
  γ • ψHat x -
    (Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ (ψHat x) +
      Matrix.toEuclideanLin (euclideanJacobianMat ψHat x) (twinControlledDrift b G uStar x) +
      gradient (fun z ↦
        c z + (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψHat w)) z) x)

/-- Definitional unfolding of `stationaryCostateResidual`. -/
theorem stationaryCostateResidual_def (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψHat : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (uStar : EuclideanSpace ℝ (Fin du)) :
    stationaryCostateResidual γ b G c S ψHat uStar = fun x ↦
      γ • ψHat x -
        (Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ (ψHat x) +
          Matrix.toEuclideanLin (euclideanJacobianMat ψHat x) (twinControlledDrift b G uStar x) +
          gradient (fun z ↦
            c z + (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψHat w)) z) x) := by
  ext x; rw [stationaryCostateResidual]

@[simp, grind =]
theorem stationaryCostateResidual_apply (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψHat : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (uStar : EuclideanSpace ℝ (Fin du)) (x : EuclideanSpace ℝ (Fin dx)) :
    stationaryCostateResidual γ b G c S ψHat uStar x =
      γ • ψHat x -
        (Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ (ψHat x) +
          Matrix.toEuclideanLin (euclideanJacobianMat ψHat x) (twinControlledDrift b G uStar x) +
          gradient (fun z ↦
            c z + (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψHat w)) z) x) := by
  rw [stationaryCostateResidual]

/-- **Exact `ε → 0` quasi-stationary cancellation**: setting `ε = 0`,
`p = ψ̂(x)` (`ψ̂ = ∇v̂` with `v̂ ∈ C³`), and `ẋ = b(x) + G(x) U^* - β^{DT}(x)` in the cleared
co-state right-hand side of `\label{eq:Hamiltonian ODE continuous}`b cancels `β^{DT}` and
`β^{SOC}` identically, leaving `-stationaryCostateResidual γ b G c S ψHat uStar x`. -/
theorem stationary_limit_cancellation (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (S : Matrix (Fin dx) (Fin dx) ℝ)
    {vHat : EuclideanSpace ℝ (Fin dx) → ℝ} (hvHat : ContDiff ℝ 3 vHat)
    {ψHat : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    (hψHat : ψHat = gradient vHat)
    (βSOC βDT : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (uStar : EuclideanSpace ℝ (Fin du)) (x : EuclideanSpace ℝ (Fin dx))
    (hc : DifferentiableAt ℝ c x) :
    -γ • ψHat x +
      Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ (ψHat x) +
      gradient c x + diffusionGenVec S βSOC ψHat x +
      Matrix.toEuclideanLin (euclideanJacobianMat ψHat x)
        ((1 + (0 : ℝ)) • (twinControlledDrift b G uStar x - βDT x) + βDT x - βSOC x) =
    -stationaryCostateResidual γ b G c S ψHat uStar x := by
  have hvx2 : ContDiffAt ℝ 2 vHat x := (hvHat.contDiffAt (x := x)).of_le (by norm_num)
  have hsymm : (euclideanJacobianMat ψHat x)ᵀ = euclideanJacobianMat ψHat x := by
    rw [hψHat]; exact isSymm_euclideanJacobianMat_gradient hvx2
  have hgen := smul_gradient_euclideanDiv_add_jacobian_eq_diffusionGenVec S βSOC hvHat hψHat x
  rw [hsymm] at hgen
  have hdiv_diff := differentiableAt_euclideanDiv_gradient S hvHat hψHat x
  have hvel : (1 + (0 : ℝ)) • (twinControlledDrift b G uStar x - βDT x) + βDT x - βSOC x =
      twinControlledDrift b G uStar x - βSOC x := by module
  have hhalf_grad : gradient
      (fun z ↦ (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψHat w)) z) x =
      (1 / 2 : ℝ) •
        gradient (fun w ↦ euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψHat z)) w) x := by
    have hsmul : (fun z ↦ (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψHat w)) z) =
        (1 / 2 : ℝ) • fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψHat w)) z := by
      ext z; simp [smul_eq_mul]
    rw [hsmul, TauCeti.gradient_const_smul (1 / 2 : ℝ), conj_trivial]
  have hsum_c : (fun z ↦
      c z + (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψHat w)) z) =
      c + fun z ↦ (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψHat w)) z := rfl
  rw [hvel, map_sub, ← hgen, stationaryCostateResidual_apply, hsum_c,
    TauCeti.gradient_add hc (hdiv_diff.const_mul (1 / 2 : ℝ)), hhalf_grad]
  module

/-- Right-hand side of the stationary HJB equation `\label{eq:HJBs}` for open-loop control `U^*`:
`(b + G U^*)ᵀ ∇v̂ + (1 / 2) (S : D² v̂) + (1 / 2) ‖U^*‖² + c`. -/
def stationaryHJBRHS (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (uStar : EuclideanSpace ℝ (Fin du)) (vHat : EuclideanSpace ℝ (Fin dx) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  ⟪twinControlledDrift b G uStar x, gradient vHat x⟫_ℝ +
    (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix vHat x) +
    (1 / 2 : ℝ) * ‖uStar‖ ^ 2 + c x

/-- Definitional unfolding of `stationaryHJBRHS`. -/
theorem stationaryHJBRHS_def (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (uStar : EuclideanSpace ℝ (Fin du)) (vHat : EuclideanSpace ℝ (Fin dx) → ℝ) :
    stationaryHJBRHS b G c S uStar vHat = fun x ↦
      ⟪twinControlledDrift b G uStar x, gradient vHat x⟫_ℝ +
        (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix vHat x) +
        (1 / 2 : ℝ) * ‖uStar‖ ^ 2 + c x := by
  ext x; rw [stationaryHJBRHS]

@[simp, grind =]
theorem stationaryHJBRHS_apply (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (uStar : EuclideanSpace ℝ (Fin du)) (vHat : EuclideanSpace ℝ (Fin dx) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    stationaryHJBRHS b G c S uStar vHat x =
      ⟪twinControlledDrift b G uStar x, gradient vHat x⟫_ℝ +
        (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix vHat x) +
        (1 / 2 : ℝ) * ‖uStar‖ ^ 2 + c x := by
  rw [stationaryHJBRHS]

/-- **Gradient correspondence between `\label{eq:HJBs}` and `\label{eq:stationary}`**: for
`v̂ ∈ C³`, taking `∇_x` of `stationaryHJBRHS` yields the exact spatial differential operator in
`stationaryCostateResidual`. -/
theorem gradient_stationaryHJBRHS_eq
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (S : Matrix (Fin dx) (Fin dx) ℝ)
    (uStar : EuclideanSpace ℝ (Fin du))
    {vHat : EuclideanSpace ℝ (Fin dx) → ℝ} (hvHat : ContDiff ℝ 3 vHat)
    {x : EuclideanSpace ℝ (Fin dx)}
    (hdrift : DifferentiableAt ℝ (twinControlledDrift b G uStar) x)
    (hc : DifferentiableAt ℝ c x) :
    gradient (stationaryHJBRHS b G c S uStar vHat) x =
      Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) x)ᵀ
        (gradient vHat x) +
      Matrix.toEuclideanLin (euclideanJacobianMat (gradient vHat) x)
        (twinControlledDrift b G uStar x) +
      gradient (fun z ↦
        c z + (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (gradient vHat w)) z)
        x := by
  have hvx2 : ContDiffAt ℝ 2 vHat x := (hvHat.contDiffAt (x := x)).of_le (by norm_num)
  have hψ_diff : DifferentiableAt ℝ (gradient vHat) x := hvx2.hasFDerivAt_gradient.differentiableAt
  have hsymm : (euclideanJacobianMat (gradient vHat) x)ᵀ =
      euclideanJacobianMat (gradient vHat) x := isSymm_euclideanJacobianMat_gradient hvx2
  have hdiv_eq : (fun z ↦ (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix vHat z)) =
      fun z ↦ (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (gradient vHat w)) z := by
    ext z
    rw [euclideanDiv_toEuclideanLin_gradient S ((hvHat.contDiffAt (x := z)).of_le (by norm_num))]
  have hdiv_diff := differentiableAt_euclideanDiv_gradient S hvHat rfl x
  let F : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) := twinControlledDrift b G uStar
  let g₁ : EuclideanSpace ℝ (Fin dx) → ℝ := fun z ↦ ⟪F z, gradient vHat z⟫_ℝ
  let g₂ : EuclideanSpace ℝ (Fin dx) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (gradient vHat w)) z
  let g₃ : EuclideanSpace ℝ (Fin dx) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖uStar‖ ^ 2 + c z
  have hg₁_diff : DifferentiableAt ℝ g₁ x := differentiableAt_inner_pair hdrift hψ_diff
  have hg₂_diff : DifferentiableAt ℝ g₂ x := hdiv_diff.const_mul (1 / 2 : ℝ)
  have hg₃_diff : DifferentiableAt ℝ g₃ x := (differentiableAt_const _).add hc
  have hRHS : stationaryHJBRHS b G c S uStar vHat = g₁ + (g₂ + g₃) := by
    ext z; dsimp [g₁, g₂, g₃, F]; rw [stationaryHJBRHS_apply, congrFun hdiv_eq z]; ring
  have hg₁ : gradient g₁ x =
      Matrix.toEuclideanLin (euclideanJacobianMat F x)ᵀ (gradient vHat x) +
        Matrix.toEuclideanLin (euclideanJacobianMat (gradient vHat) x) (F x) := by
    rw [gradient_inner_pair hdrift hψ_diff, hsymm]
  have hg₃ : gradient g₃ x = gradient c x := by
    have hcomm : g₃ = (fun _ ↦ (1 / 2 : ℝ) * ‖uStar‖ ^ 2) + c := rfl
    rw [hcomm, TauCeti.gradient_add (differentiableAt_const _) hc]
    simp [gradient]
  have hsum_c : (fun z ↦
      c z + (1 / 2 : ℝ) * euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (gradient vHat w)) z) =
      c + g₂ := rfl
  rw [hRHS, TauCeti.gradient_add hg₁_diff (hg₂_diff.add hg₃_diff),
    TauCeti.gradient_add hg₂_diff hg₃_diff, hg₁, hg₃, hsum_c, TauCeti.gradient_add hc hg₂_diff]
  module

/-- Remark 3.1: alternative innovation-only drift
`β̃_t^{DT}(x) = β_t^{SOC}(x) - C_t^{xh} R⁻¹ (ẏ_t† - m_t^h)`. -/
def dtInnovationOnlyDrift (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dx) :=
  βSOC x - Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - mh)

/-- Definitional unfolding of `dtInnovationOnlyDrift`. -/
theorem dtInnovationOnlyDrift_def
    (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (mh yDot : EuclideanSpace ℝ (Fin dy)) :
    dtInnovationOnlyDrift βSOC Cxh R mh yDot = fun x ↦
      βSOC x - Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - mh) := by
  ext x; rw [dtInnovationOnlyDrift]

@[simp, grind =]
theorem dtInnovationOnlyDrift_apply
    (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (x : EuclideanSpace ℝ (Fin dx)) :
    dtInnovationOnlyDrift βSOC Cxh R mh yDot x =
      βSOC x - Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - mh) := by
  rw [dtInnovationOnlyDrift]

/-- Remark 3.1: modified Hamiltonian density
`H̃(x, p, u; β)(a) = H(x, p, u; β)(a) - (1 / 2) ⟪p(a), C^{xh} R⁻¹ (h(x(a)) - m^h)⟫ +
  (1 / 2) (C^{xh} R⁻¹ C^{hx}) : D_x ψ(x(a))`. -/
def dtModifiedHamiltonianDensity (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy))
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  dtHamiltonianDensity b G c S ψ βa xa pa u -
    (1 / 2 : ℝ) * ⟪pa, Matrix.toEuclideanLin (Cxh * R⁻¹) (h xa - mh)⟫_ℝ +
    (1 / 2 : ℝ) * frobeniusInner (Cxh * R⁻¹ * Cxhᵀ) (euclideanJacobianMat ψ xa)

/-- Definitional unfolding of `dtModifiedHamiltonianDensity`. -/
theorem dtModifiedHamiltonianDensity_def
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (βa xa pa : EuclideanSpace ℝ (Fin dx)) :
    dtModifiedHamiltonianDensity (du := du) b G c S ψ Cxh R h mh βa xa pa = fun u ↦
      dtHamiltonianDensity b G c S ψ βa xa pa u -
        (1 / 2 : ℝ) * ⟪pa, Matrix.toEuclideanLin (Cxh * R⁻¹) (h xa - mh)⟫_ℝ +
        (1 / 2 : ℝ) * frobeniusInner (Cxh * R⁻¹ * Cxhᵀ) (euclideanJacobianMat ψ xa) := by
  ext u; rw [dtModifiedHamiltonianDensity]

@[simp, grind =]
theorem dtModifiedHamiltonianDensity_apply
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy))
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    dtModifiedHamiltonianDensity b G c S ψ Cxh R h mh βa xa pa u =
      dtHamiltonianDensity b G c S ψ βa xa pa u -
        (1 / 2 : ℝ) * ⟪pa, Matrix.toEuclideanLin (Cxh * R⁻¹) (h xa - mh)⟫_ℝ +
        (1 / 2 : ℝ) * frobeniusInner (Cxh * R⁻¹ * Cxhᵀ) (euclideanJacobianMat ψ xa) := by
  rw [dtModifiedHamiltonianDensity]

/-- **Remark 3.1 Hamiltonian-shift identity**: evaluating `dtModifiedHamiltonianDensity` at the
innovation-only drift `β̃_t^{DT}` differs from `dtHamiltonianDensity` at `β_t^{DT}` solely by the
`p`- and `u`-independent term
`-(1 / 2) ⟪C^{xh} R⁻¹ (h(x) - m^h), ψ(x)⟫ + (1 / 2) (C^{xh} R⁻¹ C^{hx}) : D_x ψ(x)`, preserving
both `∂_u H̃` and `∇_p H̃`. -/
theorem dtModifiedHamiltonianDensity_eq_shifted_dtHamiltonianDensity
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy))
    (xa pa : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    dtModifiedHamiltonianDensity b G c S ψ Cxh R h mh
        (dtInnovationOnlyDrift βSOC Cxh R mh yDot xa) xa pa u =
      dtHamiltonianDensity b G c S ψ (dtDataAssimilationDrift βSOC Cxh R h mh yDot xa) xa pa u -
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin (Cxh * R⁻¹) (h xa - mh), ψ xa⟫_ℝ +
        (1 / 2 : ℝ) * frobeniusInner (Cxh * R⁻¹ * Cxhᵀ) (euclideanJacobianMat ψ xa) := by
  let L := Matrix.toEuclideanLin (Cxh * R⁻¹)
  have hβ : dtDataAssimilationDrift βSOC Cxh R h mh yDot xa =
      dtInnovationOnlyDrift βSOC Cxh R mh yDot xa + (1 / 2 : ℝ) • L (h xa - mh) := by
    rw [dtDataAssimilationDrift_apply, dtInnovationOnlyDrift_apply]
    have hdiff : yDot - (1 / 2 : ℝ) • (h xa + mh) = (yDot - mh) - (1 / 2 : ℝ) • (h xa - mh) := by
      module
    rw [hdiff, map_sub, map_smul]
    change βSOC xa - (L (yDot - mh) - (1 / 2 : ℝ) • L (h xa - mh)) = _
    module
  have hcomm : ⟪pa, Matrix.toEuclideanLin (Cxh * R⁻¹) (h xa - mh)⟫_ℝ = ⟪L (h xa - mh), pa⟫_ℝ :=
    real_inner_comm (L (h xa - mh)) pa
  rw [dtModifiedHamiltonianDensity_apply, dtHamiltonianDensity_apply, dtHamiltonianDensity_apply,
    hβ, hcomm]
  simp only [inner_sub_right, inner_add_left, inner_smul_left, conj_trivial, L]
  ring

/-- **Remark 3.1 co-state gradient identity**: differentiating `dtModifiedHamiltonianDensity`
evaluated at `β̃^{DT}` with respect to `p` recovers `dtContinuousStateVel`, since
`(1 / 2) (C^{xh} R⁻¹ C^{hx}) : D_x ψ(xa)` is independent of `p` and
`-(1 / 2) ⟪p, C^{xh} R⁻¹ (h(xa) - m^h)⟫` shifts `β̃^{DT}` to `β^{DT}`. -/
theorem gradient_dtModifiedHamiltonianDensity_costate
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (π : EuclideanSpace ℝ (Fin dx) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (xa p : EuclideanSpace ℝ (Fin dx)) :
    gradient (fun q ↦ dtModifiedHamiltonianDensity b G c S ψ Cxh R h mh
        (dtInnovationOnlyDrift (scoreDrift S π) Cxh R mh yDot xa) xa q uStar) p =
      dtContinuousStateVel b G S π Cxh R h mh yDot uStar xa := by
  let β := dtDataAssimilationDrift (scoreDrift S π) Cxh R h mh yDot xa
  have hdiff : DifferentiableAt ℝ (fun q ↦ dtHamiltonianDensity b G c S ψ β xa q uStar) p := by
    have hlin : (fun q ↦ dtHamiltonianDensity b G c S ψ β xa q uStar) =
        fun q ↦ ⟪b xa + Matrix.toEuclideanLin (G xa) uStar - β, q⟫_ℝ +
          (c xa + (1 / 2 : ℝ) * ‖uStar‖ ^ 2 + ⟪β, ψ xa⟫_ℝ +
            (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa) := by
      ext q
      rw [dtHamiltonianDensity_apply, inner_sub_left, inner_sub_right,
        real_inner_comm q (b xa + Matrix.toEuclideanLin (G xa) uStar)]
      ring
    rw [hlin]; exact (innerSL ℝ _).differentiableAt.add (differentiableAt_const _)
  have heq : (fun q ↦ dtModifiedHamiltonianDensity b G c S ψ Cxh R h mh
        (dtInnovationOnlyDrift (scoreDrift S π) Cxh R mh yDot xa) xa q uStar) =
      (fun q ↦ dtHamiltonianDensity b G c S ψ β xa q uStar) +
      fun _ ↦ -(1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin (Cxh * R⁻¹) (h xa - mh), ψ xa⟫_ℝ +
        (1 / 2 : ℝ) * frobeniusInner (Cxh * R⁻¹ * Cxhᵀ) (euclideanJacobianMat ψ xa) := by
    ext q; rw [Pi.add_apply, dtModifiedHamiltonianDensity_eq_shifted_dtHamiltonianDensity]; ring
  rw [heq, TauCeti.gradient_add hdiff (differentiableAt_const _),
    dtContinuousStateVel_eq_gradient_costate]
  simp [gradient]

/-- **Remark 3.1 control-gradient invariance**: differentiating `dtModifiedHamiltonianDensity`
with respect to the control `u` recovers `G(xa)ᵀ pa + u`, confirming that both the innovation
correction `-(1 / 2) ⟪pa, C^{xh} R⁻¹ (h(xa) - m^h)⟫` and the second-order term
`(1 / 2) (C^{xh} R⁻¹ C^{hx}) : D_x ψ(xa)` are `u`-independent and preserve `\label{eq:openU}`. -/
theorem gradient_dtModifiedHamiltonianDensity_control
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy))
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    gradient (fun v ↦ dtModifiedHamiltonianDensity b G c S ψ Cxh R h mh βa xa pa v) u =
      Matrix.toEuclideanLin (G xa)ᵀ pa + u := by
  have heq : (fun v ↦ dtModifiedHamiltonianDensity b G c S ψ Cxh R h mh βa xa pa v) =
      fun v ↦ dtHamiltonianDensity b G c S ψ βa xa pa v +
        (-(1 / 2 : ℝ) * ⟪pa, Matrix.toEuclideanLin (Cxh * R⁻¹) (h xa - mh)⟫_ℝ +
          (1 / 2 : ℝ) * frobeniusInner (Cxh * R⁻¹ * Cxhᵀ) (euclideanJacobianMat ψ xa)) := by
    ext v; rw [dtModifiedHamiltonianDensity_apply]; ring
  rw [heq, TauCeti.gradient_add_const (f := fun v ↦ dtHamiltonianDensity b G c S ψ βa xa pa v)]
  exact gradient_dtHamiltonianDensity_control b G c S ψ βa xa pa u

/-- Modified stationary HJB right-hand side from Remark 3.1, with drift
`b + G U^* - (1 / 2) C^{xh} R⁻¹ (h - m^h)` and modified diffusion `S + C^{xh} R⁻¹ C^{hx}`. -/
def modifiedStationaryHJBRHS (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (vHat : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  stationaryHJBRHS
    (fun z ↦ b z - (1 / 2 : ℝ) • Matrix.toEuclideanLin (Cxh * R⁻¹) (h z - mh))
    G c (S + Cxh * R⁻¹ * Cxhᵀ) uStar vHat x

/-- Definitional unfolding of `modifiedStationaryHJBRHS`. -/
theorem modifiedStationaryHJBRHS_def (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (vHat : EuclideanSpace ℝ (Fin dx) → ℝ) :
    modifiedStationaryHJBRHS b G c S Cxh R h mh uStar vHat = stationaryHJBRHS
      (fun z ↦ b z - (1 / 2 : ℝ) • Matrix.toEuclideanLin (Cxh * R⁻¹) (h z - mh))
      G c (S + Cxh * R⁻¹ * Cxhᵀ) uStar vHat := by
  ext x; rw [modifiedStationaryHJBRHS]

@[simp, grind =]
theorem modifiedStationaryHJBRHS_apply (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (vHat : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    modifiedStationaryHJBRHS b G c S Cxh R h mh uStar vHat x =
      ⟪twinControlledDrift b G uStar x -
          (1 / 2 : ℝ) • Matrix.toEuclideanLin (Cxh * R⁻¹) (h x - mh), gradient vHat x⟫_ℝ +
        (1 / 2 : ℝ) * frobeniusInner (S + Cxh * R⁻¹ * Cxhᵀ) (hessianMatrix vHat x) +
        (1 / 2 : ℝ) * ‖uStar‖ ^ 2 + c x := by
  rw [modifiedStationaryHJBRHS_def, stationaryHJBRHS_apply, twinControlledDrift_apply,
    twinControlledDrift_apply]
  have hdrift : b x - (1 / 2 : ℝ) • Matrix.toEuclideanLin (Cxh * R⁻¹) (h x - mh) +
      Matrix.toEuclideanLin (G x) uStar =
      b x + Matrix.toEuclideanLin (G x) uStar -
        (1 / 2 : ℝ) • Matrix.toEuclideanLin (Cxh * R⁻¹) (h x - mh) := by abel
  rw [hdrift]

/-- **Remark 3.1 modified HJB gradient identity**: specializing `gradient_stationaryHJBRHS_eq`
to the modified drift `b - (1 / 2) C^{xh} R⁻¹ (h - m^h)` and diffusion `S + C^{xh} R⁻¹ C^{hx}`
yields the spatial gradient of `modifiedStationaryHJBRHS`. -/
theorem gradient_modifiedStationaryHJBRHS_eq
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (S : Matrix (Fin dx) (Fin dx) ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    {h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)}
    (mh : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    {vHat : EuclideanSpace ℝ (Fin dx) → ℝ} (hvHat : ContDiff ℝ 3 vHat)
    {x : EuclideanSpace ℝ (Fin dx)}
    (hdrift : DifferentiableAt ℝ (twinControlledDrift
      (fun z ↦ b z - (1 / 2 : ℝ) • Matrix.toEuclideanLin (Cxh * R⁻¹) (h z - mh)) G uStar) x)
    (hc : DifferentiableAt ℝ c x) :
    gradient (modifiedStationaryHJBRHS b G c S Cxh R h mh uStar vHat) x =
      Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift
        (fun z ↦ b z - (1 / 2 : ℝ) • Matrix.toEuclideanLin (Cxh * R⁻¹) (h z - mh)) G uStar) x)ᵀ
        (gradient vHat x) +
      Matrix.toEuclideanLin (euclideanJacobianMat (gradient vHat) x)
        (twinControlledDrift
          (fun z ↦ b z - (1 / 2 : ℝ) • Matrix.toEuclideanLin (Cxh * R⁻¹) (h z - mh)) G uStar x) +
      gradient (fun z ↦ c z + (1 / 2 : ℝ) * euclideanDiv
        (fun w ↦ Matrix.toEuclideanLin (S + Cxh * R⁻¹ * Cxhᵀ) (gradient vHat w)) z) x := by
  rw [modifiedStationaryHJBRHS_def]
  exact gradient_stationaryHJBRHS_eq (S + Cxh * R⁻¹ * Cxhᵀ) uStar hvHat hdrift hc

/-- **Remark 3.1 symmetric-matrix divergence identity**: when `R` is symmetric and `ψ` is
differentiable at `x`, `C^{xh} R⁻¹ C^{hx}` is symmetric and therefore
`(C^{xh} R⁻¹ C^{hx}) : D_x ψ(x) = ∇_x · (C^{xh} R⁻¹ C^{hx} ψ)(x)`. -/
theorem frobeniusInner_Cxh_Rinv_CxhT_eq_euclideanDiv
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) {R : Matrix (Fin dy) (Fin dy) ℝ} (hR : R.IsSymm)
    {ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)} {x : EuclideanSpace ℝ (Fin dx)}
    (hψ : DifferentiableAt ℝ ψ x) :
    frobeniusInner (Cxh * R⁻¹ * Cxhᵀ) (euclideanJacobianMat ψ x) =
      euclideanDiv (fun z ↦ Matrix.toEuclideanLin (Cxh * R⁻¹ * Cxhᵀ) (ψ z)) x := by
  have hsymm : (Cxh * R⁻¹ * Cxhᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hR.inv.eq, ← Matrix.mul_assoc]
  exact (euclideanDiv_toEuclideanLin_eq_frobeniusInner hsymm hψ).symm

/-- Section 3.2: discrete-time data-assimilation drift
with finitely many observation impulses
`∑_{n=1}^N w_n C^{xh} R⁻¹ (ẏ_{t_n}† - (1 / 2) (h(x) + m^h))`. -/
def dtDiscreteDataAssimilationDrift {N : ℕ}
    (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (yDotObs : Fin N → EuclideanSpace ℝ (Fin dy))
    (impulseWeight : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  βSOC x - ∑ n : Fin N, impulseWeight n •
    Matrix.toEuclideanLin (Cxh * R⁻¹) (yDotObs n - (1 / 2 : ℝ) • (h x + mh))

/-- Definitional unfolding of `dtDiscreteDataAssimilationDrift`. -/
theorem dtDiscreteDataAssimilationDrift_def {N : ℕ}
    (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (yDotObs : Fin N → EuclideanSpace ℝ (Fin dy))
    (impulseWeight : Fin N → ℝ) :
    dtDiscreteDataAssimilationDrift βSOC Cxh R h mh yDotObs impulseWeight = fun x ↦ βSOC x -
      ∑ n : Fin N, impulseWeight n •
        Matrix.toEuclideanLin (Cxh * R⁻¹) (yDotObs n - (1 / 2 : ℝ) • (h x + mh)) := by
  ext x; rw [dtDiscreteDataAssimilationDrift]

@[simp, grind =]
theorem dtDiscreteDataAssimilationDrift_apply {N : ℕ}
    (βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (yDotObs : Fin N → EuclideanSpace ℝ (Fin dy))
    (impulseWeight : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    dtDiscreteDataAssimilationDrift βSOC Cxh R h mh yDotObs impulseWeight x = βSOC x -
      ∑ n : Fin N, impulseWeight n •
        Matrix.toEuclideanLin (Cxh * R⁻¹) (yDotObs n - (1 / 2 : ℝ) • (h x + mh)) := by
  rw [dtDiscreteDataAssimilationDrift]

/-- Section 3.2 (`\label{eq:Hamiltonian ODE discrete}`b): discrete-time digital twin co-state
velocity obtained by specializing `dtContinuousCostateVel` to `dtDiscreteDataAssimilationDrift`. -/
def dtDiscreteCostateVel {N : ℕ} (γ ε : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (yDotObs : Fin N → EuclideanSpace ℝ (Fin dy))
    (impulseWeight : Fin N → ℝ) (uStar : EuclideanSpace ℝ (Fin du))
    (x p xDot : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  dtContinuousCostateVel γ ε b G c S ψ βSOC
    (dtDiscreteDataAssimilationDrift βSOC Cxh R h mh yDotObs impulseWeight) uStar x p xDot

/-- Definitional unfolding of `dtDiscreteCostateVel`. -/
theorem dtDiscreteCostateVel_def {N : ℕ} (γ ε : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (yDotObs : Fin N → EuclideanSpace ℝ (Fin dy))
    (impulseWeight : Fin N → ℝ) (uStar : EuclideanSpace ℝ (Fin du))
    (x p : EuclideanSpace ℝ (Fin dx)) :
    dtDiscreteCostateVel γ ε b G c S ψ βSOC Cxh R h mh yDotObs impulseWeight uStar x p =
      dtContinuousCostateVel γ ε b G c S ψ βSOC
        (dtDiscreteDataAssimilationDrift βSOC Cxh R h mh yDotObs impulseWeight) uStar x p := by
  ext xDot; rw [dtDiscreteCostateVel]

@[simp, grind =]
theorem dtDiscreteCostateVel_apply {N : ℕ} (γ ε : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : EuclideanSpace ℝ (Fin dy)) (yDotObs : Fin N → EuclideanSpace ℝ (Fin dy))
    (impulseWeight : Fin N → ℝ) (uStar : EuclideanSpace ℝ (Fin du))
    (x p xDot : EuclideanSpace ℝ (Fin dx)) :
    dtDiscreteCostateVel γ ε b G c S ψ βSOC Cxh R h mh yDotObs impulseWeight uStar x p xDot =
      dtContinuousCostateVel γ ε b G c S ψ βSOC
        (dtDiscreteDataAssimilationDrift βSOC Cxh R h mh yDotObs impulseWeight) uStar x p xDot := by
  rw [dtDiscreteCostateVel]

/-- **Exact derivation of `\label{eq:Hamiltonian ODE discrete}`b**: along `p = ψ(x)` (`ψ = ∇v`),
differentiating `dtHamiltonianDensity` with discrete-time drift `dtDiscreteDataAssimilationDrift`
with respect to `x` yields `dtDiscreteCostateVel`. -/
theorem dtDiscreteCostateVel_eq_gradient_state {N : ℕ} (γ ε : ℝ)
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (S : Matrix (Fin dx) (Fin dx) ℝ)
    {v : EuclideanSpace ℝ (Fin dx) → ℝ} (hv : ContDiff ℝ 3 v)
    {ψ βSOC : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)} (hψ_eq : ψ = gradient v)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    {h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)}
    (mh : EuclideanSpace ℝ (Fin dy)) (yDotObs : Fin N → EuclideanSpace ℝ (Fin dy))
    (impulseWeight : Fin N → ℝ) (uStar : EuclideanSpace ℝ (Fin du)) {x : EuclideanSpace ℝ (Fin dx)}
    (hdrift : DifferentiableAt ℝ (twinControlledDrift b G uStar) x) (hc : DifferentiableAt ℝ c x)
    (hβ_disc : DifferentiableAt ℝ
      (dtDiscreteDataAssimilationDrift βSOC Cxh R h mh yDotObs impulseWeight) x)
    (xDot : EuclideanSpace ℝ (Fin dx)) :
    ε⁻¹ • (-γ • ψ x +
      gradient (fun z ↦ dtHamiltonianDensity b G c S ψ
        (dtDiscreteDataAssimilationDrift βSOC Cxh R h mh yDotObs impulseWeight z) z (ψ x) uStar) x +
      (1 + ε) • Matrix.toEuclideanLin (euclideanJacobianMat ψ x) xDot) =
    dtDiscreteCostateVel γ ε b G c S ψ βSOC Cxh R h mh yDotObs impulseWeight uStar x (ψ x) xDot :=
  dtContinuousCostateVel_eq_gradient_state γ ε S hv hψ_eq uStar hdrift hc hβ_disc xDot

end PartiallyObservedDigitalTwin

end Papers.arxiv_2510_00937
