module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Rossella Foglia, Francesco Sergio
   Pisani, Vittorio Colao, "Limited-Memory LRSGA: An Iterative Method for Computing Nash
   Equilibria in Competitive Optimization Problems", arXiv:2510.26983,
   https://arxiv.org/abs/2510.26983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BroydenTwoLoop
public import PaperLib.Optimization.GameTheory.SymplecticGradient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2510_26983.GameSetup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Spectral Stability of Frozen LRSGA and SGA Iterations

Formalization of Section 3 (`\label{lem:sym-generalK}`, and
Corollary 3.3) of Foglia, Pisani, and Colao, *Limited-Memory LRSGA: An Iterative Method for
Computing Nash Equilibria in Competitive Optimization Problems* (`arXiv:2510.26983`), under standard
Lean axioms.

## Main declarations

* **Skew-preconditioned symmetric-part identity**:
  `Papers.arxiv_2510_26983.symPart_one_sub_smul_skew_mul_hessian`,
  `Papers.arxiv_2510_26983.symPart_one_sub_smul_lrsgaSkewMatrix_mul_gameHessian`.
* **Frozen LRSGA map, Jacobian, and local spectral contraction**:
  `Papers.arxiv_2510_26983.lrsgaFrozenMap`, `Papers.arxiv_2510_26983.lrsgaFrozenJac`,
  `Papers.arxiv_2510_26983.hasFDerivAt_lrsgaFrozenMap`,
  `Papers.arxiv_2510_26983.toMatrix_fderiv_lrsgaFrozenMap`,
  `Papers.arxiv_2510_26983.spectralRadius_fderiv_lrsgaFrozenMap_lt_one`,
  `Papers.arxiv_2510_26983.spectralRadius_fderiv_lrsgaFrozenMap_lt_one_div`.
* **Mixed-block Jacobian approximation & global perturbation bound (Corollary 3.3)**:
  `Papers.arxiv_2510_26983.gradXJacobian`, `Papers.arxiv_2510_26983.gradYJacobian`,
  `Papers.arxiv_2510_26983.blockRight_gradXJacobian_eq`,
  `Papers.arxiv_2510_26983.blockLeft_gradYJacobian_eq`,
  `Papers.arxiv_2510_26983.l2_opNorm_blockRight_le`,
  `Papers.arxiv_2510_26983.l2_opNorm_blockLeft_le`,
  `Papers.arxiv_2510_26983.l2_opNorm_lrsgaSkewMatrix_sub_gameSkewPart_le`,
  `Papers.arxiv_2510_26983.spectralRadius_fderiv_lrsgaFrozenMap_lt_one_of_block_bound`.
* **SGA specialization (`Δ_k = 0`)**:
  `Papers.arxiv_2510_26983.sgaFrozenMap`,
  `Papers.arxiv_2510_26983.sgaFrozenMap_eq_lrsgaFrozenMap`,
  `Papers.arxiv_2510_26983.hasFDerivAt_sgaFrozenMap`,
  `Papers.arxiv_2510_26983.toMatrix_fderiv_sgaFrozenMap`,
  `Papers.arxiv_2510_26983.spectralRadius_fderiv_sgaFrozenMap_lt_one`,
  `Papers.arxiv_2510_26983.spectralRadius_fderiv_sgaFrozenMap_lt_one_div`.
* **Concrete `Fin 2` non-commuting game witness**:
  `Papers.arxiv_2510_26983.exists_finTwo_spectralStability_witness`.

## Source correspondence

Anchored to `Chapters/LRSGAspettro.tex`:
* `\label{lem:sym-generalK}`, `\label{eq:sym-generalK}`:
  `symPart_one_sub_smul_skew_mul_hessian`,
  `symPart_one_sub_smul_lrsgaSkewMatrix_mul_gameHessian`.
* `\label{prop:LRSGA-Jac}`, `\label{eq:tau-comm}`:
  `lrsgaFrozenMap`, `lrsgaFrozenJac`, `hasFDerivAt_lrsgaFrozenMap`,
  `toMatrix_fderiv_lrsgaFrozenMap`, `spectralRadius_fderiv_lrsgaFrozenMap_lt_one`,
  `spectralRadius_fderiv_lrsgaFrozenMap_lt_one_div`.
* Mixed-block bound & Corollary 3.3:
  `gradXJacobian`, `gradYJacobian`, `blockRight_gradXJacobian_eq`, `blockLeft_gradYJacobian_eq`,
  `l2_opNorm_blockRight_le`, `l2_opNorm_blockLeft_le`,
  `l2_opNorm_lrsgaSkewMatrix_sub_gameSkewPart_le`,
  `spectralRadius_fderiv_lrsgaFrozenMap_lt_one_of_block_bound`.
* SGA specialization (`Δ_k = 0`):
  `sgaFrozenMap`, `sgaFrozenMap_eq_lrsgaFrozenMap`, `hasFDerivAt_sgaFrozenMap`,
  `toMatrix_fderiv_sgaFrozenMap`, `spectralRadius_fderiv_sgaFrozenMap_lt_one`,
  `spectralRadius_fderiv_sgaFrozenMap_lt_one_div`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_26983

section SymPartIdentity

/-- Skew-preconditioned symmetric-part identity for a decomposition `H = S + A` with `Sᵀ = S`,
`Aᵀ = -A`, `Kᵀ = -K`, and scalar `τ : ℝ`:
`symPart ((1 - τ • K) * H) = S + (τ / 2) • (S * K - K * S) - (τ / 2) • (K * A + A * K)`. -/
theorem symPart_one_sub_smul_skew_mul_hessian {d : ℕ}
    {H S A K : Matrix (Fin d) (Fin d) ℝ}
    (hH : H = S + A) (hS : Sᵀ = S) (hA : Aᵀ = -A) (hK : Kᵀ = -K) (τ : ℝ) :
    GameTheory.symPart ((1 - τ • K) * H) =
      S + (τ / 2) • (S * K - K * S) - (τ / 2) • (K * A + A * K) :=
  GameTheory.symPart_one_sub_smul_skew_mul hH hS hA hK τ

/-- Specialization of the skew-preconditioned symmetric-part identity to the game Hessian
`gameHessian f g wStar = gameSymPart f g wStar + gameSkewPart f g wStar` and the LRSGA skew
preconditioner `lrsgaSkewMatrix M N`. -/
theorem symPart_one_sub_smul_lrsgaSkewMatrix_mul_gameHessian {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (wStar : EuclideanSpace ℝ (Fin (m + n)))
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (τ : ℝ) :
    let SStar := gameSymPart f g wStar
    let AStar := gameSkewPart f g wStar
    let K := lrsgaSkewMatrix M N
    GameTheory.symPart ((1 - τ • K) * gameHessian f g wStar) =
      SStar + (τ / 2) • (SStar * K - K * SStar) - (τ / 2) • (K * AStar + AStar * K) := by
  intro SStar AStar K
  exact symPart_one_sub_smul_skew_mul_hessian
    (gameSymPart_add_gameSkewPart f g wStar).symm
    (GameTheory.transpose_symPart (gameHessian f g wStar))
    (GameTheory.transpose_skewPart (gameHessian f g wStar))
    (transpose_lrsgaSkewMatrix M N) τ

end SymPartIdentity

section FrozenLRSGAStability

/-- Frozen LRSGA iteration map `T_k(w) = w - η (I - τ α(M, N)) F(w)` with fixed mixed-block
approximations `M` and `N`. -/
noncomputable def lrsgaFrozenMap {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  lrsgaStep f g M N η τ w

/-- Definitional unfolding of `lrsgaFrozenMap`. -/
theorem lrsgaFrozenMap_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    lrsgaFrozenMap f g M N η τ w = lrsgaStep f g M N η τ w :=
  rfl

/-- Agreement of `lrsgaFrozenMap` with `lrsgaStep`. -/
@[simp, grind =]
theorem lrsgaFrozenMap_eq_lrsgaStep {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    lrsgaFrozenMap f g M N η τ w = lrsgaStep f g M N η τ w :=
  rfl

/-- Jacobian matrix `DT_k(w*) = I - η (I - τ α(M, N)) H(w*)` of the frozen LRSGA map at `w*`
in the standard Euclidean basis. -/
noncomputable def lrsgaFrozenJac {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (wStar : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  1 - η • ((1 - τ • lrsgaSkewMatrix M N) * gameHessian f g wStar)

/-- Definitional unfolding of `lrsgaFrozenJac`. -/
theorem lrsgaFrozenJac_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (wStar : EuclideanSpace ℝ (Fin (m + n))) :
    lrsgaFrozenJac f g M N η τ wStar =
      1 - η • ((1 - τ • lrsgaSkewMatrix M N) * gameHessian f g wStar) :=
  rfl

private lemma differentiableAt_gameGrad {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) :
    DifferentiableAt ℝ (gameGrad f g) w := by
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.fderiv_right le_rfl).differentiableAt one_ne_zero
  let e := EuclideanSpace.basisFun (Fin (m + n)) ℝ
  have hpartialX_diff : ∀ i : Fin m, DifferentiableAt ℝ (fun w' ↦ partialX f w' i) w := by
    intro i
    change DifferentiableAt ℝ
      ((ContinuousLinearMap.apply ℝ ℝ (e (Fin.castAdd n i))) ∘ fderiv ℝ f) w
    exact (ContinuousLinearMap.apply ℝ ℝ (e (Fin.castAdd n i))).differentiableAt.comp w hf'_diff
  have hpartialY_diff : ∀ j : Fin n, DifferentiableAt ℝ (fun w' ↦ partialY g w' j) w := by
    intro j
    change DifferentiableAt ℝ
      ((ContinuousLinearMap.apply ℝ ℝ (e (Fin.natAdd m j))) ∘ fderiv ℝ g) w
    exact (ContinuousLinearMap.apply ℝ ℝ (e (Fin.natAdd m j))).differentiableAt.comp w hg'_diff
  have hgrad_sum : gameGrad f g = fun w' ↦
      (∑ i : Fin m, partialX f w' i • e (Fin.castAdd n i)) +
      (∑ j : Fin n, partialY g w' j • e (Fin.natAdd m j)) := by
    ext w' k
    have hsum : gameGrad f g w' = ∑ r : Fin (m + n), (gameGrad f g w' r) • e r :=
      (e.sum_repr (gameGrad f g w')).symm
    rw [hsum, Fin.sum_univ_add]
    simp [e, gameGrad_def, joinVec_def]
  rw [hgrad_sum]
  exact DifferentiableAt.add
    (DifferentiableAt.fun_sum fun i _ ↦ (hpartialX_diff i).smul_const _)
    (DifferentiableAt.fun_sum fun j _ ↦ (hpartialY_diff j).smul_const _)

private lemma toMatrix_toEuclideanCLM {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B : _ →ₗ[ℝ] _) = B := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) B (EuclideanSpace.basisFun (Fin d) ℝ j)).ofLp i = B i j
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]

/-- Fréchet differentiability of `lrsgaFrozenMap f g M N η τ` at `wStar` when `f` and `g` are `C²`
at `wStar`. -/
theorem hasFDerivAt_lrsgaFrozenMap {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (η τ : ℝ) :
    HasFDerivAt (lrsgaFrozenMap f g M N η τ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + n))) -
        η • ((Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - τ • lrsgaSkewMatrix M N)).comp
          (fderiv ℝ (gameGrad f g) wStar)))
      wStar := by
  let P : EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - τ • lrsgaSkewMatrix M N)
  have hmap_eq : lrsgaFrozenMap f g M N η τ = fun w ↦ w - η • P (gameGrad f g w) := by
    ext w i
    simp only [lrsgaFrozenMap_def, lrsgaStep_def, P, PiLp.sub_apply, PiLp.smul_apply]
    have hof : (P (gameGrad f g w)).ofLp =
        (1 - τ • lrsgaSkewMatrix M N) *ᵥ (gameGrad f g w).ofLp :=
      Matrix.ofLp_toEuclideanCLM (1 - τ • lrsgaSkewMatrix M N) (gameGrad f g w)
    exact congrArg (fun v : Fin (m + n) → ℝ ↦ w i - η • v i) hof.symm
  rw [hmap_eq]
  have hgrad : HasFDerivAt (gameGrad f g) (fderiv ℝ (gameGrad f g) wStar) wStar :=
    (differentiableAt_gameGrad hf hg).hasFDerivAt
  have hcomp : HasFDerivAt (fun w ↦ η • P (gameGrad f g w))
      (η • (P.comp (fderiv ℝ (gameGrad f g) wStar))) wStar :=
    (P.hasFDerivAt.comp wStar hgrad).const_smul η
  exact (hasFDerivAt_id wStar).sub hcomp

/-- Matrix representation of `fderiv ℝ (lrsgaFrozenMap f g M N η τ) wStar` in the standard
Euclidean basis equals `lrsgaFrozenJac f g M N η τ wStar`. -/
theorem toMatrix_fderiv_lrsgaFrozenMap {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (η τ : ℝ) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
      (fderiv ℝ (lrsgaFrozenMap f g M N η τ) wStar : _ →ₗ[ℝ] _) =
      lrsgaFrozenJac f g M N η τ wStar := by
  let b := (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
  let P : EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - τ • lrsgaSkewMatrix M N)
  have hfderiv : fderiv ℝ (lrsgaFrozenMap f g M N η τ) wStar =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + n))) -
        η • (P.comp (fderiv ℝ (gameGrad f g) wStar)) :=
    (hasFDerivAt_lrsgaFrozenMap hf hg M N η τ).fderiv
  have hid :
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + n))) :
        EuclideanSpace ℝ (Fin (m + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + n))) =
      LinearMap.id := rfl
  rw [hfderiv, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_comp, hid,
    map_sub, map_smul, LinearMap.toMatrix_id, LinearMap.toMatrix_comp b b b,
    toMatrix_toEuclideanCLM (1 - τ • lrsgaSkewMatrix M N), ← gameHessian_def, ← lrsgaFrozenJac_def]

/-- Local spectral stability of the frozen LRSGA map: under `S* = gameSymPart f g wStar ≻ 0` and
`τ * (‖S* A* - A* S*‖ + ‖S* Δ_k - Δ_k S*‖ + ‖Δ_k A* + A* Δ_k‖) < 2 * λ_min(S*)` with `τ > 0`,
there exists `ηBar > 0` such that `ρ(DT_k(w*)) < 1` for all `0 < η < ηBar`. -/
theorem spectralRadius_fderiv_lrsgaFrozenMap_lt_one {m n : ℕ}
    [Nonempty (Fin (m + n))]
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (hS : (gameSymPart f g wStar).PosDef) {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_lt :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let Δk := lrsgaSkewMatrix M N - AStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ * (‖SStar * AStar - AStar * SStar‖ + ‖SStar * Δk - Δk * SStar‖ +
        ‖Δk * AStar + AStar * Δk‖) < 2 * lamMin) :
    ∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
      spectralRadius ℂ
        ((LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (fderiv ℝ (lrsgaFrozenMap f g M N η τ) wStar : _ →ₗ[ℝ] _)).map Complex.ofReal) < 1 := by
  obtain ⟨hlam_pos, hS_eig, _⟩ := GameTheory.PosDef.rayleigh_lower_bound hS
  obtain ⟨ηBar, hηBar_pos, hspec⟩ := GameTheory.spectralRadius_one_sub_smul_skew_precond_lt_one
    (gameSymPart_add_gameSkewPart f g wStar).symm
    (GameTheory.transpose_symPart (gameHessian f g wStar))
    (GameTheory.transpose_skewPart (gameHessian f g wStar))
    (transpose_lrsgaSkewMatrix M N)
    hlam_pos hS_eig hτ_pos hτ_lt
  refine ⟨ηBar, hηBar_pos, fun η hη_pos hη_lt ↦ ?_⟩
  rw [toMatrix_fderiv_lrsgaFrozenMap hf hg M N η τ, lrsgaFrozenJac_def]
  exact hspec η hη_pos hη_lt

/-- Fractional `τ`-bound version of local spectral stability for the frozen LRSGA map when the
commutator-perturbation denominator is nonzero. -/
theorem spectralRadius_fderiv_lrsgaFrozenMap_lt_one_div {m n : ℕ}
    [Nonempty (Fin (m + n))]
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (hS : (gameSymPart f g wStar).PosDef) {τ : ℝ} (hτ_pos : 0 < τ)
    (hdenom :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let Δk := lrsgaSkewMatrix M N - AStar
      ‖SStar * AStar - AStar * SStar‖ + ‖SStar * Δk - Δk * SStar‖ +
        ‖Δk * AStar + AStar * Δk‖ ≠ 0)
    (hτ_lt :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let Δk := lrsgaSkewMatrix M N - AStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      let denom := ‖SStar * AStar - AStar * SStar‖ + ‖SStar * Δk - Δk * SStar‖ +
        ‖Δk * AStar + AStar * Δk‖
      τ < 2 * lamMin / denom) :
    ∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
      spectralRadius ℂ
        ((LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (fderiv ℝ (lrsgaFrozenMap f g M N η τ) wStar : _ →ₗ[ℝ] _)).map Complex.ofReal) < 1 := by
  have hnonneg :
      0 ≤
        let SStar := gameSymPart f g wStar
        let AStar := gameSkewPart f g wStar
        let Δk := lrsgaSkewMatrix M N - AStar
        ‖SStar * AStar - AStar * SStar‖ + ‖SStar * Δk - Δk * SStar‖ +
          ‖Δk * AStar + AStar * Δk‖ := by
    positivity
  have hmul :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let Δk := lrsgaSkewMatrix M N - AStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ * (‖SStar * AStar - AStar * SStar‖ + ‖SStar * Δk - Δk * SStar‖ +
        ‖Δk * AStar + AStar * Δk‖) < 2 * lamMin :=
    (GameTheory.mul_lt_two_mul_iff_lt_div hnonneg hdenom).mpr hτ_lt
  exact spectralRadius_fderiv_lrsgaFrozenMap_lt_one hf hg M N hS hτ_pos hmul

end FrozenLRSGAStability

section MixedBlockBoundAndCorollary

/-- Full Jacobian matrix `D(∂ₓ f(w))` of Player 1's partial gradient in
`Matrix (Fin m) (Fin (m + n)) ℝ`, with leading `Fin.castAdd n` columns given by `hessianXX f w`
and trailing `Fin.natAdd m` columns given by `hessianXY f w`. -/
noncomputable def gradXJacobian {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin m) (Fin (m + n)) ℝ :=
  fun i k ↦ fderiv ℝ (fderiv ℝ f) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ k)

/-- Full Jacobian matrix `D(∂_y g(w))` of Player 2's partial gradient in
`Matrix (Fin n) (Fin (m + n)) ℝ`, with leading `Fin.castAdd n` columns given by `hessianYX g w`
and trailing `Fin.natAdd m` columns given by `hessianYY g w`. -/
noncomputable def gradYJacobian {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin n) (Fin (m + n)) ℝ :=
  fun i k ↦ fderiv ℝ (fderiv ℝ g) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ k)

/-- Definitional unfolding of `gradXJacobian`. -/
theorem gradXJacobian_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    gradXJacobian f w = fun i k ↦ fderiv ℝ (fderiv ℝ f) w
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ k) :=
  rfl

/-- Definitional unfolding of `gradYJacobian`. -/
theorem gradYJacobian_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    gradYJacobian g w = fun i k ↦ fderiv ℝ (fderiv ℝ g) w
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ k) :=
  rfl

/-- Entrywise evaluation of `gradXJacobian`. -/
@[simp, grind =]
theorem gradXJacobian_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n)))
    (i : Fin m) (k : Fin (m + n)) :
    gradXJacobian f w i k = fderiv ℝ (fderiv ℝ f) w
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ k) :=
  rfl

/-- Entrywise evaluation of `gradYJacobian`. -/
@[simp, grind =]
theorem gradYJacobian_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n)))
    (i : Fin n) (k : Fin (m + n)) :
    gradYJacobian g w i k = fderiv ℝ (fderiv ℝ g) w
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ k) :=
  rfl

/-- Leading `m`-column block of `gradXJacobian f w` equals `hessianXX f w`. -/
@[simp]
theorem blockLeft_gradXJacobian_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    blockLeft (gradXJacobian f w) = hessianXX f w := by
  ext i j
  simp only [blockLeft_apply, gradXJacobian_apply, hessianXX_apply]

/-- Trailing `n`-column block of `gradXJacobian f w` equals `hessianXY f w`. -/
@[simp]
theorem blockRight_gradXJacobian_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    blockRight (gradXJacobian f w) = hessianXY f w := by
  ext i j
  simp only [blockRight_apply, gradXJacobian_apply, hessianXY_apply]

/-- Leading `m`-column block of `gradYJacobian g w` equals `hessianYX g w`. -/
@[simp]
theorem blockLeft_gradYJacobian_eq {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    blockLeft (gradYJacobian g w) = hessianYX g w := by
  ext i j
  simp only [blockLeft_apply, gradYJacobian_apply, hessianYX_apply]

/-- Trailing `n`-column block of `gradYJacobian g w` equals `hessianYY g w`. -/
@[simp]
theorem blockRight_gradYJacobian_eq {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    blockRight (gradYJacobian g w) = hessianYY g w := by
  ext i j
  simp only [blockRight_apply, gradYJacobian_apply, hessianYY_apply]

private lemma blockRight_sub {ι : Type*} {m n : ℕ}
    (A B : Matrix ι (Fin (m + n)) ℝ) :
    blockRight (A - B) = blockRight A - blockRight B := by
  ext i j
  simp only [blockRight_apply, Matrix.sub_apply]

private lemma blockLeft_sub {ι : Type*} {m n : ℕ}
    (A B : Matrix ι (Fin (m + n)) ℝ) :
    blockLeft (A - B) = blockLeft A - blockLeft B := by
  ext i j
  simp only [blockLeft_apply, Matrix.sub_apply]

/-- Submatrix column-block projection `blockRight` does not increase `ℓ²` operator norm:
`‖blockRight μ‖ ≤ ‖μ‖`. -/
theorem l2_opNorm_blockRight_le {ι : Type*} [Fintype ι] {m n : ℕ}
    (μ : Matrix ι (Fin (m + n)) ℝ) :
    ‖blockRight μ‖ ≤ ‖μ‖ := by
  classical
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap (blockRight μ)
  set TFull : EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap μ
  change ‖T‖ ≤ ‖TFull‖
  refine T.opNorm_le_bound (norm_nonneg TFull) fun y ↦ ?_
  have hz_norm : ‖joinRightCLM m n y‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg y), joinRightCLM_apply, norm_sq_joinVec,
      norm_zero, zero_pow two_ne_zero, zero_add]
  have hmul_eq : ∀ i : ι, (blockRight μ *ᵥ y.ofLp) i = (μ *ᵥ (joinRightCLM m n y).ofLp) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, blockRight_apply, joinRightCLM_apply]
    have hzero : (∑ j : Fin m, μ i (Fin.castAdd n j) *
        (joinVec (0 : EuclideanSpace ℝ (Fin m)) y).ofLp (Fin.castAdd n j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hT_eq : T y = TFull (joinRightCLM m n y) := by
    ext i
    exact hmul_eq i
  rw [hT_eq, ← hz_norm]
  exact TFull.le_opNorm (joinRightCLM m n y)

/-- Submatrix column-block projection `blockLeft` does not increase `ℓ²` operator norm:
`‖blockLeft ν‖ ≤ ‖ν‖`. -/
theorem l2_opNorm_blockLeft_le {ι : Type*} [Fintype ι] {m n : ℕ}
    (ν : Matrix ι (Fin (m + n)) ℝ) :
    ‖blockLeft ν‖ ≤ ‖ν‖ := by
  classical
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  set T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap (blockLeft ν)
  set TFull : EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap ν
  change ‖T‖ ≤ ‖TFull‖
  refine T.opNorm_le_bound (norm_nonneg TFull) fun x ↦ ?_
  have hz_norm : ‖joinLeftCLM m n x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x), joinLeftCLM_apply, norm_sq_joinVec,
      norm_zero, zero_pow two_ne_zero, add_zero]
  have hmul_eq : ∀ i : ι, (blockLeft ν *ᵥ x.ofLp) i = (ν *ᵥ (joinLeftCLM m n x).ofLp) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, blockLeft_apply, joinLeftCLM_apply]
    have hzero : (∑ j : Fin n, ν i (Fin.natAdd m j) *
        (joinVec x (0 : EuclideanSpace ℝ (Fin n))).ofLp (Fin.natAdd m j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hT_eq : T x = TFull (joinLeftCLM m n x) := by
    ext i
    exact hmul_eq i
  rw [hT_eq, ← hz_norm]
  exact TFull.le_opNorm (joinLeftCLM m n x)

private lemma gameSkewPart_eq_lrsgaSkewMatrix {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) :
    gameSkewPart f g w = lrsgaSkewMatrix (hessianXY f w) (hessianYX g w) := by
  ext r c
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) c)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) c) r
  · simp only [gameSkewPart_def, GameTheory.skewPart_apply,
      gameHessian_castAdd_castAdd hf hg, lrsgaSkewMatrix_castAdd_castAdd]
    rw [(hessianXX_isSymm hf).apply i₁ j₁]
    ring
  · simp only [gameSkewPart_def, GameTheory.skewPart_apply,
      gameHessian_castAdd_natAdd hf hg, gameHessian_natAdd_castAdd hf hg,
      lrsgaSkewMatrix_castAdd_natAdd]
    ring
  · simp only [gameSkewPart_def, GameTheory.skewPart_apply,
      gameHessian_natAdd_castAdd hf hg, gameHessian_castAdd_natAdd hf hg,
      lrsgaSkewMatrix_natAdd_castAdd]
    ring
  · simp only [gameSkewPart_def, GameTheory.skewPart_apply,
      gameHessian_natAdd_natAdd hf hg, lrsgaSkewMatrix_natAdd_natAdd]
    rw [(hessianYY_isSymm hg).apply i₂ j₂]
    ring

private lemma lrsgaSkewMatrix_sub {m n : ℕ}
    (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ) (N₁ N₂ : Matrix (Fin n) (Fin m) ℝ) :
    lrsgaSkewMatrix M₁ N₁ - lrsgaSkewMatrix M₂ N₂ =
      GameTheory.blockSkewFin ((1 / 2 : ℝ) • ((M₁ - M₂) - (N₁ - N₂)ᵀ)) := by
  ext r c
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) c)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) c) r
  · simp
  · simp only [Matrix.sub_apply, lrsgaSkewMatrix_castAdd_natAdd,
      GameTheory.blockSkewFin_castAdd_natAdd, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  · simp only [Matrix.sub_apply, lrsgaSkewMatrix_natAdd_castAdd,
      GameTheory.blockSkewFin_natAdd_castAdd, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  · simp

/-- Mixed-block skew-matrix approximation bound: if `‖μ - gradXJacobian f wStar‖ ≤ δ` and
`‖ν - gradYJacobian g wStar‖ ≤ δ`, then
`‖lrsgaSkewMatrix (blockRight μ) (blockLeft ν) - gameSkewPart f g wStar‖ ≤ δ`. -/
theorem l2_opNorm_lrsgaSkewMatrix_sub_gameSkewPart_le {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    {μ : Matrix (Fin m) (Fin (m + n)) ℝ} {ν : Matrix (Fin n) (Fin (m + n)) ℝ} {δ : ℝ}
    (hμ : ‖μ - gradXJacobian f wStar‖ ≤ δ)
    (hν : ‖ν - gradYJacobian g wStar‖ ≤ δ) :
    ‖lrsgaSkewMatrix (blockRight μ) (blockLeft ν) - gameSkewPart f g wStar‖ ≤ δ := by
  rw [gameSkewPart_eq_lrsgaSkewMatrix hf hg, lrsgaSkewMatrix_sub,
    GameTheory.l2_opNorm_blockSkewFin, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htr : ‖(blockLeft ν - hessianYX g wStar)ᵀ‖ = ‖blockLeft ν - hessianYX g wStar‖ := by
    have hconj : (blockLeft ν - hessianYX g wStar)ᵀ = (blockLeft ν - hessianYX g wStar)ᴴ := by
      ext i j
      simp
    rw [hconj, Matrix.l2_opNorm_conjTranspose]
  have h1 : ‖blockRight μ - hessianXY f wStar‖ ≤ δ := by
    rw [← blockRight_gradXJacobian_eq f wStar, ← blockRight_sub]
    exact (l2_opNorm_blockRight_le _).trans hμ
  have h2 : ‖blockLeft ν - hessianYX g wStar‖ ≤ δ := by
    rw [← blockLeft_gradYJacobian_eq g wStar, ← blockLeft_sub]
    exact (l2_opNorm_blockLeft_le _).trans hν
  have hsub : ‖(blockRight μ - hessianXY f wStar) - (blockLeft ν - hessianYX g wStar)ᵀ‖ ≤
      δ + δ :=
    (norm_sub_le _ _).trans (by rw [htr]; exact add_le_add h1 h2)
  calc
    (1 / 2 : ℝ) * ‖(blockRight μ - hessianXY f wStar) - (blockLeft ν - hessianYX g wStar)ᵀ‖
      ≤ (1 / 2 : ℝ) * (δ + δ) := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = δ := by ring

/-- Global mixed-block spectral stability of the frozen LRSGA map: under
`S* = gameSymPart f g wStar ≻ 0`, `δ > 0`, `‖μ - gradXJacobian f wStar‖ ≤ δ`,
`‖ν - gradYJacobian g wStar‖ ≤ δ`, and
`0 < τ < 2 * λ_min(S*) / (‖S* A* - A* S*‖ + 2 * (‖S*‖ + ‖A*‖) * δ)`, there exists `ηBar > 0`
such that `ρ(DT_k(w*)) < 1` for all `0 < η < ηBar`. -/
theorem spectralRadius_fderiv_lrsgaFrozenMap_lt_one_of_block_bound {m n : ℕ}
    [Nonempty (Fin (m + n))]
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    (hS : (gameSymPart f g wStar).PosDef)
    {μ : Matrix (Fin m) (Fin (m + n)) ℝ} {ν : Matrix (Fin n) (Fin (m + n)) ℝ} {δ τ : ℝ}
    (hδ : 0 < δ)
    (hμ : ‖μ - gradXJacobian f wStar‖ ≤ δ)
    (hν : ‖ν - gradYJacobian g wStar‖ ≤ δ)
    (hτ_pos : 0 < τ)
    (hτ_lt :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ < 2 * lamMin / (‖SStar * AStar - AStar * SStar‖ + 2 * (‖SStar‖ + ‖AStar‖) * δ)) :
    ∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
      spectralRadius ℂ
        ((LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (fderiv ℝ (lrsgaFrozenMap f g (blockRight μ) (blockLeft ν) η τ) wStar :
            _ →ₗ[ℝ] _)).map Complex.ofReal) < 1 := by
  have hΔ : ‖lrsgaSkewMatrix (blockRight μ) (blockLeft ν) - gameSkewPart f g wStar‖ ≤ δ :=
    l2_opNorm_lrsgaSkewMatrix_sub_gameSkewPart_le hf hg hμ hν
  obtain ⟨hlam_pos, hS_eig, _⟩ := GameTheory.PosDef.rayleigh_lower_bound hS
  obtain ⟨ηBar, hηBar_pos, hspec⟩ :=
    GameTheory.spectralRadius_one_sub_smul_skew_precond_lt_one_of_norm_sub_le
      (gameSymPart_add_gameSkewPart f g wStar).symm
      (GameTheory.transpose_symPart (gameHessian f g wStar))
      (GameTheory.transpose_skewPart (gameHessian f g wStar))
      (transpose_lrsgaSkewMatrix (blockRight μ) (blockLeft ν))
      hlam_pos hS_eig hδ hΔ hτ_pos hτ_lt
  refine ⟨ηBar, hηBar_pos, fun η hη_pos hη_lt ↦ ?_⟩
  rw [toMatrix_fderiv_lrsgaFrozenMap hf hg (blockRight μ) (blockLeft ν) η τ, lrsgaFrozenJac_def]
  exact hspec η hη_pos hη_lt

end MixedBlockBoundAndCorollary

section SGASpecialization

/-- Frozen Symplectic Gradient Adjustment (SGA) map `T^{SGA}_*(w) = w - η (I - τ A(w*)) F(w)`
with antisymmetric preconditioner frozen at `w*`. -/
noncomputable def sgaFrozenMap {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin (m + n))) (η τ : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  w - η • WithLp.toLp 2 ((1 - τ • gameSkewPart f g wStar) *ᵥ (gameGrad f g w).ofLp)

/-- Definitional unfolding of `sgaFrozenMap`. -/
theorem sgaFrozenMap_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin (m + n))) (η τ : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + n))) :
    sgaFrozenMap f g wStar η τ w =
      w - η • WithLp.toLp 2 ((1 - τ • gameSkewPart f g wStar) *ᵥ (gameGrad f g w).ofLp) :=
  rfl

/-- Exact agreement of `sgaFrozenMap f g wStar η τ` with `lrsgaFrozenMap` evaluated at the exact
mixed second-derivative blocks `hessianXY f wStar` and `hessianYX g wStar` (`Δ_k = 0`). -/
theorem sgaFrozenMap_eq_lrsgaFrozenMap {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    sgaFrozenMap f g wStar η τ w =
      lrsgaFrozenMap f g (hessianXY f wStar) (hessianYX g wStar) η τ w := by
  rw [sgaFrozenMap_def, lrsgaFrozenMap_def, lrsgaStep_def, gameSkewPart_eq_lrsgaSkewMatrix hf hg]

/-- Fréchet differentiability of `sgaFrozenMap f g wStar η τ` at `wStar` when `f` and `g` are `C²`
at `wStar`. -/
theorem hasFDerivAt_sgaFrozenMap {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar) (η τ : ℝ) :
    HasFDerivAt (sgaFrozenMap f g wStar η τ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + n))) -
        η • ((Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - τ • gameSkewPart f g wStar)).comp
          (fderiv ℝ (gameGrad f g) wStar)))
      wStar := by
  have hfun : sgaFrozenMap f g wStar η τ =
      lrsgaFrozenMap f g (hessianXY f wStar) (hessianYX g wStar) η τ :=
    funext (sgaFrozenMap_eq_lrsgaFrozenMap hf hg η τ)
  rw [hfun, gameSkewPart_eq_lrsgaSkewMatrix hf hg]
  exact hasFDerivAt_lrsgaFrozenMap hf hg (hessianXY f wStar) (hessianYX g wStar) η τ

/-- Matrix representation of `fderiv ℝ (sgaFrozenMap f g wStar η τ) wStar` in the standard
Euclidean basis equals `1 - η • ((1 - τ • gameSkewPart f g wStar) * gameHessian f g wStar)`. -/
theorem toMatrix_fderiv_sgaFrozenMap {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar) (η τ : ℝ) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
      (fderiv ℝ (sgaFrozenMap f g wStar η τ) wStar : _ →ₗ[ℝ] _) =
      1 - η • ((1 - τ • gameSkewPart f g wStar) * gameHessian f g wStar) := by
  have hfun : sgaFrozenMap f g wStar η τ =
      lrsgaFrozenMap f g (hessianXY f wStar) (hessianYX g wStar) η τ :=
    funext (sgaFrozenMap_eq_lrsgaFrozenMap hf hg η τ)
  rw [hfun, toMatrix_fderiv_lrsgaFrozenMap hf hg (hessianXY f wStar) (hessianYX g wStar) η τ,
    lrsgaFrozenJac_def, ← gameSkewPart_eq_lrsgaSkewMatrix hf hg]

/-- Local spectral stability of the frozen SGA map (`Δ_k = 0`): under `S* ≻ 0` and
`τ * ‖S* A* - A* S*‖ < 2 * λ_min(S*)` with `τ > 0`, there exists `ηBar > 0` such that
`ρ(DT^{SGA}_*(w*)) < 1` for all `0 < η < ηBar`. -/
theorem spectralRadius_fderiv_sgaFrozenMap_lt_one {m n : ℕ}
    [Nonempty (Fin (m + n))]
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    (hS : (gameSymPart f g wStar).PosDef) {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_lt :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ * ‖SStar * AStar - AStar * SStar‖ < 2 * lamMin) :
    ∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
      spectralRadius ℂ
        ((LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (fderiv ℝ (sgaFrozenMap f g wStar η τ) wStar : _ →ₗ[ℝ] _)).map Complex.ofReal) < 1 := by
  have hfun : sgaFrozenMap f g wStar =
      fun η τ ↦ lrsgaFrozenMap f g (hessianXY f wStar) (hessianYX g wStar) η τ := by
    funext η τ w
    exact sgaFrozenMap_eq_lrsgaFrozenMap hf hg η τ w
  have hΔ0 : lrsgaSkewMatrix (hessianXY f wStar) (hessianYX g wStar) - gameSkewPart f g wStar = 0 :=
    sub_eq_zero.mpr (gameSkewPart_eq_lrsgaSkewMatrix hf hg).symm
  have hmul :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let Δk := lrsgaSkewMatrix (hessianXY f wStar) (hessianYX g wStar) - AStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ * (‖SStar * AStar - AStar * SStar‖ + ‖SStar * Δk - Δk * SStar‖ +
        ‖Δk * AStar + AStar * Δk‖) < 2 * lamMin := by
    dsimp only
    rw [hΔ0]
    simpa using hτ_lt
  rw [hfun]
  exact spectralRadius_fderiv_lrsgaFrozenMap_lt_one
    hf hg (hessianXY f wStar) (hessianYX g wStar) hS hτ_pos hmul

/-- Fractional `τ`-bound version of local spectral stability for the frozen SGA map (`Δ_k = 0`)
when `‖S* A* - A* S*‖ ≠ 0`. -/
theorem spectralRadius_fderiv_sgaFrozenMap_lt_one_div {m n : ℕ}
    [Nonempty (Fin (m + n))]
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar) (hg : ContDiffAt ℝ 2 g wStar)
    (hS : (gameSymPart f g wStar).PosDef) {τ : ℝ} (hτ_pos : 0 < τ)
    (hdenom : ‖gameSymPart f g wStar * gameSkewPart f g wStar -
      gameSkewPart f g wStar * gameSymPart f g wStar‖ ≠ 0)
    (hτ_lt :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ < 2 * lamMin / ‖SStar * AStar - AStar * SStar‖) :
    ∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
      spectralRadius ℂ
        ((LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
          (fderiv ℝ (sgaFrozenMap f g wStar η τ) wStar : _ →ₗ[ℝ] _)).map Complex.ofReal) < 1 := by
  have hmul :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ * ‖SStar * AStar - AStar * SStar‖ < 2 * lamMin :=
    (GameTheory.mul_lt_two_mul_iff_lt_div (norm_nonneg _) hdenom).mpr hτ_lt
  exact spectralRadius_fderiv_sgaFrozenMap_lt_one hf hg hS hτ_pos hmul

end SGASpecialization

section ConcreteWitness

private lemma le_inf'_eigenvalues_of_dotProduct_le {d : ℕ} [Nonempty (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {μ : ℝ}
    (hray : ∀ v : Fin d → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)) :
    μ ≤ Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues := by
  refine (Finset.le_inf'_iff Finset.univ_nonempty hS.1.eigenvalues).mpr fun i _ ↦ ?_
  let b := hS.1.eigenvectorBasis
  let v : Fin d → ℝ := (b i).ofLp
  have hv_dot : v ⬝ᵥ v = 1 := by
    have hnorm : ‖b i‖ ^ 2 = 1 := by
      rw [b.orthonormal.norm_eq_one i, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    simpa [v, dotProduct, sq] using hnorm
  have heig : S *ᵥ v = hS.1.eigenvalues i • v := hS.1.mulVec_eigenvectorBasis i
  have hle : μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v) := hray v
  rw [heig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, mul_one] at hle
  exact hle

private lemma l2_opNorm_finOneTwo_le (M : Matrix (Fin 1) (Fin 2) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : ℝ, (M 0 0 * x + M 0 1 * y) ^ 2 ≤ C ^ 2 * (x ^ 2 + y ^ 2)) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  set T := (Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap M
  change ‖T‖ ≤ C
  refine T.opNorm_le_bound hC fun z ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change ∑ i : Fin 1, ((M *ᵥ z.ofLp) i) ^ 2 ≤ C ^ 2 * ∑ j : Fin 2, (z.ofLp j) ^ 2
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  exact h (z 0) (z 1)

private lemma l2_opNorm_finTwo_le (M : Matrix (Fin 2) (Fin 2) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : ℝ,
      (M 0 0 * x + M 0 1 * y) ^ 2 + (M 1 0 * x + M 1 1 * y) ^ 2 ≤ C ^ 2 * (x ^ 2 + y ^ 2)) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  set T := (Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap M
  change ‖T‖ ≤ C
  refine T.opNorm_le_bound hC fun z ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change ∑ i : Fin 2, ((M *ᵥ z.ofLp) i) ^ 2 ≤ C ^ 2 * ∑ j : Fin 2, (z.ofLp j) ^ 2
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  exact h (z 0) (z 1)

/-- Concrete `Fin 2` non-commuting quadratic game witness on
`f(x, y) = 1/2 x^2 + x y` and `g(x, y) = y^2 - x y` around `w* = 0`: verifies the Nash equilibrium
condition, `C²` regularity, non-commutativity of `S*` and `A*`, strict inexactness `α_k ≠ A*`,
the mixed-block `δ`-perturbation bounds, the uniform `δ`-perturbation `τ`-condition, and spectral
radius `< 1` for both the frozen LRSGA Jacobian and the frozen SGA Jacobian. -/
theorem exists_finTwo_spectralStability_witness :
    let f : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ := fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + w 0 * w 1
    let g : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ := fun w ↦ (w 1) ^ 2 - w 0 * w 1
    let wStar : EuclideanSpace ℝ (Fin (1 + 1)) := 0
    let μ : Matrix (Fin 1) (Fin (1 + 1)) ℝ := !![1, (4 / 5 : ℝ)]
    let ν : Matrix (Fin 1) (Fin (1 + 1)) ℝ := !![-(4 / 5 : ℝ), 2]
    let δ : ℝ := 1 / 5
    let τ : ℝ := 1 / 2
    ∃ (hS : (gameSymPart f g wStar).PosDef),
      IsCompetitiveNashEq Set.univ Set.univ f g 0 0 ∧
      ContDiffAt ℝ 2 f wStar ∧
      ContDiffAt ℝ 2 g wStar ∧
      gameGrad f g wStar = 0 ∧
      gameSymPart f g wStar * gameSkewPart f g wStar ≠
        gameSkewPart f g wStar * gameSymPart f g wStar ∧
      lrsgaSkewMatrix (blockRight μ) (blockLeft ν) ≠ gameSkewPart f g wStar ∧
      0 < δ ∧
      ‖μ - gradXJacobian f wStar‖ ≤ δ ∧
      ‖ν - gradYJacobian g wStar‖ ≤ δ ∧
      0 < τ ∧
      (let SStar := gameSymPart f g wStar
       let AStar := gameSkewPart f g wStar
       let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
       τ < 2 * lamMin / (‖SStar * AStar - AStar * SStar‖ + 2 * (‖SStar‖ + ‖AStar‖) * δ)) ∧
      (∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
        spectralRadius ℂ
          ((LinearMap.toMatrix
            (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis
            (fderiv ℝ (lrsgaFrozenMap f g (blockRight μ) (blockLeft ν) η τ) wStar :
              _ →ₗ[ℝ] _)).map Complex.ofReal) < 1) ∧
      (∃ ηBarSGA > 0, ∀ η : ℝ, 0 < η → η < ηBarSGA →
        spectralRadius ℂ
          ((LinearMap.toMatrix
            (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis
            (fderiv ℝ (sgaFrozenMap f g wStar η τ) wStar :
              _ →ₗ[ℝ] _)).map Complex.ofReal) < 1) := by
  intro f g wStar μ ν δ τ
  let π : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) i |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap
  have hπ_apply : ∀ (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)), π i w = w i := fun _ _ ↦ rfl
  let D2f : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (π 0 + π 1).smulRight (π 0) + (π 0).smulRight (π 1)
  let D2g : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (-π 1).smulRight (π 0) + ((2 : ℝ) • π 1 - π 0).smulRight (π 1)
  have hf_eq : f = fun w ↦ (1 / 2 : ℝ) * (π 0 w * π 0 w) + π 0 w * π 1 w := by
    ext w
    simp [f, hπ_apply]
    ring
  have hg_eq : g = fun w ↦ π 1 w * π 1 w - π 0 w * π 1 w := by
    ext w
    simp [g, hπ_apply]
    ring
  have hf_cd : ContDiffAt ℝ 2 f wStar := by
    rw [hf_eq]
    exact (((((π 0).contDiff.mul (π 0).contDiff).const_smul (1 / 2 : ℝ)).add
      ((π 0).contDiff.mul (π 1).contDiff))).contDiffAt
  have hg_cd : ContDiffAt ℝ 2 g wStar := by
    rw [hg_eq]
    exact (((π 1).contDiff.mul (π 1).contDiff).sub
      ((π 0).contDiff.mul (π 1).contDiff)).contDiffAt
  have hf_fderiv : fderiv ℝ f = D2f := by
    funext w
    have h0 := (π 0).hasFDerivAt (x := w)
    have h1 := (π 1).hasFDerivAt (x := w)
    have hsum : HasFDerivAt (fun w' ↦ (1 / 2 : ℝ) * (π 0 w' * π 0 w') + π 0 w' * π 1 w')
        ((1 / 2 : ℝ) • (π 0 w • π 0 + π 0 w • π 0) + (π 0 w • π 1 + π 1 w • π 0)) w :=
      ((h0.mul h0).const_smul (1 / 2 : ℝ)).add (h0.mul h1)
    have hL : ((1 / 2 : ℝ) • (π 0 w • π 0 + π 0 w • π 0) + (π 0 w • π 1 + π 1 w • π 0)) =
        D2f w := by
      ext v
      simp [D2f, hπ_apply]
      ring
    rw [← hf_eq, hL] at hsum
    exact hsum.fderiv
  have hg_fderiv : fderiv ℝ g = D2g := by
    funext w
    have h0 := (π 0).hasFDerivAt (x := w)
    have h1 := (π 1).hasFDerivAt (x := w)
    have hsub : HasFDerivAt (fun w' ↦ π 1 w' * π 1 w' - π 0 w' * π 1 w')
        ((π 1 w • π 1 + π 1 w • π 1) - (π 0 w • π 1 + π 1 w • π 0)) w :=
      (h1.mul h1).sub (h0.mul h1)
    have hL : ((π 1 w • π 1 + π 1 w • π 1) - (π 0 w • π 1 + π 1 w • π 0)) = D2g w := by
      ext v
      simp [D2g, hπ_apply]
      ring
    rw [← hg_eq, hL] at hsub
    exact hsub.fderiv
  have hf_fderiv2 : fderiv ℝ (fderiv ℝ f) wStar = D2f := by
    rw [hf_fderiv]
    exact D2f.hasFDerivAt.fderiv
  have hg_fderiv2 : fderiv ℝ (fderiv ℝ g) wStar = D2g := by
    rw [hg_fderiv]
    exact D2g.hasFDerivAt.fderiv
  have hgradX : gradXJacobian f wStar = !![1, 1] := by
    ext i k
    fin_cases i
    fin_cases k <;>
      simp [gradXJacobian_apply, hf_fderiv2, D2f, hπ_apply, EuclideanSpace.basisFun_apply]
  have hgradY : gradYJacobian g wStar = !![-1, 2] := by
    ext i k
    fin_cases i
    fin_cases k <;>
      simp [gradYJacobian_apply, hg_fderiv2, D2g, hπ_apply, EuclideanSpace.basisFun_apply]
  have hHess : gameHessian f g wStar = !![1, 1; -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [hessianXX_apply, hf_fderiv2, D2f, hπ_apply, EuclideanSpace.basisFun_apply] using
        gameHessian_castAdd_castAdd hf_cd hg_cd 0 0
    · simpa [hessianXY_apply, hf_fderiv2, D2f, hπ_apply, EuclideanSpace.basisFun_apply] using
        gameHessian_castAdd_natAdd hf_cd hg_cd 0 0
    · simpa [hessianYX_apply, hg_fderiv2, D2g, hπ_apply, EuclideanSpace.basisFun_apply] using
        gameHessian_natAdd_castAdd hf_cd hg_cd 0 0
    · simpa [hessianYY_apply, hg_fderiv2, D2g, hπ_apply, EuclideanSpace.basisFun_apply] using
        gameHessian_natAdd_natAdd hf_cd hg_cd 0 0
  have hSymm_eq : gameSymPart f g wStar = !![1, 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gameSymPart_def, GameTheory.symPart_apply, hHess] <;> norm_num
  have hSkew_eq : gameSkewPart f g wStar = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gameSkewPart_def, GameTheory.skewPart_apply, hHess] <;> norm_num
  have hS_herm : (gameSymPart f g wStar).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hSymm_eq]
  have hS_eig_ray : ∀ v : Fin 2 → ℝ, 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (gameSymPart f g wStar *ᵥ v) := by
    intro v
    simp only [one_mul, dotProduct, Matrix.mulVec, hSymm_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (v 1)]
  have hS : (gameSymPart f g wStar).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
    have hdot_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdot_ne : x ⬝ᵥ x ≠ 0 := fun h0 ↦ hx (dotProduct_self_eq_zero.mp h0)
    have hdot_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hdot_nonneg hdot_ne.symm
    have hray := hS_eig_ray x
    simp only [star_trivial]
    linarith
  have hNE : IsCompetitiveNashEq Set.univ Set.univ f g 0 0 := by
    have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
    have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
    · simp only [f, h0, h1, joinVec_castAdd, joinVec_natAdd, PiLp.zero_apply]
      nlinarith [sq_nonneg (x 0)]
    · simp only [g, h0, h1, joinVec_castAdd, joinVec_natAdd, PiLp.zero_apply]
      nlinarith [sq_nonneg (y 0)]
  have hGrad0 : gameGrad f g wStar = 0 := by
    ext k
    fin_cases k
    · change partialX f wStar 0 = 0
      simp [partialX_def, hf_fderiv, D2f, hπ_apply, wStar]
    · change partialY g wStar 0 = 0
      simp [partialY_def, hg_fderiv, D2g, hπ_apply, wStar]
  have hSA_ne : gameSymPart f g wStar * gameSkewPart f g wStar ≠
      gameSkewPart f g wStar * gameSymPart f g wStar := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num [hSymm_eq, hSkew_eq, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hKA_ne : lrsgaSkewMatrix (blockRight μ) (blockLeft ν) ≠ gameSkewPart f g wStar := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    change lrsgaSkewMatrix (blockRight μ) (blockLeft ν) (Fin.castAdd 1 0) (Fin.natAdd 1 0) =
      gameSkewPart f g wStar 0 1 at h01
    rw [lrsgaSkewMatrix_castAdd_natAdd, blockRight_apply, blockLeft_apply, hSkew_eq] at h01
    norm_num [μ, ν] at h01
  have hμ_bound : ‖μ - gradXJacobian f wStar‖ ≤ δ := by
    refine l2_opNorm_finOneTwo_le (μ - gradXJacobian f wStar) (by norm_num [δ]) fun x y ↦ ?_
    simp only [Matrix.sub_apply, hgradX, μ, δ]
    norm_num
    nlinarith [sq_nonneg x]
  have hν_bound : ‖ν - gradYJacobian g wStar‖ ≤ δ := by
    refine l2_opNorm_finOneTwo_le (ν - gradYJacobian g wStar) (by norm_num [δ]) fun x y ↦ ?_
    simp only [Matrix.sub_apply, hgradY, ν, δ]
    norm_num
    nlinarith [sq_nonneg y]
  have hcomm_norm : ‖gameSymPart f g wStar * gameSkewPart f g wStar -
      gameSkewPart f g wStar * gameSymPart f g wStar‖ ≤ 1 := by
    refine l2_opNorm_finTwo_le _ zero_le_one fun x y ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hSymm_eq, hSkew_eq]
    norm_num
    linarith
  have hS_norm : ‖gameSymPart f g wStar‖ ≤ 2 := by
    refine l2_opNorm_finTwo_le _ (by norm_num) fun x y ↦ ?_
    simp only [hSymm_eq]
    norm_num
    nlinarith [sq_nonneg x]
  have hA_norm : ‖gameSkewPart f g wStar‖ ≤ 1 := by
    refine l2_opNorm_finTwo_le _ zero_le_one fun x y ↦ ?_
    simp only [hSkew_eq]
    norm_num
    linarith
  have hlam_ge : 1 ≤ Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues :=
    le_inf'_eigenvalues_of_dotProduct_le hS hS_eig_ray
  have hdenom_pos : 0 < ‖gameSymPart f g wStar * gameSkewPart f g wStar -
      gameSkewPart f g wStar * gameSymPart f g wStar‖ +
      2 * (‖gameSymPart f g wStar‖ + ‖gameSkewPart f g wStar‖) * δ :=
    GameTheory.skewPerturbBound_pos one_pos hS_eig_ray (by norm_num [δ])
  have hdenom_le : ‖gameSymPart f g wStar * gameSkewPart f g wStar -
      gameSkewPart f g wStar * gameSymPart f g wStar‖ +
      2 * (‖gameSymPart f g wStar‖ + ‖gameSkewPart f g wStar‖) * δ ≤ 11 / 5 := by
    rw [show δ = 1 / 5 from rfl]
    linarith
  have hτ_lt :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ < 2 * lamMin / (‖SStar * AStar - AStar * SStar‖ + 2 * (‖SStar‖ + ‖AStar‖) * δ) := by
    intro SStar AStar lamMin
    have h2lam : (2 * 1 : ℝ) ≤ 2 * lamMin :=
      mul_le_mul_of_nonneg_left hlam_ge zero_le_two
    have h2lam_nonneg : (0 : ℝ) ≤ 2 * lamMin := by linarith
    have hfrac : (2 * 1 : ℝ) / (11 / 5) ≤
        2 * lamMin / (‖SStar * AStar - AStar * SStar‖ + 2 * (‖SStar‖ + ‖AStar‖) * δ) :=
      div_le_div₀ h2lam_nonneg h2lam hdenom_pos hdenom_le
    have hτ_num : τ < (2 * 1 : ℝ) / (11 / 5) := by norm_num [τ]
    exact hτ_num.trans_le hfrac
  have hLRSGA := spectralRadius_fderiv_lrsgaFrozenMap_lt_one_of_block_bound
    hf_cd hg_cd hS (by norm_num [δ]) hμ_bound hν_bound (by norm_num [τ]) hτ_lt
  have hτ_sga :
      let SStar := gameSymPart f g wStar
      let AStar := gameSkewPart f g wStar
      let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
      τ * ‖SStar * AStar - AStar * SStar‖ < 2 * lamMin := by
    intro SStar AStar lamMin
    have h2lam : (2 * 1 : ℝ) ≤ 2 * lamMin :=
      mul_le_mul_of_nonneg_left hlam_ge zero_le_two
    calc
      τ * ‖SStar * AStar - AStar * SStar‖
        ≤ (1 / 2 : ℝ) * 1 := by
          rw [show τ = 1 / 2 from rfl]
          exact mul_le_mul_of_nonneg_left hcomm_norm (by positivity)
      _ < 2 * 1 := by norm_num
      _ ≤ 2 * lamMin := h2lam
  have hSGA := spectralRadius_fderiv_sgaFrozenMap_lt_one
    hf_cd hg_cd hS (by norm_num [τ]) hτ_sga
  exact ⟨hS, hNE, hf_cd, hg_cd, hGrad0, hSA_ne, hKA_ne, by norm_num [δ],
    hμ_bound, hν_bound, by norm_num [τ], hτ_lt, hLRSGA, hSGA⟩

end ConcreteWitness

end Papers.arxiv_2510_26983
