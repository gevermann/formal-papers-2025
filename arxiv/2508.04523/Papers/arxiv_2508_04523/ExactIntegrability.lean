module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Completely Integrable Gradient System on the bivariate beta
   statistical manifold", arXiv:2508.04523, https://arxiv.org/abs/2508.04523v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_04523/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2508_04523.ExactRiemannian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Gradient-Flow Linearization, Poisson Bivector Structure, and 4D Complete Integrability

This module formalizes the Poisson-geometric and dynamical integrability results of Sections 2
and 3.2 (Theorem 1) of Mama Assandje, Dongho, and Bouetou Bouetou, *Completely Integrable Gradient
System on the bivariate beta statistical manifold* (`arXiv:2508.04523`), under standard Lean
axioms:

1. **4D canonical Poisson bivector structure (`Manuscript.tex:262-293, 526-557`, eqs. `sh`,
   `e15`)**: skew-symmetry `poissonTensor4ᵀ = -poissonTensor4`, agreement of
   `poissonTensor4Bracket` with `TauCeti.stdSymplecticForm.poissonBracket` on Fréchet-differentiable
   functions, skew-symmetry of `poissonTensor4Bracket`, and the Jacobi identity (`[Π, Π] = 0`) for
   `C²` functions via symmetry of second Fréchet derivatives.
2. **Componentwise exact gradient flow and dual-coordinate linearization (Theorem 1, eqs. `e9`,
   `e11`)**: explicit component expansions `exactGradField_zero`, `exactGradField_one`,
   `exactGradField_two`, the linear ODE `dη/dt = -η` (`exactDualCoord_hasDerivAt_of_gradFlow`),
   and exact exponential decay `η(t) = e^{-(t - t₀)} η(t₀)` along convex time intervals.
3. **4D canonical Hamiltonian embedding and Liouville–Arnol'd complete integrability (Theorem 1,
   eqs. `e13`, `e15`, `e16`)**: Fréchet derivatives of `firstIntegral₁`, `firstIntegral₂`, and
   `canonicalHamiltonian`, explicit Hamiltonian vector field `X_H(P, Q) = (P, -Q)`, Poisson-tensor
   matrix form eq. (`e15`), involution `{H₁, H₂} = 0`, linear independence of `dH₁` and `dH₂`,
   invariance of the 3D hypersurface `Q₁ P'₁ = 1`, complete integrability of the lifted exact
   gradient flow (`exact_gradFlow_canonical_hamiltonian`), and an explicit non-vacuity witness at
   `(1, 2, 3)`.
-/

public section

namespace Papers.arxiv_2508_04523

open MeasureTheory Real
open scoped Matrix InnerProductSpace

/-! ### 4D Canonical Poisson Bivector and Bracket Identities (Sections 2 & 3.2) -/

private noncomputable def coordVecPQ (i : Fin 4) : PhaseSpace4 :=
  match i with
  | 0 => (WithLp.toLp 2 ![(1 : ℝ), 0], 0)
  | 1 => (0, WithLp.toLp 2 ![(1 : ℝ), 0])
  | 2 => (WithLp.toLp 2 ![(0 : ℝ), 1], 0)
  | 3 => (0, WithLp.toLp 2 ![(0 : ℝ), 1])

private theorem partialCoordPQ_eq_fderiv (F : PhaseSpace4 → ℝ) (z : PhaseSpace4) (i : Fin 4) :
    partialCoordPQ F z i = fderiv ℝ F z (coordVecPQ i) := by
  fin_cases i <;> simp [partialCoordPQ_def, coordVecPQ]

private theorem poissonTensor4Bracket_eq_four_terms (F G : PhaseSpace4 → ℝ) (z : PhaseSpace4) :
    poissonTensor4Bracket F G z =
      partialCoordPQ F z 0 * partialCoordPQ G z 1 -
        partialCoordPQ F z 1 * partialCoordPQ G z 0 +
        partialCoordPQ F z 2 * partialCoordPQ G z 3 -
        partialCoordPQ F z 3 * partialCoordPQ G z 2 := by
  rw [poissonTensor4Bracket_def]
  simp only [Fin.sum_univ_four, poissonTensor4_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Skew-symmetry `Πᵀ = -Π` of the 4×4 canonical Poisson tensor `poissonTensor4`. -/
theorem poissonTensor4_transpose : poissonTensor4ᵀ = -poissonTensor4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [poissonTensor4_def]

/-- Agreement of the coordinate Poisson bivector bracket `poissonTensor4Bracket` with the
intrinsic symplectic Poisson bracket of `TauCeti.stdSymplecticForm` on `PhaseSpace4`. -/
theorem poissonTensor4Bracket_eq_stdSymplecticForm {F G : PhaseSpace4 → ℝ} {z : PhaseSpace4}
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hF : HasFDerivAt F ((innerSL ℝ a).coprod (innerSL ℝ b)) z)
    (hG : HasFDerivAt G ((innerSL ℝ c).coprod (innerSL ℝ d)) z) :
    poissonTensor4Bracket F G z =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket F G z := by
  rw [poissonTensor4Bracket_eq_four_terms, TauCeti.stdSymplecticForm_poissonBracket hF hG]
  simp [partialCoordPQ_def, hF.fderiv, hG.fderiv, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Skew-symmetry `{F, G}_Π = -{G, F}_Π` of `poissonTensor4Bracket` for arbitrary functions. -/
theorem poissonTensor4Bracket_skew (F G : PhaseSpace4 → ℝ) (z : PhaseSpace4) :
    poissonTensor4Bracket F G z = -poissonTensor4Bracket G F z := by
  rw [poissonTensor4Bracket_eq_four_terms, poissonTensor4Bracket_eq_four_terms]
  ring

private noncomputable def sndFDerivCoord (G : PhaseSpace4 → ℝ) (z : PhaseSpace4)
    (i j : Fin 4) : ℝ :=
  fderiv ℝ (fderiv ℝ G) z (coordVecPQ i) (coordVecPQ j)

private theorem sndFDerivCoord_symm {G : PhaseSpace4 → ℝ} (hG : ContDiff ℝ 2 G)
    (z : PhaseSpace4) (i j : Fin 4) :
    sndFDerivCoord G z i j = sndFDerivCoord G z j i :=
  (hG.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (coordVecPQ i) (coordVecPQ j)

private theorem hasFDerivAt_partialCoordPQ {G : PhaseSpace4 → ℝ} (hG : ContDiff ℝ 2 G)
    (z : PhaseSpace4) (j : Fin 4) :
    HasFDerivAt (fun w ↦ partialCoordPQ G w j)
      ((ContinuousLinearMap.apply ℝ ℝ (coordVecPQ j)).comp (fderiv ℝ (fderiv ℝ G) z)) z := by
  have hdf : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z :=
    (((hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z).hasFDerivAt
  have happ : HasFDerivAt (fun w ↦ fderiv ℝ G w (coordVecPQ j))
      ((ContinuousLinearMap.apply ℝ ℝ (coordVecPQ j)).comp (fderiv ℝ (fderiv ℝ G) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (coordVecPQ j)).hasFDerivAt.comp z hdf
  refine happ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  exact partialCoordPQ_eq_fderiv G w j

private theorem partialCoordPQ_poissonTensor4Bracket {G H : PhaseSpace4 → ℝ}
    (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H) (z : PhaseSpace4) (i : Fin 4) :
    partialCoordPQ (poissonTensor4Bracket G H) z i =
      (sndFDerivCoord G z i 0 * partialCoordPQ H z 1 +
          partialCoordPQ G z 0 * sndFDerivCoord H z i 1) -
        (sndFDerivCoord G z i 1 * partialCoordPQ H z 0 +
          partialCoordPQ G z 1 * sndFDerivCoord H z i 0) +
        (sndFDerivCoord G z i 2 * partialCoordPQ H z 3 +
          partialCoordPQ G z 2 * sndFDerivCoord H z i 3) -
        (sndFDerivCoord G z i 3 * partialCoordPQ H z 2 +
          partialCoordPQ G z 3 * sndFDerivCoord H z i 2) := by
  have hm01 := (hasFDerivAt_partialCoordPQ hG z 0).mul (hasFDerivAt_partialCoordPQ hH z 1)
  have hm10 := (hasFDerivAt_partialCoordPQ hG z 1).mul (hasFDerivAt_partialCoordPQ hH z 0)
  have hm23 := (hasFDerivAt_partialCoordPQ hG z 2).mul (hasFDerivAt_partialCoordPQ hH z 3)
  have hm32 := (hasFDerivAt_partialCoordPQ hG z 3).mul (hasFDerivAt_partialCoordPQ hH z 2)
  have hcomb := ((hm01.sub hm10).add hm23).sub hm32
  have hfd : HasFDerivAt (poissonTensor4Bracket G H) _ z :=
    hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [poissonTensor4Bracket_eq_four_terms])
  rw [partialCoordPQ_eq_fderiv, hfd.fderiv]
  simp [sndFDerivCoord]
  ring

/-- Jacobi identity `{F, {G, H}_Π}_Π + {G, {H, F}_Π}_Π + {H, {F, G}_Π}_Π = 0` (`[Π, Π] = 0`,
`Manuscript.tex:268-276`) for `C²` functions on `PhaseSpace4`. -/
theorem poissonTensor4Bracket_jacobi {F G H : PhaseSpace4 → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H) (z : PhaseSpace4) :
    poissonTensor4Bracket F (poissonTensor4Bracket G H) z +
      poissonTensor4Bracket G (poissonTensor4Bracket H F) z +
      poissonTensor4Bracket H (poissonTensor4Bracket F G) z = 0 := by
  rw [poissonTensor4Bracket_eq_four_terms F (poissonTensor4Bracket G H) z,
    poissonTensor4Bracket_eq_four_terms G (poissonTensor4Bracket H F) z,
    poissonTensor4Bracket_eq_four_terms H (poissonTensor4Bracket F G) z]
  simp only [partialCoordPQ_poissonTensor4Bracket hG hH z,
    partialCoordPQ_poissonTensor4Bracket hH hF z,
    partialCoordPQ_poissonTensor4Bracket hF hG z]
  rw [sndFDerivCoord_symm hF z 1 0, sndFDerivCoord_symm hF z 2 0,
    sndFDerivCoord_symm hF z 2 1, sndFDerivCoord_symm hF z 3 0,
    sndFDerivCoord_symm hF z 3 1, sndFDerivCoord_symm hF z 3 2,
    sndFDerivCoord_symm hG z 1 0, sndFDerivCoord_symm hG z 2 0,
    sndFDerivCoord_symm hG z 2 1, sndFDerivCoord_symm hG z 3 0,
    sndFDerivCoord_symm hG z 3 1, sndFDerivCoord_symm hG z 3 2,
    sndFDerivCoord_symm hH z 1 0, sndFDerivCoord_symm hH z 2 0,
    sndFDerivCoord_symm hH z 2 1, sndFDerivCoord_symm hH z 3 0,
    sndFDerivCoord_symm hH z 3 1, sndFDerivCoord_symm hH z 3 2]
  ring

/-! ### Componentwise Gradient System (eq. `e9`), Linearization, and Exponential Decay -/

/-- First component `ȧ` of the exact gradient vector field `-G(a, b, c)⁻¹ η` (eq. `e9`). -/
theorem exactGradField_zero (a b c : ℝ) :
    exactGradField a b c 0 =
      -(exactFisherInv a b c 0 0 * exactDualCoord a b c 0 +
        exactFisherInv a b c 0 1 * exactDualCoord a b c 1 +
        exactFisherInv a b c 0 2 * exactDualCoord a b c 2) := by
  simp [exactGradField_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Second component `ḃ` of the exact gradient vector field `-G(a, b, c)⁻¹ η` (eq. `e9`). -/
theorem exactGradField_one (a b c : ℝ) :
    exactGradField a b c 1 =
      -(exactFisherInv a b c 1 0 * exactDualCoord a b c 0 +
        exactFisherInv a b c 1 1 * exactDualCoord a b c 1 +
        exactFisherInv a b c 1 2 * exactDualCoord a b c 2) := by
  simp [exactGradField_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Third component `ċ` of the exact gradient vector field `-G(a, b, c)⁻¹ η` (eq. `e9`). -/
theorem exactGradField_two (a b c : ℝ) :
    exactGradField a b c 2 =
      -(exactFisherInv a b c 2 0 * exactDualCoord a b c 0 +
        exactFisherInv a b c 2 1 * exactDualCoord a b c 1 +
        exactFisherInv a b c 2 2 * exactDualCoord a b c 2) := by
  simp [exactGradField_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Theorem 1 (linearization, eq. `e11`): along any trajectory of `exactGradField` in
`paramDomain`, the exact dual coordinates satisfy the linear ODE `dη/dt = -η`. -/
theorem exactDualCoord_hasDerivAt_of_gradFlow {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ paramDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (exactGradField (θ t 0) (θ t 1) (θ t 2) i) t) :
    ∀ i, HasDerivAt (fun s ↦ exactDualCoord (θ s 0) (θ s 1) (θ s 2) i)
      (-(exactDualCoord (θ t 0) (θ t 1) (θ t 2) i)) t := by
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  set a := θ t 0; set b := θ t 1; set c := θ t 2; set v := exactGradField a b c
  have hds := (hasDerivAt_digamma_of_pos (show 0 < a + b + c by linarith)).comp t
    (((hflow 0).add (hflow 1)).add (hflow 2))
  have hGv : exactFisherMatrix a b c *ᵥ v = -(exactDualCoord a b c) := by
    rw [show v = -(exactFisherInv a b c *ᵥ exactDualCoord a b c) from exactGradField_def a b c,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, exactFisherMatrix_mul_inv h0 h1 h2,
      Matrix.one_mulVec]
  intro i
  have hpos : 0 < θ t i := by fin_cases i <;> assumption
  have hdi := (hasDerivAt_digamma_of_pos hpos).comp t (hflow i)
  have heq : (fun s ↦ exactDualCoord (θ s 0) (θ s 1) (θ s 2) i) =
      fun s ↦ digamma (θ s i) - digamma (θ s 0 + θ s 1 + θ s 2) := by
    ext s; fin_cases i <;> simp [exactDualCoord_zero, exactDualCoord_one, exactDualCoord_two]
  rw [heq]
  have hval : polygamma 1 (θ t i) * v i - polygamma 1 (a + b + c) * (v 0 + v 1 + v 2) =
      -(exactDualCoord a b c i) := by
    have hrow := congr_fun hGv i; rw [Pi.neg_apply] at hrow; rw [← hrow]
    fin_cases i <;>
      simp [exactFisherMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, a, b, c] <;> ring
  rw [← hval]
  exact hdi.sub hds

/-- Along any solution of `exactGradField` in `paramDomain`, the exponentially rescaled dual
coordinates `s ↦ exp s * η_i(θ(s))` have zero derivative. -/
theorem hasDerivAt_exp_mul_exactDualCoord_of_gradFlow {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ paramDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (exactGradField (θ t 0) (θ t 1) (θ t 2) i) t)
    (i : Fin 3) :
    HasDerivAt (fun s ↦ Real.exp s * exactDualCoord (θ s 0) (θ s 1) (θ s 2) i) 0 t := by
  have hη := exactDualCoord_hasDerivAt_of_gradFlow hθ hflow i
  exact ((Real.hasDerivAt_exp t).mul hη).congr_deriv (by ring)

/-- Exact exponential decay `η(t) = exp (-(t - t₀)) * η(t₀)` along any trajectory of
`exactGradField` on a convex time interval `I`. -/
theorem exactDualCoord_eq_exp_neg_mul_of_gradFlowOn {θ : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hsol : ∀ u ∈ I, θ u ∈ paramDomain ∧
      ∀ i, HasDerivAt (fun s ↦ θ s i) (exactGradField (θ u 0) (θ u 1) (θ u 2) i) u)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (i : Fin 3) :
    exactDualCoord (θ t 0) (θ t 1) (θ t 2) i =
      Real.exp (-(t - t₀)) * exactDualCoord (θ t₀ 0) (θ t₀ 1) (θ t₀ 2) i := by
  let f : ℝ → ℝ := fun s ↦ Real.exp s * exactDualCoord (θ s 0) (θ s 1) (θ s 2) i
  have hfd : ∀ u ∈ I, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) I u := fun u hu ↦ by
    have h0 : ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 := by
      ext
      simp
    rw [← h0]
    exact (hasDerivAt_exp_mul_exactDualCoord_of_gradFlow (hsol u hu).1 (hsol u hu).2 i).hasFDerivAt
      |>.hasFDerivWithinAt
  have hle : ‖f t - f t₀‖ ≤ 0 * ‖t - t₀‖ :=
    hI.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul] at hle
  have hconst : f t = f t₀ := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hmul := congrArg (fun x ↦ Real.exp (-t) * x) hconst
  dsimp only [f] at hmul
  calc
    exactDualCoord (θ t 0) (θ t 1) (θ t 2) i
      = (Real.exp (-t) * Real.exp t) * exactDualCoord (θ t 0) (θ t 1) (θ t 2) i := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-t) * (Real.exp t * exactDualCoord (θ t 0) (θ t 1) (θ t 2) i) := by ring
    _ = Real.exp (-t) * (Real.exp t₀ * exactDualCoord (θ t₀ 0) (θ t₀ 1) (θ t₀ 2) i) := hmul
    _ = (Real.exp (-t) * Real.exp t₀) * exactDualCoord (θ t₀ 0) (θ t₀ 1) (θ t₀ 2) i := by ring
    _ = Real.exp (-(t - t₀)) * exactDualCoord (θ t₀ 0) (θ t₀ 1) (θ t₀ 2) i := by
        rw [← Real.exp_add]
        ring_nf

/-- Specialization of exponential decay from initial time `0`: `η(t) = exp (-t) * η(0)`. -/
theorem exactDualCoord_eq_exp_neg_mul_zero_of_gradFlowOn {θ : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hsol : ∀ u ∈ I, θ u ∈ paramDomain ∧
      ∀ i, HasDerivAt (fun s ↦ θ s i) (exactGradField (θ u 0) (θ u 1) (θ u 2) i) u)
    {t : ℝ} (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I) (i : Fin 3) :
    exactDualCoord (θ t 0) (θ t 1) (θ t 2) i =
      Real.exp (-t) * exactDualCoord (θ 0 0) (θ 0 1) (θ 0 2) i := by
  simpa using exactDualCoord_eq_exp_neg_mul_of_gradFlowOn hI hsol h0 ht i

/-! ### 4D Canonical Hamiltonian Embedding and Complete Integrability (Theorem 1) -/

/-- Fréchet derivative of `firstIntegral₁ (P, Q) = P₁ Q₁` in `innerSL.coprod` form. -/
theorem hasFDerivAt_firstIntegral₁ (z : PhaseSpace4) :
    HasFDerivAt firstIntegral₁
      ((innerSL ℝ (WithLp.toLp 2 ![z.2 0, (0 : ℝ)])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![z.1 0, (0 : ℝ)]))) z := by
  have h1 : HasFDerivAt (fun w : PhaseSpace4 ↦ w.1 0)
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) z :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt
  have h2 : HasFDerivAt (fun w : PhaseSpace4 ↦ w.2 0)
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) z :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt
  have hm := h1.mul h2
  rw [show ((fun w : PhaseSpace4 ↦ w.1 0) * fun w ↦ w.2 0) = firstIntegral₁ from
    funext fun w ↦ (firstIntegral₁_def w).symm] at hm
  convert hm using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Fréchet derivative of `firstIntegral₂ (P, Q) = P'₁ Q'₁` in `innerSL.coprod` form. -/
theorem hasFDerivAt_firstIntegral₂ (z : PhaseSpace4) :
    HasFDerivAt firstIntegral₂
      ((innerSL ℝ (WithLp.toLp 2 ![(0 : ℝ), z.2 1])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![(0 : ℝ), z.1 1]))) z := by
  have h1 : HasFDerivAt (fun w : PhaseSpace4 ↦ w.1 1)
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) z :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt
  have h2 : HasFDerivAt (fun w : PhaseSpace4 ↦ w.2 1)
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) z :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt
  have hm := h1.mul h2
  rw [show ((fun w : PhaseSpace4 ↦ w.1 1) * fun w ↦ w.2 1) = firstIntegral₂ from
    funext fun w ↦ (firstIntegral₂_def w).symm] at hm
  convert hm using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Fréchet derivative of `canonicalHamiltonian (P, Q) = P₁ Q₁ + P'₁ Q'₁`. -/
theorem hasFDerivAt_canonicalHamiltonian (z : PhaseSpace4) :
    HasFDerivAt canonicalHamiltonian
      ((innerSL ℝ z.2).coprod (innerSL ℝ z.1)) z := by
  have hadd := (hasFDerivAt_firstIntegral₁ z).add (hasFDerivAt_firstIntegral₂ z)
  rw [show firstIntegral₁ + firstIntegral₂ = canonicalHamiltonian from
    funext fun w ↦ (canonicalHamiltonian_def w).symm] at hadd
  convert hadd using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- The Hamiltonian vector field of `canonicalHamiltonian` under `TauCeti.stdSymplecticForm` is
`X_H(P, Q) = (P, -Q)`. -/
theorem hamiltonianVectorField_canonicalHamiltonian (z : PhaseSpace4) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      canonicalHamiltonian z = (z.1, -z.2) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_canonicalHamiltonian z)

/-- Matrix form (eqs. `e15` / `e27`) of Hamilton's equations using `poissonTensor4`. -/
theorem toPQVec_hamiltonianVectorField_eq_poissonTensor4 (z : PhaseSpace4) :
    toPQVec ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      canonicalHamiltonian z) =
      poissonTensor4 *ᵥ ![z.2 0, z.1 0, z.2 1, z.1 1] := by
  rw [hamiltonianVectorField_canonicalHamiltonian]
  ext i
  fin_cases i <;> simp [poissonTensor4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The two first integrals `H₁ = P₁ Q₁` and `H₂ = P'₁ Q'₁` are in involution (`{H₁, H₂} = 0`). -/
theorem poissonBracket_firstIntegral₁_firstIntegral₂ (z : PhaseSpace4) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      firstIntegral₁ firstIntegral₂ z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_firstIntegral₁ z) (hasFDerivAt_firstIntegral₂ z)]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- `{H, H₁} = 0`: `firstIntegral₁` Poisson-commutes with `canonicalHamiltonian`. -/
theorem poissonBracket_canonicalHamiltonian_firstIntegral₁ (z : PhaseSpace4) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      canonicalHamiltonian firstIntegral₁ z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_canonicalHamiltonian z) (hasFDerivAt_firstIntegral₁ z)]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- `{H, H₂} = 0`: `firstIntegral₂` Poisson-commutes with `canonicalHamiltonian`. -/
theorem poissonBracket_canonicalHamiltonian_firstIntegral₂ (z : PhaseSpace4) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      canonicalHamiltonian firstIntegral₂ z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_canonicalHamiltonian z) (hasFDerivAt_firstIntegral₂ z)]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- `{H, H} = 0`: self-Poisson bracket of `canonicalHamiltonian`. -/
theorem poissonBracket_canonicalHamiltonian_self (z : PhaseSpace4) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      canonicalHamiltonian canonicalHamiltonian z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_canonicalHamiltonian z) (hasFDerivAt_canonicalHamiltonian z)]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Linear independence of the differentials `dH₁(z)` and `dH₂(z)` whenever neither canonical
pair `(P₁, Q₁)` nor `(P'₁, Q'₁)` vanishes. -/
theorem linearIndependent_fderiv_firstIntegrals {z : PhaseSpace4}
    (h1 : z.1 0 ≠ 0 ∨ z.2 0 ≠ 0) (h2 : z.1 1 ≠ 0 ∨ z.2 1 ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ firstIntegral₁ z, fderiv ℝ firstIntegral₂ z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hf1 := (hasFDerivAt_firstIntegral₁ z).fderiv
  have hf2 := (hasFDerivAt_firstIntegral₂ z).fderiv
  have heval : ∀ v : PhaseSpace4,
      c 0 * (z.2 0 * v.1 0 + z.1 0 * v.2 0) + c 1 * (z.2 1 * v.1 1 + z.1 1 * v.2 1) = 0 := by
    intro v
    have hv := congr_arg (fun L : PhaseSpace4 →L[ℝ] ℝ ↦ L v) hc
    simp [Fin.sum_univ_two, hf1, hf2, PiLp.inner_apply] at hv
    linarith
  have hc0 : c 0 = 0 := by
    rcases h1 with h1a | h1b
    · have h := heval (0, WithLp.toLp 2 ![(1 : ℝ), 0])
      simp only [PiLp.zero_apply, mul_zero, zero_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right h1a
    · have h := heval (WithLp.toLp 2 ![(1 : ℝ), 0], 0)
      simp only [PiLp.zero_apply, mul_zero, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one] at h
      exact (mul_eq_zero.mp h).resolve_right h1b
  have hc1 : c 1 = 0 := by
    rcases h2 with h2a | h2b
    · have h := heval (0, WithLp.toLp 2 ![(0 : ℝ), 1])
      simp only [PiLp.zero_apply, mul_zero, zero_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right h2a
    · have h := heval (WithLp.toLp 2 ![(0 : ℝ), 1], 0)
      simp only [PiLp.zero_apply, mul_zero, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right h2b
  intro i; fin_cases i <;> assumption

/-- The canonical lift `η ↦ ((1/η₁, 1/η₂), (η₂, η₃))` lies on the invariant hypersurface
`Q₁ P'₁ = 1` whenever `η₂ ≠ 0`. -/
theorem canonicalLift_invariant_constraint {η : Fin 3 → ℝ} (h1 : η 1 ≠ 0) :
    (canonicalLift η).2 0 * (canonicalLift η).1 1 = 1 := by
  simp [mul_inv_cancel₀ h1]

/-- The canonical Hamiltonian pulled back along `canonicalLift ∘ exactDualCoord` equals
`exactHamiltonian`. -/
theorem canonicalHamiltonian_canonicalLift_exactDualCoord (a b c : ℝ) :
    canonicalHamiltonian (canonicalLift (exactDualCoord a b c)) = exactHamiltonian a b c := by
  rw [canonicalHamiltonian_def, firstIntegral₁_def, firstIntegral₂_def, exactHamiltonian_def]
  simp [div_eq_inv_mul]

/-- Theorem 1 (4D canonical Hamiltonian embedding and Liouville–Arnol'd complete integrability):
along any trajectory of `exactGradField` at `t` with `θ t ∈ paramDomain`, the lifted curve
`z(s) = canonicalLift (exactDualCoord (θ s 0) (θ s 1) (θ s 2))` solves Hamilton's equations for
`canonicalHamiltonian` under `TauCeti.stdSymplecticForm` and in Poisson-tensor matrix form
eq. (`e15`), preserves the hypersurface `Q₁ P'₁ = 1`, conserves `firstIntegral₁`,
`firstIntegral₂`, and `exactHamiltonian` (`dH/dt = 0`), and exhibits `{H₁, H₂} = 0` with
linearly independent differentials `dH₁` and `dH₂`. -/
theorem exact_gradFlow_canonical_hamiltonian {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ paramDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (exactGradField (θ t 0) (θ t 1) (θ t 2) i) t) :
    let z : ℝ → PhaseSpace4 := fun s ↦ canonicalLift (exactDualCoord (θ s 0) (θ s 1) (θ s 2))
    let XH : PhaseSpace4 :=
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        canonicalHamiltonian (z t)
    HasDerivAt z XH t ∧
    toPQVec XH = poissonTensor4 *ᵥ ![(z t).2 0, (z t).1 0, (z t).2 1, (z t).1 1] ∧
    ((z t).2 0 * (z t).1 1 = 1 ∧ HasDerivAt (fun s ↦ (z s).2 0 * (z s).1 1) 0 t) ∧
    (HasDerivAt (fun s ↦ firstIntegral₁ (z s)) 0 t ∧
      HasDerivAt (fun s ↦ firstIntegral₂ (z s)) 0 t ∧
      HasDerivAt (fun s ↦ exactHamiltonian (θ s 0) (θ s 1) (θ s 2)) 0 t) ∧
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      firstIntegral₁ firstIntegral₂ (z t) = 0 ∧
    LinearIndependent ℝ ![fderiv ℝ firstIntegral₁ (z t), fderiv ℝ firstIntegral₂ (z t)] := by
  intro z XH
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  have hη := exactDualCoord_hasDerivAt_of_gradFlow hθ hflow
  have hne0 := (exactDualCoord_neg h0 h1 h2 0).ne
  have hne1 := (exactDualCoord_neg h0 h1 h2 1).ne
  have hinv0 : HasDerivAt (fun s ↦ (exactDualCoord (θ s 0) (θ s 1) (θ s 2) 0)⁻¹)
      (exactDualCoord (θ t 0) (θ t 1) (θ t 2) 0)⁻¹ t := by
    convert (hη 0).inv hne0 using 1; field_simp [hne0]
  have hinv1 : HasDerivAt (fun s ↦ (exactDualCoord (θ s 0) (θ s 1) (θ s 2) 1)⁻¹)
      (exactDualCoord (θ t 0) (θ t 1) (θ t 2) 1)⁻¹ t := by
    convert (hη 1).inv hne1 using 1; field_simp [hne1]
  have hfst : HasDerivAt (fun s ↦ (z s).1) (z t).1 t := by
    have hpi : HasDerivAt
        (fun s ↦ ![(exactDualCoord (θ s 0) (θ s 1) (θ s 2) 0)⁻¹,
          (exactDualCoord (θ s 0) (θ s 1) (θ s 2) 1)⁻¹])
        ![(exactDualCoord (θ t 0) (θ t 1) (θ t 2) 0)⁻¹,
          (exactDualCoord (θ t 0) (θ t 1) (θ t 2) 1)⁻¹] t := by
      rw [hasDerivAt_pi]; intro j; fin_cases j <;> [exact hinv0; exact hinv1]
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
    have hcl := e.hasFDerivAt.comp_hasDerivAt t hpi
    simpa [z, e, canonicalLift_def, Function.comp_def] using hcl
  have hsnd : HasDerivAt (fun s ↦ (z s).2) (-(z t).2) t := by
    have hpi : HasDerivAt
        (fun s ↦ ![exactDualCoord (θ s 0) (θ s 1) (θ s 2) 1,
          exactDualCoord (θ s 0) (θ s 1) (θ s 2) 2])
        ![-(exactDualCoord (θ t 0) (θ t 1) (θ t 2) 1),
          -(exactDualCoord (θ t 0) (θ t 1) (θ t 2) 2)] t := by
      rw [hasDerivAt_pi]; intro j; fin_cases j <;> [exact hη 1; exact hη 2]
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
    have hcl := e.hasFDerivAt.comp_hasDerivAt t hpi
    convert hcl using 1
    · ext s; simp [z, e, canonicalLift_def]
    · ext j; fin_cases j <;> simp [z, e, canonicalLift_def]
  have hlift : HasDerivAt z XH t := by
    dsimp only [XH]
    rw [hamiltonianVectorField_canonicalHamiltonian]
    exact hfst.prodMk hsnd
  have hconstr_deriv : HasDerivAt (fun s ↦ (z s).2 0 * (z s).1 1) 0 t := by
    have hmul := (hη 1).mul hinv1
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (by ring)
    simp [z]
  have hH1 : HasDerivAt (fun s ↦ firstIntegral₁ (z s)) 0 t := by
    have hmul := hinv0.mul (hη 1)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (by ring)
    simp [z, firstIntegral₁_def]
  have hH2 : HasDerivAt (fun s ↦ firstIntegral₂ (z s)) 0 t := by
    have hmul := hinv1.mul (hη 2)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (by ring)
    simp [z, firstIntegral₂_def]
  have hHam : HasDerivAt (fun s ↦ exactHamiltonian (θ s 0) (θ s 1) (θ s 2)) 0 t := by
    rw [show (fun s ↦ exactHamiltonian (θ s 0) (θ s 1) (θ s 2)) =
        canonicalHamiltonian ∘ z from
          funext fun s ↦ (canonicalHamiltonian_canonicalLift_exactDualCoord _ _ _).symm]
    have hdH := (hasFDerivAt_canonicalHamiltonian (z t)).comp_hasDerivAt t hlift
    have hzero : (((innerSL ℝ) (z t).2).coprod ((innerSL ℝ) (z t).1)) XH = 0 := by
      dsimp only [XH]
      rw [hamiltonianVectorField_canonicalHamiltonian]
      simp [ContinuousLinearMap.coprod_apply, inner_neg_right, real_inner_comm]
    rwa [hzero] at hdH
  refine ⟨hlift, toPQVec_hamiltonianVectorField_eq_poissonTensor4 (z t),
    ⟨canonicalLift_invariant_constraint hne1, hconstr_deriv⟩, ⟨hH1, hH2, hHam⟩,
    poissonBracket_firstIntegral₁_firstIntegral₂ (z t), ?_⟩
  exact linearIndependent_fderiv_firstIntegrals
    (Or.inl (by simpa [z] using inv_ne_zero hne0))
    (Or.inl (by simpa [z] using inv_ne_zero hne1))

/-! ### Joint Non-Vacuity Witness on `(0, ∞)³` -/

/-- Non-vacuity witness at `(a, b, c) = (1, 2, 3) ∈ paramDomain`: positivity, strict positive
definiteness of `exactFisherMatrix`, strict negativity of `exactDualCoord`, linear independence of
`dH₁` and `dH₂`, and the invariant constraint `Q₁ P'₁ = 1` hold jointly. -/
theorem nonvacuity_witness_123 :
    (![(1 : ℝ), 2, 3] ∈ paramDomain) ∧
    (exactFisherMatrix 1 2 3).PosDef ∧
    (∀ i, exactDualCoord 1 2 3 i < 0) ∧
    LinearIndependent ℝ
      ![fderiv ℝ firstIntegral₁ (canonicalLift (exactDualCoord 1 2 3)),
        fderiv ℝ firstIntegral₂ (canonicalLift (exactDualCoord 1 2 3))] ∧
    (canonicalLift (exactDualCoord 1 2 3)).2 0 *
      (canonicalLift (exactDualCoord 1 2 3)).1 1 = 1 := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hneg := exactDualCoord_neg h1 h2 h3
  refine ⟨mem_paramDomain_iff.mpr ⟨h1, h2, h3⟩, exactFisherMatrix_posDef h1 h2 h3, hneg, ?_, ?_⟩
  · exact linearIndependent_fderiv_firstIntegrals
      (Or.inr (by simpa using (hneg 1).ne)) (Or.inr (by simpa using (hneg 2).ne))
  · exact canonicalLift_invariant_constraint (hneg 1).ne

/-- Non-vacuity witness for `exact_gradFlow_canonical_hamiltonian` at `(a, b, c) = (1, 2, 3)`:
`exactGradField 1 2 3 ≠ 0` and an explicit curve `θ` passes through `![1, 2, 3]` with velocity
`exactGradField 1 2 3` at `t = 0`. -/
theorem exact_gradFlow_nonvacuity_witness :
    exactGradField 1 2 3 ≠ 0 ∧
    ∃ θ : ℝ → Fin 3 → ℝ,
      θ 0 = ![(1 : ℝ), 2, 3] ∧
      (∀ i, HasDerivAt (fun s ↦ θ s i) (exactGradField (θ 0 0) (θ 0 1) (θ 0 2) i) 0) := by
  have hgrad_ne : exactGradField 1 2 3 ≠ 0 := by
    intro hzero
    have hGv : exactFisherMatrix 1 2 3 *ᵥ exactGradField 1 2 3 = -(exactDualCoord 1 2 3) := by
      rw [exactGradField_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        exactFisherMatrix_mul_inv (by norm_num) (by norm_num) (by norm_num), Matrix.one_mulVec]
    rw [hzero, Matrix.mulVec_zero] at hGv
    have h0 := congr_fun hGv 0
    simp only [Pi.zero_apply, Pi.neg_apply] at h0
    have hneg0 : exactDualCoord 1 2 3 0 < 0 := nonvacuity_witness_123.2.2.1 0
    linarith
  refine ⟨hgrad_ne, ?_⟩
  let θ : ℝ → Fin 3 → ℝ := fun s ↦ ![(1 : ℝ), 2, 3] + s • exactGradField 1 2 3
  have hθ0 : θ 0 = ![(1 : ℝ), 2, 3] := by
    simp [θ]
  have hflow0 : ∀ i, HasDerivAt (fun s ↦ θ s i)
      (exactGradField (θ 0 0) (θ 0 1) (θ 0 2) i) 0 := by
    intro i
    have hmul : HasDerivAt (fun s : ℝ ↦ s * exactGradField 1 2 3 i)
        (exactGradField 1 2 3 i) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (exactGradField 1 2 3 i)).congr_deriv (by ring)
    have hc : HasDerivAt (fun s ↦ θ s i) (exactGradField 1 2 3 i) 0 := by
      refine (hmul.const_add (![(1 : ℝ), 2, 3] i)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      simp only [θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hθ0_vals : θ 0 0 = 1 ∧ θ 0 1 = 2 ∧ θ 0 2 = 3 := by
      simp [hθ0]
    rw [hθ0_vals.1, hθ0_vals.2.1, hθ0_vals.2.2]
    exact hc
  exact ⟨θ, hθ0, hflow0⟩

end Papers.arxiv_2508_04523
