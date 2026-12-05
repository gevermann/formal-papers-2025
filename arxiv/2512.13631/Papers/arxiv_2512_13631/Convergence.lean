module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sicheng He, Hang Li, Kivanc Ekici, "Torus
   Time-Spectral Method for Quasi-Periodic Problems", arXiv:2512.13631 (v1),
   https://arxiv.org/abs/2512.13631. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2512_13631.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.Compact

/-!
# Convergence of the Torus Time-Spectral Method (Theorem 5.2)

This module formalizes Theorem 5.2 (convergence of the discrete TTSM solution under a uniform
inf--sup stability condition on the linearized operator `𝓙⋆`) from Section 5 of He, Li, and Ekici,
*Torus Time-Spectral Method for Quasi-Periodic Problems* (`arXiv:2512.13631v1`):

* Finite-dimensional inf--sup invertibility (`invertible_of_inf_sup`) and `ℓ∞` inverse operator
  bound (`norm_inv_mulVec_le_of_inf_sup`).
* Theorem 5.2 in the affine/linear case (`theorem_5_2_linear`, `theorem_5_2_linear_asymptotic`),
  giving global uniqueness and the exact stability constant `1 / c₀`.
* Uniform `C¹` Jacobian regularity around the exact torus (`UniformC1NearTorus`) and its
  derivation from joint continuity and double `2π`-periodicity (`uniformC1NearTorus_of_continuous`).
* Theorem 5.2 in the general nonlinear case: single-grid local Banach fixed-point existence,
  uniqueness on a closed ball, and `2 / c₀` error bound (`theorem_5_2_nonlinear_ball`), together
  with the asymptotic convergence wrapper (`theorem_5_2_asymptotic`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2512_13631

open scoped Matrix

noncomputable section

public section

/-! ### Inf--sup invertibility and `ℓ∞` operator bounds -/

/-- A real square matrix satisfying an `ℓ∞` inf--sup lower bound `c₀ * ‖z‖ ≤ ‖A.mulVec z‖` with
`c₀ > 0` is invertible (`IsUnit A.det`). -/
theorem invertible_of_inf_sup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hinf : ∀ z : ι → ℝ, c₀ * ‖z‖ ≤ ‖A.mulVec z‖) : IsUnit A.det := by
  have hinj : Function.Injective A.toLin' := by
    intro z₁ z₂ hz
    have hsub : A.mulVec (z₁ - z₂) = 0 := by
      have h1 : A.mulVec z₁ = A.mulVec z₂ := hz
      rw [Matrix.mulVec_sub, h1, sub_self]
    have hle := hinf (z₁ - z₂)
    rw [hsub, norm_zero] at hle
    have hnorm0 : ‖z₁ - z₂‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hc₀) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hsurj : Function.Surjective A.toLin' :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective A.toLin' ⟨hinj, hsurj⟩
  let B : Matrix ι ι ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v ↦ ?_
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
    have hB : Matrix.toLin' B = e.symm.toLinearMap := Matrix.toLin'_toMatrix' e.symm.toLinearMap
    rw [hB]
    exact e.apply_symm_apply v
  exact IsUnit.mk0 A.det
    (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hAB, Matrix.det_one]))

/-- Under an `ℓ∞` inf--sup lower bound `c₀ * ‖z‖ ≤ ‖A.mulVec z‖` (`c₀ > 0`), the inverse matrix
satisfies `‖A⁻¹.mulVec y‖ ≤ c₀⁻¹ * ‖y‖` for every `y : ι → ℝ`. -/
theorem norm_inv_mulVec_le_of_inf_sup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hinf : ∀ z : ι → ℝ, c₀ * ‖z‖ ≤ ‖A.mulVec z‖) (y : ι → ℝ) :
    ‖A⁻¹.mulVec y‖ ≤ c₀⁻¹ * ‖y‖ := by
  have hdet : IsUnit A.det := invertible_of_inf_sup hc₀ hinf
  have hmul : A.mulVec (A⁻¹.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hle := hinf (A⁻¹.mulVec y)
  rw [hmul] at hle
  exact (le_inv_mul_iff₀ hc₀).mpr hle

/-! ### Private algebraic and analytic helpers -/

private theorem norm_mulVec_le_card_mul_entryNorm {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖M.mulVec w‖ ≤ (n : ℝ) * ‖(fun i j ↦ M i j : Fin n → Fin n → ℝ)‖ * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  calc
    ‖M.mulVec w i‖ = ‖∑ j : Fin n, M i j * w j‖ := rfl
    _ ≤ ∑ j : Fin n, ‖M i j * w j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖(fun i j ↦ M i j : Fin n → Fin n → ℝ)‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul]
      have hM : ‖M i j‖ ≤ ‖(fun r c ↦ M r c : Fin n → Fin n → ℝ)‖ :=
        (norm_le_pi_norm (fun c ↦ M i c) j).trans
          (norm_le_pi_norm (fun r c ↦ M r c : Fin n → Fin n → ℝ) i)
      exact mul_le_mul hM (norm_le_pi_norm w j) (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖(fun i j ↦ M i j : Fin n → Fin n → ℝ)‖ * ‖w‖ := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem exists_mod_two_pi (θ : ℝ) :
    ∃ k : ℤ, θ - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨⌊θ / (2 * Real.pi)⌋, ?_, ?_⟩
  · have hle : (⌊θ / (2 * Real.pi)⌋ : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hmul := (le_div_iff₀ h2pi).mp hle
    linarith
  · have hlt : θ / (2 * Real.pi) < (⌊θ / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ h2pi).mp hlt
    linarith

private theorem node_slice_sub_norm_le {n₁ n₂ n : ℕ} (q₁ q₂ : StackedVec n₁ n₂ n)
    (m : Fin n₂) (l : Fin n₁) :
    ‖(fun b : Fin n ↦ q₁ ((m, l), b)) - (fun b : Fin n ↦ q₂ ((m, l), b))‖ ≤ ‖q₁ - q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun b ↦ ?_
  exact norm_le_pi_norm (q₁ - q₂) ((m, l), b)

private theorem node_slice_sub_sample_norm_le {n₁ n₂ n : ℕ} (q : StackedVec n₁ n₂ n)
    (qStar : ℝ → ℝ → (Fin n → ℝ)) (m : Fin n₂) (l : Fin n₁) :
    ‖(fun b : Fin n ↦ q ((m, l), b)) - qStar (collocNode n₁ l) (collocNode n₂ m)‖ ≤
      ‖q - sampleTorus n₁ n₂ qStar‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun b ↦ ?_
  have h := norm_le_pi_norm (q - sampleTorus n₁ n₂ qStar) ((m, l), b)
  simpa [Pi.sub_apply, sampleTorus_apply] using h

private theorem residual_sub_linearizedOp_mulVec_apply {n₁ n₂ n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ))
    (df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (qStar : ℝ → ℝ → (Fin n → ℝ)) (q₁ q₂ : StackedVec n₁ n₂ n)
    (m : Fin n₂) (l : Fin n₁) (a : Fin n) :
    ((linearizedOp n₁ n₂ ω₁ ω₂ df qStar).mulVec (q₁ - q₂) -
      (ttsmResidual ω₁ ω₂ f q₁ - ttsmResidual ω₁ ω₂ f q₂)) ((m, l), a) =
      (f (fun b ↦ q₁ ((m, l), b)) (collocNode n₁ l) (collocNode n₂ m) -
        (df (qStar (collocNode n₁ l) (collocNode n₂ m))
          (collocNode n₁ l) (collocNode n₂ m)).mulVec (fun b ↦ q₁ ((m, l), b))) a -
      (f (fun b ↦ q₂ ((m, l), b)) (collocNode n₁ l) (collocNode n₂ m) -
        (df (qStar (collocNode n₁ l) (collocNode n₂ m))
          (collocNode n₁ l) (collocNode n₂ m)).mulVec (fun b ↦ q₂ ((m, l), b))) a := by
  rw [linearizedOp_def, ttsmResidual_def, ttsmResidual_def]
  simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply, stackedForcing_apply,
    blockDiagJacobian_mulVec]
  ring

/-! ### Theorem 5.2: Affine / linear case -/

/-- Theorem 5.2 (affine/linear case): when `f y θ₁ θ₂ = A(θ₁, θ₂) y + b(θ₁, θ₂)` and the
linearized operator `𝓙⋆` satisfies the inf--sup lower bound with constant `c₀ > 0`, there is a
globally unique discrete TTSM solution `qHat` of `ttsmResidual ω₁ ω₂ f qHat = 0`, and it satisfies
the sharp bound `‖qHat - sampleTorus n₁ n₂ qStar‖ ≤ c₀⁻¹ * ‖nodalTruncationError ...‖`. -/
theorem theorem_5_2_linear {n₁ n₂ n : ℕ} {ω₁ ω₂ c₀ : ℝ}
    {A : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → ℝ → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    (hf : ∀ y θ₁ θ₂, f y θ₁ θ₂ = (A θ₁ θ₂).mulVec y + b θ₁ θ₂)
    (qStar : ℝ → ℝ → (Fin n → ℝ))
    (hc₀ : 0 < c₀)
    (hinf : ∀ z : StackedVec n₁ n₂ n,
      c₀ * ‖z‖ ≤ ‖(linearizedOp n₁ n₂ ω₁ ω₂ (fun _ θ₁ θ₂ ↦ A θ₁ θ₂) qStar).mulVec z‖) :
    (∃! qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0) ∧
    ∀ qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0 →
      ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
        c₀⁻¹ * ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ := by
  let J := linearizedOp n₁ n₂ ω₁ ω₂ (fun _ θ₁ θ₂ ↦ A θ₁ θ₂) qStar
  let vHat := sampleTorus n₁ n₂ qStar
  let t := nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar
  have hdet : IsUnit J.det := invertible_of_inf_sup hc₀ hinf
  have hlin : ∀ q₁ q₂ : StackedVec n₁ n₂ n,
      ttsmResidual ω₁ ω₂ f q₁ - ttsmResidual ω₁ ω₂ f q₂ = J.mulVec (q₁ - q₂) := by
    intro q₁ q₂
    ext ⟨⟨m, l⟩, a⟩
    have hdiff := residual_sub_linearizedOp_mulVec_apply ω₁ ω₂ f
      (fun _ θ₁ θ₂ ↦ A θ₁ θ₂) qStar q₁ q₂ m l a
    have hzero : (f (fun k ↦ q₁ ((m, l), k)) (collocNode n₁ l) (collocNode n₂ m) -
        (A (collocNode n₁ l) (collocNode n₂ m)).mulVec (fun k ↦ q₁ ((m, l), k))) a -
      (f (fun k ↦ q₂ ((m, l), k)) (collocNode n₁ l) (collocNode n₂ m) -
        (A (collocNode n₁ l) (collocNode n₂ m)).mulVec (fun k ↦ q₂ ((m, l), k))) a = 0 := by
      simp only [hf, Pi.sub_apply, Pi.add_apply]
      ring
    rw [hzero, Pi.sub_apply] at hdiff
    linarith
  have ht : t = ttsmResidual ω₁ ω₂ f vHat := nodalTruncationError_def n₁ n₂ ω₁ ω₂ f qStar
  have hsol_iff : ∀ qHat : StackedVec n₁ n₂ n,
      ttsmResidual ω₁ ω₂ f qHat = 0 ↔ qHat = vHat - J⁻¹.mulVec t := by
    intro qHat
    constructor
    · intro hres
      have hJ : J.mulVec (qHat - vHat) = -t := by
        rw [← hlin qHat vHat, hres, zero_sub, ht]
      have hinv := congr_arg J⁻¹.mulVec hJ
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec,
        Matrix.mulVec_neg] at hinv
      calc
        qHat = (qHat - vHat) + vHat := by abel
        _ = -(J⁻¹.mulVec t) + vHat := by rw [hinv]
        _ = vHat - J⁻¹.mulVec t := by abel
    · rintro rfl
      have hJ : J.mulVec (vHat - J⁻¹.mulVec t - vHat) = -t := by
        have hsub : vHat - J⁻¹.mulVec t - vHat = -(J⁻¹.mulVec t) := by abel
        rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv J hdet, Matrix.one_mulVec]
      have hres := hlin (vHat - J⁻¹.mulVec t) vHat
      rw [hJ, ← ht] at hres
      calc
        ttsmResidual ω₁ ω₂ f (vHat - J⁻¹.mulVec t)
            = (ttsmResidual ω₁ ω₂ f (vHat - J⁻¹.mulVec t) - t) + t := by abel
        _ = -t + t := by rw [hres]
        _ = 0 := by abel
  refine ⟨⟨vHat - J⁻¹.mulVec t, (hsol_iff _).mpr rfl, fun q hq ↦ (hsol_iff q).mp hq⟩, ?_⟩
  intro qHat hq
  rw [(hsol_iff qHat).mp hq]
  have hsub : vHat - J⁻¹.mulVec t - vHat = -(J⁻¹.mulVec t) := by abel
  rw [hsub, norm_neg]
  exact norm_inv_mulVec_le_of_inf_sup hc₀ hinf t

/-- Asymptotic Theorem 5.2 in the affine/linear case: uniform inf--sup stability and an error
envelope `B n₁ n₂` on `nodalTruncationError` give global uniqueness and `O(B n₁ n₂)` convergence
for all odd grid sizes `n₁, n₂ ≥ N₀`. -/
theorem theorem_5_2_linear_asymptotic {n : ℕ} {ω₁ ω₂ : ℝ}
    {A : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → ℝ → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    (hf : ∀ y θ₁ θ₂, f y θ₁ θ₂ = (A θ₁ θ₂).mulVec y + b θ₁ θ₂)
    (qStar : ℝ → ℝ → (Fin n → ℝ))
    (hstab : UniformInfSupStable ω₁ ω₂ (fun _ θ₁ θ₂ ↦ A θ₁ θ₂) qStar)
    {B : ℕ → ℕ → ℝ}
    (hB : ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ B n₁ n₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₀ ≤ n₁ → N₀ ≤ n₂ →
      (∃! qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0) ∧
      ∀ qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0 →
        ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤ C * B n₁ n₂ := by
  obtain ⟨c₀, hc₀, N₀, hinf⟩ := (uniformInfSupStable_iff).mp hstab
  refine ⟨c₀⁻¹, by positivity, N₀, fun n₁ n₂ hn₁ hn₂ hN₁ hN₂ ↦ ?_⟩
  obtain ⟨huniq, hbound⟩ := theorem_5_2_linear hf qStar hc₀ (hinf n₁ n₂ hn₁ hn₂ hN₁ hN₂)
  refine ⟨huniq, fun qHat hq ↦ ?_⟩
  exact (hbound qHat hq).trans
    (mul_le_mul_of_nonneg_left (hB n₁ n₂ hn₁ hn₂) (by positivity))

/-! ### Uniform `C¹` Jacobian regularity near the exact torus -/

/-- Uniform `C¹` differentiability of the forcing `y ↦ f y θ₁ θ₂` in a neighborhood of `qStar`,
uniformly over `(θ₁, θ₂) ∈ ℝ × ℝ`. -/
def UniformC1NearTorus {n : ℕ}
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ))
    (df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (qStar : ℝ → ℝ → (Fin n → ℝ)) : Prop :=
  (∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ θ₁ θ₂ : ℝ, ∀ y : Fin n → ℝ, ‖y - qStar θ₁ θ₂‖ ≤ δ₀ →
      HasFDerivAt (fun u ↦ f u θ₁ θ₂)
        (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap y) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ θ₁ θ₂ : ℝ, ∀ y : Fin n → ℝ, ‖y - qStar θ₁ θ₂‖ ≤ δ →
      ∀ w : Fin n → ℝ,
        ‖(df y θ₁ θ₂ - df (qStar θ₁ θ₂) θ₁ θ₂).mulVec w‖ ≤ ε * ‖w‖)

/-- Characterization of `UniformC1NearTorus` for cross-module rewriting. -/
theorem uniformC1NearTorus_iff {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)} :
    UniformC1NearTorus f df qStar ↔
      (∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ θ₁ θ₂ : ℝ, ∀ y : Fin n → ℝ, ‖y - qStar θ₁ θ₂‖ ≤ δ₀ →
          HasFDerivAt (fun u ↦ f u θ₁ θ₂)
            (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap y) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ θ₁ θ₂ : ℝ, ∀ y : Fin n → ℝ, ‖y - qStar θ₁ θ₂‖ ≤ δ →
          ∀ w : Fin n → ℝ,
            ‖(df y θ₁ θ₂ - df (qStar θ₁ θ₂) θ₁ θ₂).mulVec w‖ ≤ ε * ‖w‖) := by
  rfl

/-- Joint continuity and double `2π`-periodicity of `df`, together with continuity and double
`2π`-periodicity of `qStar`, imply `UniformC1NearTorus f df qStar` by compactness of
`[0, 2π] × [0, 2π]`. -/
theorem uniformC1NearTorus_of_continuous {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hfderiv : ∀ θ₁ θ₂ : ℝ, ∀ y : Fin n → ℝ,
      HasFDerivAt (fun u ↦ f u θ₁ θ₂)
        (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap y)
    (hdf_cont : Continuous (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ df p.1 p.2.1 p.2.2))
    (hdf_per : ∀ y : Fin n → ℝ, IsDoublyPeriodic (df y))
    (hq_cont : Continuous (Function.uncurry qStar))
    (hq_per : IsDoublyPeriodic qStar) :
    UniformC1NearTorus f df qStar := by
  rw [uniformC1NearTorus_iff]
  refine ⟨⟨1, zero_lt_one, fun θ₁ θ₂ y _ ↦ hfderiv θ₁ θ₂ y⟩, fun ε hε ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun θ₁ θ₂ y _ w ↦ ?_⟩
    have h0 : (df y θ₁ θ₂ - df (qStar θ₁ θ₂) θ₁ θ₂).mulVec w = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
    have hII : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
    have hq_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ I ×ˢ I, ‖Function.uncurry qStar p‖ ≤ R := by
      obtain ⟨C, hC⟩ := (hII.image hq_cont).isBounded.subset_closedBall 0
      refine ⟨max C 0, le_max_right _ _, fun p hp ↦ ?_⟩
      have hmem : Function.uncurry qStar p ∈ Metric.closedBall (0 : Fin n → ℝ) C :=
        hC ⟨p, hp, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left _ _)
    obtain ⟨R, hR0, hR⟩ := hq_bdd
    let K : Set ((Fin n → ℝ) × ℝ × ℝ) := Metric.closedBall (0 : Fin n → ℝ) (R + 1) ×ˢ (I ×ˢ I)
    have hK : IsCompact K := (isCompact_closedBall (0 : Fin n → ℝ) (R + 1)).prod hII
    let F : (Fin n → ℝ) × ℝ × ℝ → (Fin n → Fin n → ℝ) := fun p i j ↦ df p.1 p.2.1 p.2.2 i j
    have hF_cont : Continuous F :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j).comp ((continuous_apply i).comp hdf_cont)
    have huc := hK.uniformContinuousOn_of_continuous hF_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ', hδ'_pos, hδ'⟩ := huc (ε / (n : ℝ)) (div_pos hε hn_pos)
    refine ⟨min 1 (δ' / 2), lt_min zero_lt_one (half_pos hδ'_pos), fun θ₁ θ₂ y hy w ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := exists_mod_two_pi θ₁
    obtain ⟨k₂, hk₂⟩ := exists_mod_two_pi θ₂
    set θ₁' := θ₁ - (k₁ : ℝ) * (2 * Real.pi)
    set θ₂' := θ₂ - (k₂ : ℝ) * (2 * Real.pi)
    have hq_eq : qStar θ₁' θ₂' = qStar θ₁ θ₂ := by
      obtain ⟨hper₁, hper₂⟩ := (isDoublyPeriodic_iff).mp hq_per
      have h1 : qStar θ₁' θ₂' = qStar θ₁ θ₂' := by
        simpa [θ₁', sub_eq_add_neg, neg_mul] using (hper₁ θ₂').int_mul (-k₁) θ₁
      have h2 : qStar θ₁ θ₂' = qStar θ₁ θ₂ := by
        simpa [θ₂', sub_eq_add_neg, neg_mul] using (hper₂ θ₁).int_mul (-k₂) θ₂
      exact h1.trans h2
    have hdf_eq : ∀ u : Fin n → ℝ, df u θ₁' θ₂' = df u θ₁ θ₂ := by
      intro u
      obtain ⟨hper₁, hper₂⟩ := (isDoublyPeriodic_iff).mp (hdf_per u)
      have h1 : df u θ₁' θ₂' = df u θ₁ θ₂' := by
        simpa [θ₁', sub_eq_add_neg, neg_mul] using (hper₁ θ₂').int_mul (-k₁) θ₁
      have h2 : df u θ₁ θ₂' = df u θ₁ θ₂ := by
        simpa [θ₂', sub_eq_add_neg, neg_mul] using (hper₂ θ₁).int_mul (-k₂) θ₂
      exact h1.trans h2
    have hq_norm : ‖qStar θ₁' θ₂'‖ ≤ R := hR (θ₁', θ₂') ⟨hk₁, hk₂⟩
    have hy1 : ‖y - qStar θ₁' θ₂'‖ ≤ 1 := by
      rw [hq_eq]
      exact hy.trans (min_le_left _ _)
    have hy_norm : ‖y‖ ≤ R + 1 := by
      calc
        ‖y‖ = ‖(y - qStar θ₁' θ₂') + qStar θ₁' θ₂'‖ := by abel_nf
        _ ≤ ‖y - qStar θ₁' θ₂'‖ + ‖qStar θ₁' θ₂'‖ := norm_add_le _ _
        _ ≤ 1 + R := add_le_add hy1 hq_norm
        _ = R + 1 := add_comm 1 R
    have hp₁ : (y, θ₁', θ₂') ∈ K :=
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm, hk₁, hk₂⟩
    have hp₂ : (qStar θ₁' θ₂', θ₁', θ₂') ∈ K :=
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, hk₁, hk₂⟩
    have hdist : dist (y, θ₁', θ₂') (qStar θ₁' θ₂', θ₁', θ₂') < δ' := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, hq_eq, max_eq_left (norm_nonneg _)]
      have hle : ‖y - qStar θ₁ θ₂‖ ≤ δ' / 2 := hy.trans (min_le_right _ _)
      linarith
    have hM_lt := hδ' (y, θ₁', θ₂') hp₁ (qStar θ₁' θ₂', θ₁', θ₂') hp₂ hdist
    have hM_eq : F (y, θ₁', θ₂') - F (qStar θ₁' θ₂', θ₁', θ₂') =
        fun i j ↦ (df y θ₁ θ₂ - df (qStar θ₁ θ₂) θ₁ θ₂) i j := by
      ext i j
      change df y θ₁' θ₂' i j - df (qStar θ₁' θ₂') θ₁' θ₂' i j =
        df y θ₁ θ₂ i j - df (qStar θ₁ θ₂) θ₁ θ₂ i j
      rw [hdf_eq, hdf_eq, hq_eq]
    rw [dist_eq_norm, hM_eq] at hM_lt
    calc
      ‖(df y θ₁ θ₂ - df (qStar θ₁ θ₂) θ₁ θ₂).mulVec w‖
          ≤ (n : ℝ) *
              ‖(fun i j ↦ (df y θ₁ θ₂ - df (qStar θ₁ θ₂) θ₁ θ₂) i j :
                Fin n → Fin n → ℝ)‖ * ‖w‖ :=
            norm_mulVec_le_card_mul_entryNorm _ _
      _ ≤ (n : ℝ) * (ε / (n : ℝ)) * ‖w‖ := by gcongr
      _ = ε * ‖w‖ := by field_simp [hn_pos.ne']

/-! ### Theorem 5.2: General nonlinear case (Banach fixed-point theorem) -/

/-- Theorem 5.2 (fixed-grid nonlinear local Banach fixed-point theorem): if `𝓙⋆` satisfies the
inf--sup bound with constant `c₀ > 0`, `f` is `C¹` in the state variable on the closed `δ`-ball
around `qStar` at every collocation node with Jacobian deviation at most `c₀ / 2`, and the nodal
truncation error satisfies `‖t_{n₁, n₂}‖ ≤ c₀ * δ / 2`, then there exists a unique discrete TTSM
solution `qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ`, and it satisfies
`‖qHat - sampleTorus n₁ n₂ qStar‖ ≤ (2 / c₀) * ‖t_{n₁, n₂}‖`. -/
theorem theorem_5_2_nonlinear_ball {n₁ n₂ n : ℕ} {ω₁ ω₂ c₀ δ : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hinf : ∀ z : StackedVec n₁ n₂ n,
      c₀ * ‖z‖ ≤ ‖(linearizedOp n₁ n₂ ω₁ ω₂ df qStar).mulVec z‖)
    (hfderiv : ∀ (m : Fin n₂) (l : Fin n₁) (y : Fin n → ℝ),
      ‖y - qStar (collocNode n₁ l) (collocNode n₂ m)‖ ≤ δ →
        HasFDerivAt (fun u ↦ f u (collocNode n₁ l) (collocNode n₂ m))
          (Matrix.toLin' (df y (collocNode n₁ l) (collocNode n₂ m))).toContinuousLinearMap y)
    (hdf_small : ∀ (m : Fin n₂) (l : Fin n₁) (y : Fin n → ℝ),
      ‖y - qStar (collocNode n₁ l) (collocNode n₂ m)‖ ≤ δ →
        ∀ w : Fin n → ℝ,
          ‖(df y (collocNode n₁ l) (collocNode n₂ m) -
            df (qStar (collocNode n₁ l) (collocNode n₂ m))
              (collocNode n₁ l) (collocNode n₂ m)).mulVec w‖ ≤ (c₀ / 2) * ‖w‖)
    (ht_small : ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ c₀ * δ / 2) :
    (∃! qHat : StackedVec n₁ n₂ n,
      qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ ∧
        ttsmResidual ω₁ ω₂ f qHat = 0) ∧
    ∀ qHat : StackedVec n₁ n₂ n,
      qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ →
        ttsmResidual ω₁ ω₂ f qHat = 0 →
          ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
            (2 / c₀) * ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ := by
  let J := linearizedOp n₁ n₂ ω₁ ω₂ df qStar
  let vHat := sampleTorus n₁ n₂ qStar
  let t := nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar
  let s : Set (StackedVec n₁ n₂ n) := Metric.closedBall vHat δ
  have hdet : IsUnit J.det := invertible_of_inf_sup hc₀ hinf
  let G : StackedVec n₁ n₂ n → StackedVec n₁ n₂ n :=
    fun q ↦ q - J⁻¹.mulVec (ttsmResidual ω₁ ω₂ f q)
  have hfix_iff : ∀ q : StackedVec n₁ n₂ n, G q = q ↔ ttsmResidual ω₁ ω₂ f q = 0 := by
    intro q
    constructor
    · intro hGq
      have hinv0 : J⁻¹.mulVec (ttsmResidual ω₁ ω₂ f q) = 0 := sub_eq_self.mp hGq
      have hmul := congr_arg J.mulVec hinv0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hmul
    · intro hres
      change q - J⁻¹.mulVec (ttsmResidual ω₁ ω₂ f q) = q
      rw [hres, Matrix.mulVec_zero, sub_zero]
  have hG_contract : ∀ q₁ ∈ s, ∀ q₂ ∈ s, ‖G q₁ - G q₂‖ ≤ (1 / 2 : ℝ) * ‖q₁ - q₂‖ := by
    intro q₁ hq₁ q₂ hq₂
    have hJG : J.mulVec (G q₁ - G q₂) =
        J.mulVec (q₁ - q₂) - (ttsmResidual ω₁ ω₂ f q₁ - ttsmResidual ω₁ ω₂ f q₂) := by
      have hsub : G q₁ - G q₂ =
          (q₁ - q₂) - J⁻¹.mulVec (ttsmResidual ω₁ ω₂ f q₁ - ttsmResidual ω₁ ω₂ f q₂) := by
        change (q₁ - J⁻¹.mulVec (ttsmResidual ω₁ ω₂ f q₁)) -
            (q₂ - J⁻¹.mulVec (ttsmResidual ω₁ ω₂ f q₂)) = _
        rw [Matrix.mulVec_sub]
        abel
      rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hdet,
        Matrix.one_mulVec]
    have hJG_le : ‖J.mulVec (G q₁ - G q₂)‖ ≤ (c₀ / 2) * ‖q₁ - q₂‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨⟨m, l⟩, a⟩ ↦ ?_
      set θ₁ := collocNode n₁ l
      set θ₂ := collocNode n₂ m
      set q₀ := qStar θ₁ θ₂
      set A₀ := df q₀ θ₁ θ₂
      let h : (Fin n → ℝ) → (Fin n → ℝ) := fun u ↦ f u θ₁ θ₂ - A₀.mulVec u
      have hderiv : ∀ y ∈ Metric.closedBall q₀ δ,
          HasFDerivWithinAt h
            ((Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap -
              (Matrix.toLin' A₀).toContinuousLinearMap)
            (Metric.closedBall q₀ δ) y := by
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        have hf1 := hfderiv m l y hy
        have hf2 : HasFDerivAt (fun u : Fin n → ℝ ↦ A₀.mulVec u)
            (Matrix.toLin' A₀).toContinuousLinearMap y :=
          (Matrix.toLin' A₀).toContinuousLinearMap.hasFDerivAt
        exact (hf1.sub hf2).hasFDerivWithinAt
      have hnorm_deriv : ∀ y ∈ Metric.closedBall q₀ δ,
          ‖(Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap -
            (Matrix.toLin' A₀).toContinuousLinearMap‖ ≤ c₀ / 2 := by
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        have happ :
            ((Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap -
              (Matrix.toLin' A₀).toContinuousLinearMap) w =
            (df y θ₁ θ₂ - A₀).mulVec w := by
          simp [Matrix.sub_mulVec]
        rw [happ]
        exact hdf_small m l y hy w
      have hu₁ : (fun b : Fin n ↦ q₁ ((m, l), b)) ∈ Metric.closedBall q₀ δ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (node_slice_sub_sample_norm_le q₁ qStar m l).trans
          (by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hq₁)
      have hu₂ : (fun b : Fin n ↦ q₂ ((m, l), b)) ∈ Metric.closedBall q₀ δ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (node_slice_sub_sample_norm_le q₂ qStar m l).trans
          (by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hq₂)
      have hmvt := (convex_closedBall q₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hderiv hnorm_deriv hu₂ hu₁
      have hcoord : J.mulVec (G q₁ - G q₂) ((m, l), a) =
          (h (fun b ↦ q₁ ((m, l), b)) - h (fun b ↦ q₂ ((m, l), b))) a := by
        rw [hJG]
        exact residual_sub_linearizedOp_mulVec_apply ω₁ ω₂ f df qStar q₁ q₂ m l a
      rw [hcoord]
      calc
        ‖(h (fun b ↦ q₁ ((m, l), b)) - h (fun b ↦ q₂ ((m, l), b))) a‖
            ≤ ‖h (fun b ↦ q₁ ((m, l), b)) - h (fun b ↦ q₂ ((m, l), b))‖ :=
              norm_le_pi_norm _ a
        _ ≤ (c₀ / 2) * ‖(fun b ↦ q₁ ((m, l), b)) - (fun b ↦ q₂ ((m, l), b))‖ := hmvt
        _ ≤ (c₀ / 2) * ‖q₁ - q₂‖ :=
          mul_le_mul_of_nonneg_left (node_slice_sub_norm_le q₁ q₂ m l) (by positivity)
    have hinf_G := (hinf (G q₁ - G q₂)).trans hJG_le
    nlinarith
  have hGvHat : ‖G vHat - vHat‖ ≤ c₀⁻¹ * ‖t‖ := by
    have hsub : G vHat - vHat = -(J⁻¹.mulVec t) := by
      change (vHat - J⁻¹.mulVec (ttsmResidual ω₁ ω₂ f vHat)) - vHat = _
      rw [← nodalTruncationError_def]
      abel
    rw [hsub, norm_neg]
    exact norm_inv_mulVec_le_of_inf_sup hc₀ hinf t
  have hmaps : Set.MapsTo G s s := by
    intro q hq
    have hq_norm : ‖q - vHat‖ ≤ δ := by
      simpa [s, Metric.mem_closedBall, dist_eq_norm] using hq
    have hv_mem : vHat ∈ s := Metric.mem_closedBall_self hδ.le
    rw [Metric.mem_closedBall, dist_eq_norm]
    have ht_inv : c₀⁻¹ * ‖t‖ ≤ δ / 2 := by
      rw [inv_mul_le_iff₀ hc₀]
      linarith
    calc
      ‖G q - vHat‖ = ‖(G q - G vHat) + (G vHat - vHat)‖ := by abel_nf
      _ ≤ ‖G q - G vHat‖ + ‖G vHat - vHat‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖q - vHat‖ + c₀⁻¹ * ‖t‖ :=
        add_le_add (hG_contract q hq vHat hv_mem) hGvHat
      _ ≤ (1 / 2 : ℝ) * δ + δ / 2 := by linarith
      _ = δ := by ring
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith K (hmaps.restrict G s s) := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (G x.1) (G y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hG_contract x.1 x.2 y.1 y.2
  have hcomp : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨qHat, hqHat_mem, hqHat_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps (Metric.mem_closedBall_self hδ.le) (edist_ne_top _ _)
  have huniq : ∀ q₁ ∈ s, ttsmResidual ω₁ ω₂ f q₁ = 0 →
      ∀ q₂ ∈ s, ttsmResidual ω₁ ω₂ f q₂ = 0 → q₁ = q₂ := by
    intro q₁ hq₁ hres₁ q₂ hq₂ hres₂
    have h1 : G q₁ = q₁ := (hfix_iff q₁).mpr hres₁
    have h2 : G q₂ = q₂ := (hfix_iff q₂).mpr hres₂
    have hle := hG_contract q₁ hq₁ q₂ hq₂
    rw [h1, h2] at hle
    have h0 : ‖q₁ - q₂‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hbound : ∀ q ∈ s, ttsmResidual ω₁ ω₂ f q = 0 → ‖q - vHat‖ ≤ (2 / c₀) * ‖t‖ := by
    intro q hq hres
    have hGq : G q = q := (hfix_iff q).mpr hres
    have hv_mem : vHat ∈ s := Metric.mem_closedBall_self hδ.le
    have htri : ‖q - vHat‖ ≤ (1 / 2 : ℝ) * ‖q - vHat‖ + c₀⁻¹ * ‖t‖ := by
      calc
        ‖q - vHat‖ = ‖(G q - G vHat) + (G vHat - vHat)‖ := by rw [hGq]; abel_nf
        _ ≤ ‖G q - G vHat‖ + ‖G vHat - vHat‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖q - vHat‖ + c₀⁻¹ * ‖t‖ :=
          add_le_add (hG_contract q hq vHat hv_mem) hGvHat
    have hhalf : ‖q - vHat‖ ≤ 2 * (c₀⁻¹ * ‖t‖) := by linarith
    calc
      ‖q - vHat‖ ≤ 2 * (c₀⁻¹ * ‖t‖) := hhalf
      _ = (2 / c₀) * ‖t‖ := by ring
  refine ⟨⟨qHat, ⟨hqHat_mem, (hfix_iff qHat).mp hqHat_fix⟩, ?_⟩, hbound⟩
  intro q ⟨hq_mem, hq_res⟩
  exact huniq q hq_mem hq_res qHat hqHat_mem ((hfix_iff qHat).mp hqHat_fix)

/-- Theorem 5.2 (asymptotic nonlinear convergence): given uniform inf--sup stability of `𝓙⋆`,
uniform `C¹` regularity of `f` near `qStar`, and a vanishing truncation-error envelope `B n₁ n₂`,
there exist a grid-size-independent ball radius `δ > 0`, constant `C ≥ 0`, and threshold `N₁`
such that for all odd `n₁, n₂ ≥ N₁`, there is a unique discrete TTSM solution in
`Metric.closedBall (sampleTorus n₁ n₂ qStar) δ`, and its error is bounded by `C * B n₁ n₂`. -/
theorem theorem_5_2_asymptotic {n : ℕ} {ω₁ ω₂ : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hstab : UniformInfSupStable ω₁ ω₂ df qStar)
    (hc1 : UniformC1NearTorus f df qStar)
    {B : ℕ → ℕ → ℝ}
    (hB : ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ B n₁ n₂)
    (hB_tendsto : ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ → B n₁ n₂ ≤ ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ →
        (∃! qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ ∧
            ttsmResidual ω₁ ω₂ f qHat = 0) ∧
        ∀ qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ →
            ttsmResidual ω₁ ω₂ f qHat = 0 →
              ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤ C * B n₁ n₂ := by
  obtain ⟨c₀, hc₀, N₀, hinf⟩ := (uniformInfSupStable_iff).mp hstab
  obtain ⟨⟨δ₀, hδ₀, hfderiv₀⟩, hdf_uc⟩ := (uniformC1NearTorus_iff).mp hc1
  obtain ⟨δ₁, hδ₁, hdf₁⟩ := hdf_uc (c₀ / 2) (half_pos hc₀)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨N_B, hNB⟩ := hB_tendsto (c₀ * δ / 2) (by positivity)
  refine ⟨δ, hδ, 2 / c₀, by positivity, max N₀ N_B, fun n₁ n₂ hn₁ hn₂ hN₁ hN₂ ↦ ?_⟩
  have hN₀₁ : N₀ ≤ n₁ := (le_max_left N₀ N_B).trans hN₁
  have hN₀₂ : N₀ ≤ n₂ := (le_max_left N₀ N_B).trans hN₂
  have hNB₁ : N_B ≤ n₁ := (le_max_right N₀ N_B).trans hN₁
  have hNB₂ : N_B ≤ n₂ := (le_max_right N₀ N_B).trans hN₂
  have ht_le : ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ c₀ * δ / 2 :=
    (hB n₁ n₂ hn₁ hn₂).trans (hNB n₁ n₂ hn₁ hn₂ hNB₁ hNB₂)
  obtain ⟨huniq, hbound⟩ := theorem_5_2_nonlinear_ball hc₀ hδ
    (hinf n₁ n₂ hn₁ hn₂ hN₀₁ hN₀₂)
    (fun m l y hy ↦ hfderiv₀ _ _ y (hy.trans (min_le_left _ _)))
    (fun m l y hy w ↦ hdf₁ _ _ y (hy.trans (min_le_right _ _)) w)
    ht_le
  refine ⟨huniq, fun qHat hq_mem hq_res ↦ ?_⟩
  exact (hbound qHat hq_mem hq_res).trans
    (mul_le_mul_of_nonneg_left (hB n₁ n₂ hn₁ hn₂) (by positivity))

end

end

end Papers.arxiv_2512_13631
