module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Kodali, Kartick Ramakrishnan, Phani
   Motamarri, "Residual-based Chebyshev filtered subspace iteration for sparse Hermitian
   eigenvalue problems tolerant to inexact matrix-vector products", arXiv:2503.22652 (v5),
   https://arxiv.org/abs/2503.22652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22652/README.md.
-/

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2503_22652.ChFSIError
public import Papers.arxiv_2503_22652.RChFSI
public import Papers.arxiv_2503_22652.RChFSIError

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Multi-Step Inexact R-ChFSI Trajectories and Intended-Domain Non-Vacuity

This module extends the single-step residual-based Chebyshev filtered subspace iteration (R-ChFSI)
analysis in `RChFSI.lean` and `RChFSIError.lean` to multi-step Rayleigh–Ritz trajectories and
proves joint intended-domain non-vacuity on a non-degenerate generalized Hermitian definite pencil:

1. **Exact fixed-point preservation at `θ = 0` (`rChFSI_fixed_point_at_zero`)**: when the
   `B`-orthonormal trial basis `X` already spans the wanted eigenspace `S = range U₁`, the
   generalized residual `H X - X Λ` vanishes, the inexact R-ChFSI iterate agrees with exact ChFSI,
   `U₁ᴴ (B^{1/2} \underline{Y}_p)` remains invertible, and the filtered subspace stays at `θ = 0`.
2. **One-step uniform contraction, multi-step trajectory persistence, and residual decay
   (`rChFSITrajectoryStep`, `rChFSIUnifErrorCoeff`, `rChFSI_step_unif_contraction`,
   `rChFSI_trajectory_persistence`, `rChFSI_trajectory_residual_tendsto_zero`,
   `exists_rChFSI_trajectory`)**: formalizes a Rayleigh–Ritz trajectory step
   `X_{i+1} = \underline{Y}_p^{(i)} E_i` (`IsUnit E_i`), defines the uniform error coefficient
   `κ_p^{\mathrm{unif}}`, proves geometric tangent decay `tan θ_i ≤ q^i tan θ_0` (`0 ≤ q < 1`),
   strict angle decrease whenever `0 < θ_i`, convergence `θ_i → 0`, asymptotic vanishing of the
   eigenresiduals `‖H X_i - X_i Λ_i‖ → 0` and `‖A X_i - B X_i Λ_i‖ → 0` and of the inexact
   filtering error `‖\underline{Y}_p^{(i)} - Y_p^{(i)}‖ → 0`, and existence of infinite
   trajectories via dependent recursion.
3. **Concrete `Fin 3` joint intended-domain witness (`rChFSI_joint_nonvacuity_witness`)**:
   constructs a non-diagonal `3 × 3` generalized Hermitian definite pencil `(A, B)` with `B ≠ I`,
   distinct approximate inverse `D ≠ B`, positive unit roundoff `u > 0`, and non-aligned
   `B`-orthonormal initial basis `X₀` (`0 < θ_0 < π / 2`) satisfying all hypotheses of
   `exists_rChFSI_trajectory`, `rChFSI_sufficient_decrease`, `dkboundGen_flMatMul_unif`,
   `deltaNChFSI_flMatMul_unif`, `twoNormBound`, and `accurateConv_ghep` simultaneously.

## Main declarations

* `Papers.«arxiv-2503.22652».rChFSI_fixed_point_at_zero`.
* `Papers.«arxiv-2503.22652».rChFSITrajectoryStep`,
  `Papers.«arxiv-2503.22652».rChFSITrajectoryStep_def`,
  `Papers.«arxiv-2503.22652».rChFSIUnifErrorCoeff`,
  `Papers.«arxiv-2503.22652».rChFSIUnifErrorCoeff_def`,
  `Papers.«arxiv-2503.22652».rChFSIErrEtaUnif_nonneg`,
  `Papers.«arxiv-2503.22652».rChFSIErrEtaTildeUnif_nonneg`,
  `Papers.«arxiv-2503.22652».rChFSIUnifErrorCoeff_nonneg`,
  `Papers.«arxiv-2503.22652».rChFSI_step_unif_contraction`,
  `Papers.«arxiv-2503.22652».rChFSI_trajectory_persistence`,
  `Papers.«arxiv-2503.22652».rChFSI_trajectory_residual_tendsto_zero`,
  `Papers.«arxiv-2503.22652».exists_rChFSI_trajectory`.
* `Papers.«arxiv-2503.22652».rChFSI_joint_nonvacuity_witness`.

## Source correspondence

Formalizes the multi-step trajectory persistence and asymptotic residual-vanishing claims in
Section 3.2.2 (`arXiv:2503.22652v5`, Theorem 3.5) and the `θ = 0` fixed-point boundary of
`thm:apprxConv` and `thm:dkboundGen`.
-/

@[expose] public section

noncomputable section

open Polynomial Filter
open scoped Matrix Topology ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_22652

/-! ### Private algebraic and spectral helpers -/

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isUnit_of_posDef {m : ℕ} {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef) :
    IsUnit B :=
  (Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hB.det_pos.ne')

private lemma isUnit_cfcSqrt_of_posDef {m : ℕ} {B : Matrix (Fin m) (Fin m) 𝕜}
    (hB : B.PosDef) : IsUnit (CFC.sqrt B) := by
  have hS_sq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 ↦
    hB.det_pos.ne' (by rw [← hS_sq, Matrix.det_mul, h0, zero_mul]))

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self {m n : ℕ} {X : Matrix (Fin m) (Fin n) 𝕜}
    (hX : Xᴴ * X = 1) : ‖X‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg X) zero_le_one).mp (by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hX, one_pow]
    exact Matrix.l2_opNorm_one_le)

private lemma maxPrincipalAngle_congr_left {m : ℕ}
    {U₁ U₂ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m))}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (h : U₁ = U₂) : U₁.maxPrincipalAngle V = U₂.maxPrincipalAngle V := by
  subst h; rfl

private lemma range_toEuclideanLin_mul_unit {m n : ℕ} (M : Matrix (Fin m) (Fin n) 𝕜)
    {E : Matrix (Fin n) (Fin n) 𝕜} (hE : IsUnit E) :
    LinearMap.range (Matrix.toEuclideanLin (M * E)) =
      LinearMap.range (Matrix.toEuclideanLin M) := by
  have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).1 hE
  ext z
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨Matrix.toEuclideanLin E c, ?_⟩
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  · rintro ⟨c, rfl⟩
    refine ⟨Matrix.toEuclideanLin E⁻¹ c, ?_⟩
    change WithLp.toLp 2 ((M * E) *ᵥ (E⁻¹ *ᵥ c.ofLp)) = WithLp.toLp 2 (M *ᵥ c.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv E hE_det, Matrix.mul_one]

private lemma isUnit_mul_right_unit_iff {n : ℕ} (A E : Matrix (Fin n) (Fin n) 𝕜)
    (hE : IsUnit E) : IsUnit (A * E) ↔ IsUnit A := by
  refine ⟨fun hAE ↦ ?_, fun hA ↦ hA.mul hE⟩
  rw [Matrix.isUnit_iff_isUnit_det] at hAE hE ⊢
  rw [Matrix.det_mul] at hAE
  exact isUnit_of_mul_isUnit_left hAE

private lemma injective_toEuclideanLin_of_isUnit_uTop_sqrt {n k : ℕ}
    {B : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    {U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜} {Y : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hZ₁ : IsUnit (U₁ᴴ * (CFC.sqrt B * Y))) :
    Function.Injective (Matrix.toEuclideanLin Y) := by
  intro c₁ c₂ hc
  have h1 : Y *ᵥ c₁.ofLp = Y *ᵥ c₂.ofLp := congrArg WithLp.ofLp hc
  have h2 : (U₁ᴴ * (CFC.sqrt B * Y)) *ᵥ c₁.ofLp = (U₁ᴴ * (CFC.sqrt B * Y)) *ᵥ c₂.ofLp := by
    simp only [← Matrix.mulVec_mulVec, h1]
  exact WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.mpr hZ₁ h2)

end Helpers

/-! ### Exact fixed-point preservation at `θ = 0` -/

section FixedPointAtZero

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Exact fixed-point preservation at `θ = 0`**: when the `B`-orthonormal trial basis `X` already
spans the wanted eigenspace `S = range U₁` (`∠(range (B^{1/2} X), S) = 0`), the generalized
residual `H X - X Λ` vanishes, the inexact R-ChFSI iterate agrees with exact ChFSI,
`U₁ᴴ (B^{1/2} \underline{Y}_p)` remains invertible, and the filtered subspace stays at angle `0`. -/
theorem rChFSI_fixed_point_at_zero {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {A B D : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hD : IsUnit D)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax) (hγ : 0 ≤ γ_m)
    (mulApprox : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 → Matrix (Fin (n + k)) (Fin n) 𝕜 →
      Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hmul : ∀ (M : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) (Y : Matrix (Fin (n + k)) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (X : Matrix (Fin (n + k)) (Fin n) 𝕜) (hX : Xᴴ * B * X = 1)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (hLam : Lam = Xᴴ * A * X)
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * (CFC.sqrt B * X))) (p : ℕ)
    (hθ₀ : (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))) = 0) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₁)
    let Y_tilde : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
      inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam p
    let Snext : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y_tilde))
    ghepOp B A * X - X * Lam = 0 ∧
      Y_tilde = chfsiIter (ghepOp B A) aLow lamT lamMax X p ∧
      IsUnit (U₁ᴴ * (CFC.sqrt B * Y_tilde)) ∧
      Snext.maxPrincipalAngle S = 0 := by
  dsimp only
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₁)
  set Y_tilde : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
    inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam p
  set Snext : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y_tilde))
  have hres_le := twoNormBound hB hU hspec X hX Lam hLam
  rw [hθ₀, Real.sin_zero, mul_zero] at hres_le
  have hres_zero : ghepOp B A * X - X * Lam = 0 :=
    norm_eq_zero.mp (le_antisymm hres_le (norm_nonneg _))
  have hdk := dkboundGen B A D mulApprox (isUnit_of_posDef hB) hD h ha hγ hmul X Lam p
  rw [hres_zero, norm_zero, mul_zero] at hdk
  have hiter_eq : Y_tilde = chfsiIter (ghepOp B A) aLow lamT lamMax X p :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdk (norm_nonneg _)))
  set X_hat : Matrix (Fin (n + k)) (Fin n) 𝕜 := CFC.sqrt B * X
  set Y_tilde_hat : Matrix (Fin (n + k)) (Fin n) 𝕜 := CFC.sqrt B * Y_tilde
  set C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
  have hX_hat : X_hatᴴ * X_hat = 1 := (conjTranspose_cfcSqrt_mul hB X).trans hX
  have hDelta_zero : Y_tilde_hat - Polynomial.aeval (transformedHermitian B A) C_p * X_hat = 0 := by
    dsimp only [Y_tilde_hat, X_hat, C_p]
    rw [hiter_eq, chfsiIter_eq_aeval (ghepOp B A) h ha X p, ← Matrix.mul_assoc (CFC.sqrt B),
      sqrt_mul_aeval_ghepOp hB A _, Matrix.mul_assoc, sub_self]
  set lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
  have hidx_le : finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ≤
      finSumFinEquiv (Sum.inr ⟨0, hk⟩) := by
    rw [Fin.le_def]; simp
  have hlam_n_le : lam_n ≤ lamT := (hlam_mono hidx_le).trans hlamT
  have hcn_pos : 0 < |C_p.eval lam_n| :=
    (abs_eval_scaledChebPoly_pos_of_le h ha hlam_n_le p).1.trans_le
      (abs_eval_scaledChebPoly_pos_of_le h ha hlam_n_le p).2
  have hDelta_lt :
      ‖Y_tilde_hat - Polynomial.aeval (transformedHermitian B A) C_p * X_hat‖ <
        |C_p.eval lam_n| * Real.cos
          ((LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle S) := by
    rw [hDelta_zero, norm_zero]
    dsimp only [X_hat, S, U₁]
    rw [hθ₀, Real.cos_zero, mul_one]
    exact hcn_pos
  obtain ⟨⟨hY_Z₁, hθ_next_lt⟩, htan_le⟩ :=
    apprxConv_unfactored hn hk hA hB hU hlam_mono hspec h ha hlamT hlamMax p
      X_hat Y_tilde_hat hX_hat hZ₁ hDelta_lt
  have htan_le_zero : Real.tan (Snext.maxPrincipalAngle S) ≤ 0 := by
    have hθ_eq : (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle S = 0 := hθ₀
    rw [hθ_eq, Real.sin_zero, Real.cos_zero, hDelta_zero, norm_zero] at htan_le
    simpa only [mul_zero, add_zero, mul_one, sub_zero, zero_div] using htan_le
  have hSnext_nn : 0 ≤ Snext.maxPrincipalAngle S := Snext.maxPrincipalAngle_nonneg S
  have htan_nn : 0 ≤ Real.tan (Snext.maxPrincipalAngle S) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hSnext_nn (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_next_lt⟩).le
  have htan_zero : Real.tan (Snext.maxPrincipalAngle S) = 0 := le_antisymm htan_le_zero htan_nn
  have harc := congrArg Real.arctan htan_zero
  rw [Real.arctan_tan (by linarith [Real.pi_pos]) hθ_next_lt,
    Real.arctan_zero] at harc
  exact ⟨hres_zero, hiter_eq, hY_Z₁, harc⟩

end FixedPointAtZero

/-! ### Multi-step R-ChFSI trajectories and persistence -/

section TrajectoryPersistence

variable {𝕜 : Type*} [RCLike 𝕜]

/-- One inexact R-ChFSI + Rayleigh–Ritz trajectory step: `(X_next, Lam_next)` is obtained from
`Y_tilde = inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam p` via an invertible basis
change `E` (`X_next = Y_tilde * E`) restoring `B`-orthonormality (`X_nextᴴ * B * X_next = 1`) and
forming the projected Ritz matrix `Lam_next = X_nextᴴ * A * X_next`. -/
def rChFSITrajectoryStep {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (p : ℕ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (X_next : Matrix (Fin m) (Fin n) 𝕜) (Lam_next : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  let Y_tilde := inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam p
  ∃ E : Matrix (Fin n) (Fin n) 𝕜,
    IsUnit E ∧ X_next = Y_tilde * E ∧ X_nextᴴ * B * X_next = 1 ∧ Lam_next = X_nextᴴ * A * X_next

/-- Definitional characterization of `rChFSITrajectoryStep`. -/
theorem rChFSITrajectoryStep_def {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (p : ℕ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (X_next : Matrix (Fin m) (Fin n) 𝕜) (Lam_next : Matrix (Fin n) (Fin n) 𝕜) :
    rChFSITrajectoryStep B A D mulApprox aLow lamT lamMax p X Lam X_next Lam_next ↔
      ∃ E : Matrix (Fin n) (Fin n) 𝕜,
        IsUnit E ∧
          X_next = inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam p * E ∧
          X_nextᴴ * B * X_next = 1 ∧ Lam_next = X_nextᴴ * A * X_next := Iff.rfl

/-- Uniform R-ChFSI error coefficient `κ_p^{\mathrm{unif}}` multiplying `(1 + tan θ)` in the
multi-step trajectory contraction condition. -/
def rChFSIUnifErrorCoeff {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax γ_m zeta : ℝ) (p : ℕ) : ℝ :=
  2 * (‖CFC.sqrt B‖ * ‖(CFC.sqrt B)⁻¹‖) * ‖transformedHermitian B A‖ *
    (γ_m * rChFSIErrEtaUnif B A aLow lamT lamMax p +
      zeta * rChFSIErrEtaTildeUnif B A aLow lamT lamMax p)

/-- Definitional expansion of `rChFSIUnifErrorCoeff`. -/
theorem rChFSIUnifErrorCoeff_def {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax γ_m zeta : ℝ) (p : ℕ) :
    rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m zeta p =
      2 * (‖CFC.sqrt B‖ * ‖(CFC.sqrt B)⁻¹‖) * ‖transformedHermitian B A‖ *
        (γ_m * rChFSIErrEtaUnif B A aLow lamT lamMax p +
          zeta * rChFSIErrEtaTildeUnif B A aLow lamT lamMax p) := rfl

private lemma rChFSIPolyBoundUnif_nonneg {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax : ℝ) (k : ℕ) :
    0 ≤ rChFSIPolyBoundUnif B A aLow lamT lamMax k := by
  have hdef : rChFSIPolyBoundUnif B A aLow lamT lamMax k =
      ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range j,
        |(scaledChebPoly aLow lamT lamMax k).coeff j| *
          ‖ghepOp B A ^ (j - 1 - r)‖ * ‖transformedHermitian B A‖ ^ r := rfl
  rw [hdef]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Nonnegativity of `rChFSIErrEtaUnif`. -/
theorem rChFSIErrEtaUnif_nonneg {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax : ℝ) (k : ℕ) :
    0 ≤ rChFSIErrEtaUnif B A aLow lamT lamMax k := by
  cases k with
  | zero =>
    have h0 : rChFSIErrEtaUnif B A aLow lamT lamMax 0 = 0 := rfl
    rw [h0]
  | succ r =>
    have hsucc : rChFSIErrEtaUnif B A aLow lamT lamMax (r + 1) =
        ((3 / 2) * ‖B⁻¹‖ * (1 + 6 * ‖B⁻¹‖ * ‖B‖)) * ‖A‖ *
          errRecG0 (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
            (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax)
            ((2 + 9 * ‖B⁻¹‖ * ‖B‖) * ‖B⁻¹‖ * ‖A‖) r *
          ∑ j ∈ Finset.range r,
            |chebRecCoeffA aLow lamT lamMax (j + 1)| *
              rChFSIPolyBoundUnif B A aLow lamT lamMax (j + 1) := rfl
    rw [hsucc]
    have hg₀ := errRecG0_nonneg (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
      (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax)
      ((2 + 9 * ‖B⁻¹‖ * ‖B‖) * ‖B⁻¹‖ * ‖A‖) r
    have hsum : 0 ≤ ∑ j ∈ Finset.range r,
        |chebRecCoeffA aLow lamT lamMax (j + 1)| *
          rChFSIPolyBoundUnif B A aLow lamT lamMax (j + 1) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
        (rChFSIPolyBoundUnif_nonneg B A aLow lamT lamMax (j + 1))
    positivity

/-- Nonnegativity of `rChFSIErrEtaTildeUnif`. -/
theorem rChFSIErrEtaTildeUnif_nonneg {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax : ℝ) (k : ℕ) :
    0 ≤ rChFSIErrEtaTildeUnif B A aLow lamT lamMax k := by
  cases k with
  | zero =>
    have h0 : rChFSIErrEtaTildeUnif B A aLow lamT lamMax 0 = 0 := rfl
    rw [h0]
  | succ r =>
    let a := chebRecCoeffA aLow lamT lamMax
    let b := chebRecCoeffB aLow lamT lamMax
    let c := chebRecCoeffC aLow lamT lamMax
    let h₀_u := (2 + 9 * ‖B⁻¹‖ * ‖B‖) * ‖B⁻¹‖ * ‖A‖
    let g₀_u := errRecG0 (ghepOp B A) a b c h₀_u r
    have hsucc : rChFSIErrEtaTildeUnif B A aLow lamT lamMax (r + 1) =
        g₀_u * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖B‖) +
          g₀_u * ∑ j ∈ Finset.range r, |a (j + 1)| *
            (‖A‖ * rChFSIPolyBoundUnif B A aLow lamT lamMax (j + 1) +
              ‖B‖ * ∑ l ∈ Finset.range (j + 2),
                |(scaledChebPoly aLow lamT lamMax (j + 1)).coeff l| *
                  ‖transformedHermitian B A‖ ^ l) := rfl
    rw [hsucc]
    have hg₀ : 0 ≤ g₀_u := errRecG0_nonneg (ghepOp B A) a b c h₀_u r
    have hsum : 0 ≤ ∑ j ∈ Finset.range r, |a (j + 1)| *
        (‖A‖ * rChFSIPolyBoundUnif B A aLow lamT lamMax (j + 1) +
          ‖B‖ * ∑ l ∈ Finset.range (j + 2),
            |(scaledChebPoly aLow lamT lamMax (j + 1)).coeff l| *
              ‖transformedHermitian B A‖ ^ l) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (add_nonneg
        (mul_nonneg (norm_nonneg _) (rChFSIPolyBoundUnif_nonneg B A aLow lamT lamMax (j + 1)))
        (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)))
    exact add_nonneg (mul_nonneg hg₀ (by positivity)) (mul_nonneg hg₀ hsum)

/-- Nonnegativity of `rChFSIUnifErrorCoeff` when `0 ≤ γ_m` and `0 ≤ zeta`. -/
theorem rChFSIUnifErrorCoeff_nonneg {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax : ℝ) {γ_m zeta : ℝ} (hγ : 0 ≤ γ_m) (hzeta : 0 ≤ zeta) (p : ℕ) :
    0 ≤ rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m zeta p := by
  rw [rChFSIUnifErrorCoeff_def]
  have h1 := rChFSIErrEtaUnif_nonneg B A aLow lamT lamMax p
  have h2 := rChFSIErrEtaTildeUnif_nonneg B A aLow lamT lamMax p
  positivity

/-- **One-step uniform contraction for an inexact R-ChFSI + Rayleigh–Ritz step**: if
`κ_unif * (1 + tan θ) < |C_p(λ_n)| - |C_p(λ_{n+1})|`, then the Rayleigh–Ritz updated state
`(X_next, Lam_next)` preserves `B`-orthonormality, Ritz projection, and `U₁ᴴ B^{1/2}`
invertibility, satisfies
`tan θ_next ≤ ((|C_p(λ_{n+1})| + κ_unif) / (|C_p(λ_n)| - κ_unif tan θ)) * tan θ`,
and either stays fixed at `θ = 0` or strictly decreases `θ_next < θ`. -/
theorem rChFSI_step_unif_contraction {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {A B D : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hD : IsUnit D)
    (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax) (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1)
    (mulApprox : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 → Matrix (Fin (n + k)) (Fin n) 𝕜 →
      Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hmul : ∀ (M : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) (Y : Matrix (Fin (n + k)) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (p : ℕ)
    (X : Matrix (Fin (n + k)) (Fin n) 𝕜) (hX : Xᴴ * B * X = 1)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (hLam : Lam = Xᴴ * A * X)
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * (CFC.sqrt B * X)))
    (hsuff : rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p *
      (1 + Real.tan ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))) <
      |(scaledChebPoly aLow lamT lamMax p).eval
          (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| -
        |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))|)
    (X_next : Matrix (Fin (n + k)) (Fin n) 𝕜) (Lam_next : Matrix (Fin n) (Fin n) 𝕜)
    (hstep : rChFSITrajectoryStep B A D mulApprox aLow lamT lamMax p X Lam X_next Lam_next) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₁)
    let θ : ℝ := (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle S
    let θ_next : ℝ :=
      (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_next))).maxPrincipalAngle S
    let C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
    let lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    let lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
    let κ_unif : ℝ := rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p
    X_nextᴴ * B * X_next = 1 ∧
      Lam_next = X_nextᴴ * A * X_next ∧
      IsUnit (U₁ᴴ * (CFC.sqrt B * X_next)) ∧
      θ_next < Real.pi / 2 ∧
      Real.tan θ_next ≤
        ((|C_p.eval lam_np1| + κ_unif) / (|C_p.eval lam_n| - κ_unif * Real.tan θ)) * Real.tan θ ∧
      ((θ = 0 ∧ θ_next = 0) ∨ (0 < θ ∧ θ_next < θ)) := by
  dsimp only
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₁)
  set θ : ℝ := (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle S
  set θ_next : ℝ :=
    (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_next))).maxPrincipalAngle S
  set C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
  set lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
  set lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
  set κ_unif : ℝ := rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p
  set Y_tilde : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
    inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam p
  obtain ⟨E, hE_unit, hX_next_eq, hX_next_B, hLam_next⟩ := hstep
  have hrange_eq : LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_next)) =
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y_tilde)) := by
    rw [hX_next_eq, ← Matrix.mul_assoc]
    exact range_toEuclideanLin_mul_unit (CFC.sqrt B * Y_tilde) hE_unit
  have hθ_next_eq : θ_next =
      (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y_tilde))).maxPrincipalAngle S :=
    maxPrincipalAngle_congr_left hrange_eq
  have hZ_next_iff :
      IsUnit (U₁ᴴ * (CFC.sqrt B * X_next)) ↔ IsUnit (U₁ᴴ * (CFC.sqrt B * Y_tilde)) := by
    rw [hX_next_eq, ← Matrix.mul_assoc (CFC.sqrt B) Y_tilde E, ← Matrix.mul_assoc]
    exact isUnit_mul_right_unit_iff (U₁ᴴ * (CFC.sqrt B * Y_tilde)) E hE_unit
  have hθ_nn : 0 ≤ θ := Submodule.maxPrincipalAngle_nonneg _ _
  have hθ_lt : θ < Real.pi / 2 := (tan_maxPrincipalAngle_range_unitary_cols hU hZ₁).1
  have hκ_nn : 0 ≤ κ_unif := rChFSIUnifErrorCoeff_nonneg B A aLow lamT lamMax hγ₀ (norm_nonneg _) p
  rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
  · have hθ0' : θ = 0 := hθ0.symm
    obtain ⟨_, _, hY_Z₁, hSnext0⟩ := rChFSI_fixed_point_at_zero hn hk hA hB hD hU hlam_mono
      hspec h ha hlamT hlamMax hγ₀ mulApprox hmul X hX Lam hLam hZ₁ p hθ0'
    have hθ_next0 : θ_next = 0 := hθ_next_eq.trans hSnext0
    have htan_next0 : Real.tan θ_next = 0 := by rw [hθ_next0, Real.tan_zero]
    have htan0 : Real.tan θ = 0 := by rw [hθ0', Real.tan_zero]
    exact ⟨hX_next_B, hLam_next, hZ_next_iff.mpr hY_Z₁,
      by rw [hθ_next0]; exact Real.pi_div_two_pos,
      by rw [htan_next0, htan0, mul_zero], Or.inl ⟨hθ0', hθ_next0⟩⟩
  · have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have htan_pos : 0 < Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
    have hX_hat : (CFC.sqrt B * X)ᴴ * (CFC.sqrt B * X) = 1 :=
      (conjTranspose_cfcSqrt_mul hB X).trans hX
    set Delta_hat : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
      CFC.sqrt B * Y_tilde - Polynomial.aeval (transformedHermitian B A) C_p * (CFC.sqrt B * X)
    have hDelta_eq : Delta_hat =
        CFC.sqrt B * (Y_tilde - chfsiIter (ghepOp B A) aLow lamT lamMax X p) := by
      dsimp only [Delta_hat, C_p]
      rw [chfsiIter_eq_aeval (ghepOp B A) h ha X p, ← Matrix.mul_assoc,
        ← sqrt_mul_aeval_ghepOp hB A _, Matrix.mul_assoc, Matrix.mul_sub]
    have hdk := dkboundGen_le_unif B A D mulApprox hB hD h ha hclose hγ₀ hγ₁ hmul hX hLam p
    have hres := twoNormBound hB hU hspec X hX Lam hLam
    have hη_nn : 0 ≤ γ_m * rChFSIErrEtaUnif B A aLow lamT lamMax p +
        ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTildeUnif B A aLow lamT lamMax p :=
      add_nonneg (mul_nonneg hγ₀ (rChFSIErrEtaUnif_nonneg B A aLow lamT lamMax p))
        (mul_nonneg (norm_nonneg _) (rChFSIErrEtaTildeUnif_nonneg B A aLow lamT lamMax p))
    have hDelta_le : ‖Delta_hat‖ ≤ κ_unif * Real.sin θ := by
      dsimp only [κ_unif]
      rw [hDelta_eq, rChFSIUnifErrorCoeff_def]
      exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_left (hdk.trans (mul_le_mul_of_nonneg_left hres hη_nn))
          (norm_nonneg _)).trans_eq (by ring))
    have hsin_sec_csc : Real.sin θ * ((Real.cos θ)⁻¹ + (Real.sin θ)⁻¹) = 1 + Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne', hsin_pos.ne']; ring
    have hreq : ‖Delta_hat‖ * ((Real.cos θ)⁻¹ + (Real.sin θ)⁻¹) <
        |C_p.eval lam_n| - |C_p.eval lam_np1| :=
      ((mul_le_mul_of_nonneg_right hDelta_le (by positivity)).trans_eq
        (by rw [mul_assoc κ_unif (Real.sin θ), hsin_sec_csc])).trans_lt hsuff
    have hDelta_lt : ‖Delta_hat‖ < |C_p.eval lam_n| * Real.cos θ := by
      have h1 : ‖Delta_hat‖ * (Real.cos θ)⁻¹ < |C_p.eval lam_n| := by
        have : 0 ≤ ‖Delta_hat‖ * (Real.sin θ)⁻¹ := by positivity
        have : 0 ≤ |C_p.eval lam_np1| := abs_nonneg _
        linarith [mul_add ‖Delta_hat‖ (Real.cos θ)⁻¹ (Real.sin θ)⁻¹]
      calc ‖Delta_hat‖ = (‖Delta_hat‖ * (Real.cos θ)⁻¹) * Real.cos θ := by
            rw [mul_assoc, inv_mul_cancel₀ hcos_pos.ne', mul_one]
        _ < |C_p.eval lam_n| * Real.cos θ := mul_lt_mul_of_pos_right h1 hcos_pos
    obtain ⟨⟨hY_Z₁, hSnext_lt⟩, htan_app⟩ :=
      apprxConv hn hk hA hB hU hlam_mono hspec h ha hlamT hlamMax p
        (CFC.sqrt B * X) (CFC.sqrt B * Y_tilde) hX_hat hZ₁ hθ_pos hDelta_lt
    have htan_lt : Real.tan θ_next < Real.tan θ := by
      rw [hθ_next_eq]
      exact htan_app.trans_lt ((apprxConv_strict_decrease_iff hθ_pos hθ_lt hDelta_lt).mpr hreq)
    have hθ_next_lt : θ_next < Real.pi / 2 := hθ_next_eq ▸ hSnext_lt
    have hθ_strict : θ_next < θ := by
      have harc := Real.arctan_strictMono htan_lt
      have hθn_nn := Submodule.maxPrincipalAngle_nonneg
        (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_next))) S
      rwa [Real.arctan_tan (by linarith [hθn_nn, Real.pi_pos]) hθ_next_lt,
        Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt] at harc
    have hnum_le : |C_p.eval lam_np1| + ‖Delta_hat‖ * (Real.sin θ)⁻¹ ≤
        |C_p.eval lam_np1| + κ_unif := by
      refine add_le_add_right ?_ (|C_p.eval lam_np1|)
      exact (mul_le_mul_of_nonneg_right hDelta_le (inv_nonneg.mpr hsin_pos.le)).trans_eq
        (by rw [mul_assoc, mul_inv_cancel₀ hsin_pos.ne', mul_one])
    have hden_ge : |C_p.eval lam_n| - κ_unif * Real.tan θ ≤
        |C_p.eval lam_n| - ‖Delta_hat‖ * (Real.cos θ)⁻¹ := by
      refine sub_le_sub_left ?_ (|C_p.eval lam_n|)
      exact (mul_le_mul_of_nonneg_right hDelta_le (inv_nonneg.mpr hcos_pos.le)).trans_eq
        (by rw [mul_assoc, Real.tan_eq_sin_div_cos, div_eq_mul_inv])
    have hden_pos : 0 < |C_p.eval lam_n| - κ_unif * Real.tan θ := by
      have : 0 ≤ |C_p.eval lam_np1| := abs_nonneg _
      linarith [mul_add κ_unif 1 (Real.tan θ)]
    have hquot_le : (|C_p.eval lam_np1| + ‖Delta_hat‖ * (Real.sin θ)⁻¹) /
          (|C_p.eval lam_n| - ‖Delta_hat‖ * (Real.cos θ)⁻¹) ≤
        (|C_p.eval lam_np1| + κ_unif) / (|C_p.eval lam_n| - κ_unif * Real.tan θ) :=
      div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    have htan_bound : Real.tan θ_next ≤
        ((|C_p.eval lam_np1| + κ_unif) / (|C_p.eval lam_n| - κ_unif * Real.tan θ)) *
          Real.tan θ := by
      rw [hθ_next_eq]
      exact htan_app.trans (mul_le_mul_of_nonneg_right hquot_le htan_pos.le)
    exact ⟨hX_next_B, hLam_next, hZ_next_iff.mpr hY_Z₁, hθ_next_lt, htan_bound,
      Or.inr ⟨hθ_pos, hθ_strict⟩⟩

/-- **Multi-step inexact R-ChFSI trajectory persistence**: along any Rayleigh–Ritz trajectory
`(X_seq, Lam_seq)` whose initial state satisfies
`κ_unif (1 + tan θ_0) < |C_p(λ_n)| - |C_p(λ_{n+1})|`,
the contraction ratio `q = (|C_p(λ_{n+1})| + κ_unif) / (|C_p(λ_n)| - κ_unif tan θ_0)` satisfies
`0 ≤ q < 1`, the invariant and sufficient-decrease condition persist at every step `i : ℕ`,
`tan θ_i ≤ q^i tan θ_0`, every step either stays fixed at `0` or strictly decreases `θ_{i+1} < θ_i`,
and `θ_i → 0` as `i → ∞`. -/
theorem rChFSI_trajectory_persistence {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {A B D : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hD : IsUnit D)
    (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax) (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1)
    (mulApprox : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 → Matrix (Fin (n + k)) (Fin n) 𝕜 →
      Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hmul : ∀ (M : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) (Y : Matrix (Fin (n + k)) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (p : ℕ)
    (X_seq : ℕ → Matrix (Fin (n + k)) (Fin n) 𝕜) (Lam_seq : ℕ → Matrix (Fin n) (Fin n) 𝕜)
    (hX₀ : (X_seq 0)ᴴ * B * (X_seq 0) = 1) (hLam₀ : Lam_seq 0 = (X_seq 0)ᴴ * A * (X_seq 0))
    (hZ₀ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * (CFC.sqrt B * X_seq 0)))
    (hstep : ∀ i, rChFSITrajectoryStep B A D mulApprox aLow lamT lamMax p
      (X_seq i) (Lam_seq i) (X_seq (i + 1)) (Lam_seq (i + 1)))
    (hsuff₀ : rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p *
      (1 + Real.tan
        ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_seq 0))).maxPrincipalAngle
          (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))) <
      |(scaledChebPoly aLow lamT lamMax p).eval
          (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| -
        |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))|) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₁)
    let θ : ℕ → ℝ := fun i ↦
      (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_seq i))).maxPrincipalAngle S
    let C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
    let lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    let lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
    let κ_unif : ℝ := rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p
    let q : ℝ := (|C_p.eval lam_np1| + κ_unif) / (|C_p.eval lam_n| - κ_unif * Real.tan (θ 0))
    (0 ≤ q ∧ q < 1) ∧
      (∀ i : ℕ,
        (X_seq i)ᴴ * B * (X_seq i) = 1 ∧
        Lam_seq i = (X_seq i)ᴴ * A * (X_seq i) ∧
        IsUnit (U₁ᴴ * (CFC.sqrt B * X_seq i)) ∧
        θ i < Real.pi / 2 ∧
        κ_unif * (1 + Real.tan (θ i)) < |C_p.eval lam_n| - |C_p.eval lam_np1| ∧
        Real.tan (θ i) ≤ q ^ i * Real.tan (θ 0) ∧
        ((θ i = 0 ∧ θ (i + 1) = 0) ∨ (0 < θ i ∧ θ (i + 1) < θ i))) ∧
      Tendsto θ atTop (𝓝 0) := by
  dsimp only
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₁)
  set θ : ℕ → ℝ := fun i ↦
    (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_seq i))).maxPrincipalAngle S
  set C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
  set lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
  set lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
  set κ_unif : ℝ := rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p
  set q : ℝ := (|C_p.eval lam_np1| + κ_unif) / (|C_p.eval lam_n| - κ_unif * Real.tan (θ 0))
  have hκ_nn : 0 ≤ κ_unif := rChFSIUnifErrorCoeff_nonneg B A aLow lamT lamMax hγ₀ (norm_nonneg _) p
  have hθ₀_lt : θ 0 < Real.pi / 2 := (tan_maxPrincipalAngle_range_unitary_cols hU hZ₀).1
  have hθ₀_nn : 0 ≤ θ 0 := Submodule.maxPrincipalAngle_nonneg _ _
  have htan₀_nn : 0 ≤ Real.tan (θ 0) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ₀_nn (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₀_lt⟩).le
  have hden₀_pos : 0 < |C_p.eval lam_n| - κ_unif * Real.tan (θ 0) := by
    have : 0 ≤ |C_p.eval lam_np1| := abs_nonneg _
    linarith [mul_add κ_unif 1 (Real.tan (θ 0))]
  have hq_nn : 0 ≤ q := div_nonneg (by positivity) hden₀_pos.le
  have hq_lt : q < 1 := by
    rw [div_lt_one hden₀_pos]
    linarith [mul_add κ_unif 1 (Real.tan (θ 0))]
  have hinv : ∀ i : ℕ,
      (X_seq i)ᴴ * B * (X_seq i) = 1 ∧
      Lam_seq i = (X_seq i)ᴴ * A * (X_seq i) ∧
      IsUnit (U₁ᴴ * (CFC.sqrt B * X_seq i)) ∧
      θ i < Real.pi / 2 ∧
      κ_unif * (1 + Real.tan (θ i)) < |C_p.eval lam_n| - |C_p.eval lam_np1| ∧
      Real.tan (θ i) ≤ q ^ i * Real.tan (θ 0) := by
    intro i
    induction i with
    | zero =>
      exact ⟨hX₀, hLam₀, hZ₀, hθ₀_lt, hsuff₀, by simp⟩
    | succ i ih =>
      obtain ⟨hXi, hLami, hZi, hθi_lt, hsuffi, htani_pow⟩ := ih
      obtain ⟨hXi1, hLami1, hZi1, hθi1_lt, htani1_le, _⟩ :=
        rChFSI_step_unif_contraction hn hk hA hB hD hclose hU hlam_mono hspec h ha hlamT hlamMax
          hγ₀ hγ₁ mulApprox hmul p (X_seq i) hXi (Lam_seq i) hLami hZi hsuffi
          (X_seq (i + 1)) (Lam_seq (i + 1)) (hstep i)
      have hθi_nn : 0 ≤ θ i := Submodule.maxPrincipalAngle_nonneg _ _
      have htani_nn : 0 ≤ Real.tan (θ i) := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi hθi_nn (by linarith [Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθi_lt⟩).le
      have htani_le0 : Real.tan (θ i) ≤ Real.tan (θ 0) :=
        htani_pow.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nn hq_lt.le) htan₀_nn).trans_eq
          (one_mul _))
      have hquot_le : (|C_p.eval lam_np1| + κ_unif) / (|C_p.eval lam_n| - κ_unif * Real.tan (θ i)) ≤
          q :=
        div_le_div_of_nonneg_left (by positivity) hden₀_pos (by nlinarith)
      have htani1_q : Real.tan (θ (i + 1)) ≤ q * Real.tan (θ i) :=
        htani1_le.trans (mul_le_mul_of_nonneg_right hquot_le htani_nn)
      have htani1_pow : Real.tan (θ (i + 1)) ≤ q ^ (i + 1) * Real.tan (θ 0) :=
        htani1_q.trans ((mul_le_mul_of_nonneg_left htani_pow hq_nn).trans_eq
          (by rw [pow_succ']; ring))
      have htani1_le_i : Real.tan (θ (i + 1)) ≤ Real.tan (θ i) :=
        htani1_q.trans ((mul_le_mul_of_nonneg_right hq_lt.le htani_nn).trans_eq (one_mul _))
      have hsuffi1 : κ_unif * (1 + Real.tan (θ (i + 1))) < |C_p.eval lam_n| - |C_p.eval lam_np1| :=
        (mul_le_mul_of_nonneg_left (add_le_add_right htani1_le_i 1) hκ_nn).trans_lt hsuffi
      exact ⟨hXi1, hLami1, hZi1, hθi1_lt, hsuffi1, htani1_pow⟩
  have htendsto : Tendsto θ atTop (𝓝 0) := by
    have hgeom : Tendsto (fun i : ℕ ↦ q ^ i * Real.tan (θ 0)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const (Real.tan (θ 0))
    have harc : Tendsto (fun i : ℕ ↦ Real.arctan (q ^ i * Real.tan (θ 0))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.arctan_zero] using
        (Real.continuous_arctan.tendsto 0).comp hgeom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds harc
      (fun i ↦ Submodule.maxPrincipalAngle_nonneg _ _) (fun i ↦ ?_)
    obtain ⟨_, _, _, hθi_lt, _, htani_pow⟩ := hinv i
    have hθi_nn : 0 ≤ θ i := Submodule.maxPrincipalAngle_nonneg _ _
    calc
      θ i = Real.arctan (Real.tan (θ i)) :=
        (Real.arctan_tan (by linarith [Real.pi_pos]) hθi_lt).symm
      _ ≤ Real.arctan (q ^ i * Real.tan (θ 0)) := Real.arctan_mono htani_pow
  refine ⟨⟨hq_nn, hq_lt⟩, fun i ↦ ?_, htendsto⟩
  obtain ⟨hXi, hLami, hZi, hθi_lt, hsuffi, htani_pow⟩ := hinv i
  obtain ⟨_, _, _, _, _, hdich⟩ :=
    rChFSI_step_unif_contraction hn hk hA hB hD hclose hU hlam_mono hspec h ha hlamT hlamMax
      hγ₀ hγ₁ mulApprox hmul p (X_seq i) hXi (Lam_seq i) hLami hZi hsuffi
      (X_seq (i + 1)) (Lam_seq (i + 1)) (hstep i)
  exact ⟨hXi, hLami, hZi, hθi_lt, hsuffi, htani_pow, hdich⟩

/-- **Asymptotic vanishing of eigenresiduals and inexact filtering errors along R-ChFSI
trajectories**: under the hypotheses of `rChFSI_trajectory_persistence`, both generalized
eigenresiduals `‖H X_i - X_i Λ_i‖` and `‖A X_i - B X_i Λ_i‖` as well as the mixed-precision
filtering error `‖inexactRChFSIIter ... (X_i) (Λ_i) p - chfsiIter ... (X_i) p‖` converge to `0`
as `i → ∞`, even for fixed non-zero unit roundoff `γ_m > 0` and approximate inverse `D ≠ B`. -/
theorem rChFSI_trajectory_residual_tendsto_zero {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {A B D : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hD : IsUnit D)
    (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax) (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1)
    (mulApprox : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 → Matrix (Fin (n + k)) (Fin n) 𝕜 →
      Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hmul : ∀ (M : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) (Y : Matrix (Fin (n + k)) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (p : ℕ)
    (X_seq : ℕ → Matrix (Fin (n + k)) (Fin n) 𝕜) (Lam_seq : ℕ → Matrix (Fin n) (Fin n) 𝕜)
    (hX₀ : (X_seq 0)ᴴ * B * (X_seq 0) = 1) (hLam₀ : Lam_seq 0 = (X_seq 0)ᴴ * A * (X_seq 0))
    (hZ₀ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * (CFC.sqrt B * X_seq 0)))
    (hstep : ∀ i, rChFSITrajectoryStep B A D mulApprox aLow lamT lamMax p
      (X_seq i) (Lam_seq i) (X_seq (i + 1)) (Lam_seq (i + 1)))
    (hsuff₀ : rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p *
      (1 + Real.tan
        ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_seq 0))).maxPrincipalAngle
          (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))) <
      |(scaledChebPoly aLow lamT lamMax p).eval
          (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| -
        |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))|) :
    Tendsto (fun i ↦ ‖ghepOp B A * X_seq i - X_seq i * Lam_seq i‖) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ ‖A * X_seq i - B * X_seq i * Lam_seq i‖) atTop (𝓝 0) ∧
      Tendsto (fun i ↦
        ‖inexactRChFSIIter B A D mulApprox aLow lamT lamMax (X_seq i) (Lam_seq i) p -
          chfsiIter (ghepOp B A) aLow lamT lamMax (X_seq i) p‖) atTop (𝓝 0) := by
  obtain ⟨_, hinv, hθ_tendsto⟩ :=
    rChFSI_trajectory_persistence hn hk hA hB hD hclose hU hlam_mono hspec h ha hlamT hlamMax
      hγ₀ hγ₁ mulApprox hmul p X_seq Lam_seq hX₀ hLam₀ hZ₀ hstep hsuff₀
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₁)
  set θ : ℕ → ℝ := fun i ↦
    (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_seq i))).maxPrincipalAngle S
  have hsin_tendsto : Tendsto (fun i ↦ Real.sin (θ i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sin_zero] using
      (Real.continuous_sin.tendsto 0).comp hθ_tendsto
  have hres_tendsto :
      Tendsto (fun i ↦ ‖ghepOp B A * X_seq i - X_seq i * Lam_seq i‖) atTop (𝓝 0) := by
    let c_res : ℝ := 2 * ‖(CFC.sqrt B)⁻¹‖ * ‖transformedHermitian B A‖
    have hub : Tendsto (fun i ↦ c_res * Real.sin (θ i)) atTop (𝓝 0) := by
      simpa using hsin_tendsto.const_mul c_res
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    obtain ⟨hXi, hLami, _⟩ := hinv i
    exact twoNormBound hB hU hspec (X_seq i) hXi (Lam_seq i) hLami
  have hghep_tendsto :
      Tendsto (fun i ↦ ‖A * X_seq i - B * X_seq i * Lam_seq i‖) atTop (𝓝 0) := by
    have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 (isUnit_of_posDef hB)
    have hub : Tendsto (fun i ↦ ‖B‖ * ‖ghepOp B A * X_seq i - X_seq i * Lam_seq i‖)
        atTop (𝓝 0) := by
      simpa using hres_tendsto.const_mul ‖B‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    have heq : A * X_seq i - B * X_seq i * Lam_seq i =
        B * (ghepOp B A * X_seq i - X_seq i * Lam_seq i) := by
      rw [ghepOp_def, Matrix.mul_sub, Matrix.mul_assoc B⁻¹ A _, ← Matrix.mul_assoc B B⁻¹ _,
        Matrix.mul_nonsing_inv B hB_det, Matrix.one_mul, Matrix.mul_assoc]
    rw [heq]
    exact Matrix.l2_opNorm_mul B _
  have herr_tendsto : Tendsto (fun i ↦
      ‖inexactRChFSIIter B A D mulApprox aLow lamT lamMax (X_seq i) (Lam_seq i) p -
        chfsiIter (ghepOp B A) aLow lamT lamMax (X_seq i) p‖) atTop (𝓝 0) := by
    let c_err : ℝ := γ_m * rChFSIErrEtaUnif B A aLow lamT lamMax p +
      ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTildeUnif B A aLow lamT lamMax p
    have hub : Tendsto (fun i ↦ c_err * ‖ghepOp B A * X_seq i - X_seq i * Lam_seq i‖)
        atTop (𝓝 0) := by
      simpa using hres_tendsto.const_mul c_err
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    obtain ⟨hXi, hLami, _⟩ := hinv i
    exact dkboundGen_le_unif B A D mulApprox hB hD h ha hclose hγ₀ hγ₁ hmul hXi hLami p
  exact ⟨hres_tendsto, hghep_tendsto, herr_tendsto⟩

/-- **Existence of an infinite inexact R-ChFSI + Rayleigh–Ritz trajectory**: starting from any
`B`-orthonormal `X₀` with `IsUnit (U₁ᴴ (B^{1/2} X₀))` and
`κ_unif (1 + tan θ_0) < |C_p(λ_n)| - |C_p(λ_{n+1})|`, dependent recursion on the invariant state
subtype produces `(X_seq, Lam_seq)` with `X_seq 0 = X₀`, `Lam_seq 0 = X₀ᴴ A X₀`, and
`rChFSITrajectoryStep` at every step `i : ℕ`. -/
theorem exists_rChFSI_trajectory {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {A B D : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hD : IsUnit D)
    (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax) (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1)
    (mulApprox : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 → Matrix (Fin (n + k)) (Fin n) 𝕜 →
      Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hmul : ∀ (M : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) (Y : Matrix (Fin (n + k)) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (p : ℕ)
    (X₀ : Matrix (Fin (n + k)) (Fin n) 𝕜) (hX₀ : X₀ᴴ * B * X₀ = 1)
    (hZ₀ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * (CFC.sqrt B * X₀)))
    (hsuff₀ : rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p *
      (1 + Real.tan ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X₀))).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))) <
      |(scaledChebPoly aLow lamT lamMax p).eval
          (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| -
        |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))|) :
    ∃ (X_seq : ℕ → Matrix (Fin (n + k)) (Fin n) 𝕜) (Lam_seq : ℕ → Matrix (Fin n) (Fin n) 𝕜),
      X_seq 0 = X₀ ∧ Lam_seq 0 = X₀ᴴ * A * X₀ ∧
        ∀ i, rChFSITrajectoryStep B A D mulApprox aLow lamT lamMax p
          (X_seq i) (Lam_seq i) (X_seq (i + 1)) (Lam_seq (i + 1)) := by
  classical
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₁)
  set θ₀ : ℝ := (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X₀))).maxPrincipalAngle S
  set κ_unif : ℝ := rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p
  have hκ_nn : 0 ≤ κ_unif := rChFSIUnifErrorCoeff_nonneg B A aLow lamT lamMax hγ₀ (norm_nonneg _) p
  let State := { pair : Matrix (Fin (n + k)) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜 //
    pair.1ᴴ * B * pair.1 = 1 ∧
    pair.2 = pair.1ᴴ * A * pair.1 ∧
    IsUnit (U₁ᴴ * (CFC.sqrt B * pair.1)) ∧
    Real.tan ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * pair.1))).maxPrincipalAngle S) ≤
      Real.tan θ₀ }
  let s₀ : State := ⟨(X₀, X₀ᴴ * A * X₀), hX₀, rfl, hZ₀, le_rfl⟩
  have hstep_ex : ∀ s : State, ∃ next : State,
      rChFSITrajectoryStep B A D mulApprox aLow lamT lamMax p s.1.1 s.1.2 next.1.1 next.1.2 := by
    intro s
    obtain ⟨hXs, hLams, hZs, htans_le⟩ := s.2
    set θs : ℝ :=
      (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * s.1.1))).maxPrincipalAngle S
    have hθs_lt : θs < Real.pi / 2 := (tan_maxPrincipalAngle_range_unitary_cols hU hZs).1
    have hθs_nn : 0 ≤ θs := Submodule.maxPrincipalAngle_nonneg _ _
    have htans_nn : 0 ≤ Real.tan θs := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hθs_nn (by linarith [Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθs_lt⟩).le
    have hsuffs : κ_unif * (1 + Real.tan θs) <
        |(scaledChebPoly aLow lamT lamMax p).eval
            (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| -
          |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))| :=
      (mul_le_mul_of_nonneg_left (add_le_add_right htans_le 1) hκ_nn).trans_lt hsuff₀
    set Y_tilde := inexactRChFSIIter B A D mulApprox aLow lamT lamMax s.1.1 s.1.2 p
    have hY_Z₁ : IsUnit (U₁ᴴ * (CFC.sqrt B * Y_tilde)) := by
      rcases eq_or_lt_of_le (Submodule.maxPrincipalAngle_nonneg
          (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * s.1.1))) S) with h0 | hpos
      · exact (rChFSI_fixed_point_at_zero hn hk hA hB hD hU hlam_mono hspec h ha hlamT hlamMax
          hγ₀ mulApprox hmul s.1.1 hXs s.1.2 hLams hZs p h0.symm).2.2.1
      · have hsuff_exact : 2 * (‖CFC.sqrt B‖ * ‖(CFC.sqrt B)⁻¹‖) * ‖transformedHermitian B A‖ *
              (γ_m * rChFSIErrEta B A D s.1.2 γ_m aLow lamT lamMax p +
                ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTilde B A D s.1.2 γ_m aLow lamT lamMax p) *
              (1 + Real.tan θs) <
            |(scaledChebPoly aLow lamT lamMax p).eval
                (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| -
              |(scaledChebPoly aLow lamT lamMax p).eval
                (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))| := by
          have heta := rChFSIErrEta_le_unif B A D hB hD hclose hγ₀ hγ₁ hXs hLams aLow lamT lamMax p
          have hetat :=
            rChFSIErrEtaTilde_le_unif B A D hB hD hclose hγ₀ hγ₁ hXs hLams aLow lamT lamMax p
          have hcoeff_le : 2 * (‖CFC.sqrt B‖ * ‖(CFC.sqrt B)⁻¹‖) * ‖transformedHermitian B A‖ *
                (γ_m * rChFSIErrEta B A D s.1.2 γ_m aLow lamT lamMax p +
                  ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTilde B A D s.1.2 γ_m aLow lamT lamMax p) ≤ κ_unif := by
            change _ ≤ rChFSIUnifErrorCoeff B A aLow lamT lamMax γ_m ‖D⁻¹ - B⁻¹‖ p
            rw [rChFSIUnifErrorCoeff_def]
            gcongr
          exact (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_lt hsuffs
        exact (rChFSI_sufficient_decrease hn hk hA hB hD hU hlam_mono hspec h ha hlamT hlamMax
          hγ₀ mulApprox hmul s.1.1 hXs s.1.2 hLams hZs p hpos hsuff_exact).1
    have hY_inj : Function.Injective (Matrix.toEuclideanLin Y_tilde) :=
      injective_toEuclideanLin_of_isUnit_uTop_sqrt hY_Z₁
    obtain ⟨E, ritzVals, hE_unit, _, _, hYE_B, hYE_A, _⟩ :=
      exists_rayleighRitz_update hA hB Y_tilde hY_inj
    set X_next := Y_tilde * E
    set Lam_next := X_nextᴴ * A * X_next
    have hstep_s :
        rChFSITrajectoryStep B A D mulApprox aLow lamT lamMax p s.1.1 s.1.2 X_next Lam_next :=
      ⟨E, hE_unit, rfl, hYE_B, rfl⟩
    obtain ⟨hXn_B, hLamn, hZn, hθn_lt, htann_le, hdich⟩ :=
      rChFSI_step_unif_contraction hn hk hA hB hD hclose hU hlam_mono hspec h ha hlamT hlamMax
        hγ₀ hγ₁ mulApprox hmul p s.1.1 hXs s.1.2 hLams hZs hsuffs X_next Lam_next hstep_s
    have htann_le_s : Real.tan
        ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_next))).maxPrincipalAngle S) ≤
        Real.tan θs := by
      rcases hdich with ⟨h0, h1⟩ | ⟨_, hlt⟩
      · have h0' : θs = 0 := h0
        change Real.tan
            ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_next))).maxPrincipalAngle
              (LinearMap.range (Matrix.toEuclideanLin
                (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))) ≤ Real.tan θs
        rw [h1, h0']
      · have hθn_nn := Submodule.maxPrincipalAngle_nonneg
          (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X_next))) S
        exact (Real.strictMonoOn_tan
          ⟨by linarith [hθn_nn, Real.pi_pos], hθn_lt⟩
          ⟨by linarith [hθs_nn, Real.pi_pos], hθs_lt⟩ hlt).le
    exact ⟨⟨(X_next, Lam_next), hXn_B, hLamn, hZn, htann_le_s.trans htans_le⟩, hstep_s⟩
  let seq : ℕ → State := Nat.rec s₀ (fun _ s ↦ Classical.choose (hstep_ex s))
  exact ⟨fun i ↦ (seq i).1.1, fun i ↦ (seq i).1.2, rfl, rfl,
    fun i ↦ Classical.choose_spec (hstep_ex (seq i))⟩

end TrajectoryPersistence

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuityWitness

private def witnessU : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 / 5 | 0, 1 => -4 / 5 | 0, 2 => 0
    | 1, 0 => 4 / 5 | 1, 1 => 3 / 5  | 1, 2 => 0
    | 2, 0 => 0     | 2, 1 => 0      | 2, 2 => 1

private def witnessLam : Fin (1 + 2) → ℝ | 0 => 0 | 1 => 2 | 2 => 3

private def witnessB : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  Matrix.diagonal fun i ↦ match i with | 0 => 1 | 1 => 9 / 4 | 2 => 9 / 4

private def witnessSqrtB : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  Matrix.diagonal fun i ↦ match i with | 0 => 1 | 1 => 3 / 2 | 2 => 3 / 2

private def witnessH_hat : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  witnessU * Matrix.diagonal (RCLike.ofReal ∘ witnessLam) * witnessUᴴ

private def witnessA : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  witnessSqrtB * witnessH_hat * witnessSqrtB

private def witnessD : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  Matrix.diagonal fun i ↦ match i with
    | 0 => 1 | 1 => 225000001 / 100000000 | 2 => 225000001 / 100000000

private def witnessX₀ : Matrix (Fin (1 + 2)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with | 0 => 1 | 1 => 0 | 2 => 0

private lemma cfcSqrt_diagonal_real {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ √(d i)) := by
  have h1 : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ Matrix.diagonal d :=
    Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_diagonal_iff.2 hd)
  have h2 : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ Matrix.diagonal (fun i ↦ √(d i)) :=
    Matrix.nonneg_iff_posSemidef.2
      (Matrix.posSemidef_diagonal_iff.2 fun i ↦ Real.sqrt_nonneg (d i))
  refine (CFC.sqrt_eq_iff (Matrix.diagonal d) (Matrix.diagonal (fun i ↦ √(d i))) h1 h2).2 ?_
  rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd i)

private lemma inv_diagonal_real {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]; ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i)]

private lemma isUnit_diagonal_real {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d) :=
  Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ isUnit_iff_ne_zero.2 (hd i))

private lemma l2_opNorm_diagonal_le_of_abs {m : ℕ} (d : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ i, |d i| ≤ c) : ‖Matrix.diagonal d‖ ≤ c := by
  rw [Matrix.l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg hc).2 fun i ↦ ?_
  simpa [Real.norm_eq_abs] using hle i

private lemma l2_opNorm_finTwo_le_of_entryAbs {M : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, |M i j| ≤ c) : ‖M‖ ≤ 2 * c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖M.toEuclideanLin v‖ ≤ (2 * c) * ‖v‖
  have hv_sq : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hMv_sq : ‖M.toEuclideanLin v‖ ^ 2 ≤ ((2 * c) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    have hrow : ∀ i : Fin 2, ‖(M.toEuclideanLin v).ofLp i‖ ^ 2 ≤ 2 * c ^ 2 * ‖v‖ ^ 2 := fun i ↦ by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have ha : |M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1| ≤ c * |v.ofLp 0| + c * |v.ofLp 1| :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (h i 0) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (h i 1) (abs_nonneg _)))
      have hsq1 : (M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1) ^ 2 ≤
          (c * |v.ofLp 0| + c * |v.ofLp 1|) ^ 2 :=
        sq_le_sq.mpr (ha.trans (le_abs_self _))
      have hsq2 : (c * |v.ofLp 0| + c * |v.ofLp 1|) ^ 2 ≤
          2 * c ^ 2 * (|v.ofLp 0| ^ 2 + |v.ofLp 1| ^ 2) := by
        nlinarith [sq_nonneg (c * |v.ofLp 0| - c * |v.ofLp 1|)]
      calc
        (M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1) ^ 2 ≤
            2 * c ^ 2 * (|v.ofLp 0| ^ 2 + |v.ofLp 1| ^ 2) := hsq1.trans hsq2
        _ = 2 * c ^ 2 * ‖v‖ ^ 2 := by rw [hv_sq, sq_abs, sq_abs]
    calc
      ‖(M.toEuclideanLin v).ofLp 0‖ ^ 2 + ‖(M.toEuclideanLin v).ofLp 1‖ ^ 2 ≤
          2 * c ^ 2 * ‖v‖ ^ 2 + 2 * c ^ 2 * ‖v‖ ^ 2 := add_le_add (hrow 0) (hrow 1)
      _ = ((2 * c) * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hMv_sq

/-- **Joint intended-domain non-vacuity witness (`rChFSI_joint_nonvacuity_witness`)**:
exhibits a concrete non-diagonal generalized Hermitian definite pencil `(A, B)` on `Fin 3`
(`n = 1, k = 2`, `B ≠ 1`) with approximate inverse `D ≠ B`, `FloatingPoint.flMatMul`
rounding `u = 10⁻⁹ > 0`, Chebyshev degree `p = 2`, and non-zero initial angle `0 < θ₀ < π / 2`
jointly satisfying every hypothesis of `exists_rChFSI_trajectory`, `rChFSI_trajectory_persistence`,
and `rChFSI_sufficient_decrease`. -/
theorem rChFSI_joint_nonvacuity_witness
    (δ η : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ → Matrix (Fin (1 + 2)) (Fin 1) ℝ →
      Fin (1 + 2) → Fin 1 → Fin (1 + 2) → ℝ)
    (hδ : ∀ M Y i j l, |δ M Y i j l| ≤ (1 / 1000000000 : ℝ))
    (hη : ∀ M Y i j l, |η M Y i j l| ≤ (1 / 1000000000 : ℝ)) :
    ∃ (A B D U : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) (lam : Fin (1 + 2) → ℝ)
      (X₀ : Matrix (Fin (1 + 2)) (Fin 1) ℝ),
      let u : ℝ := 1 / 1000000000
      let mulApprox : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ → Matrix (Fin (1 + 2)) (Fin 1) ℝ →
          Matrix (Fin (1 + 2)) (Fin 1) ℝ :=
        fun M Y ↦ FloatingPoint.flMatMul M Y (δ M Y) (η M Y)
      let γ : ℝ := ((1 + 2 : ℕ) : ℝ) ^ 2 * u / (1 - ((1 + 2 : ℕ) : ℝ) * u)
      let U₁ : Matrix (Fin (1 + 2)) (Fin 1) ℝ := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin (1 + 2))) :=
        LinearMap.range (Matrix.toEuclideanLin U₁)
      let θ₀ : ℝ :=
        (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X₀))).maxPrincipalAngle S
      A.IsHermitian ∧ A 0 1 ≠ 0 ∧
        B.PosDef ∧ B ≠ 1 ∧
        IsUnit D ∧ D ≠ B ∧
        ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2 ∧
        U ∈ Matrix.unitaryGroup (Fin (1 + 2)) ℝ ∧
        Monotone lam ∧
        transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ ∧
        (2 : ℝ) < 3 ∧ (0 : ℝ) ≤ 2 ∧
        lam (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) ≤ 2 ∧
        (∀ i, lam i ≤ 3) ∧
        0 ≤ γ ∧ γ ≤ 1 ∧
        (∀ (M : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) (Y : Matrix (Fin (1 + 2)) (Fin 1) ℝ),
          ‖mulApprox M Y - M * Y‖ ≤ γ * ‖M‖ * ‖Y‖) ∧
        X₀ᴴ * B * X₀ = 1 ∧
        IsUnit (U₁ᴴ * (CFC.sqrt B * X₀)) ∧
        0 < θ₀ ∧ θ₀ < Real.pi / 2 ∧
        rChFSIUnifErrorCoeff B A 0 2 3 γ ‖D⁻¹ - B⁻¹‖ 2 * (1 + Real.tan θ₀) <
          |(scaledChebPoly 0 2 3 2).eval
              (lam (finSumFinEquiv (Sum.inl ⟨1 - 1, by omega⟩)))| -
            |(scaledChebPoly 0 2 3 2).eval (lam (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))| := by
  refine ⟨witnessA, witnessB, witnessD, witnessU, witnessLam, witnessX₀, ?_⟩
  dsimp only
  have hU_mem : witnessU ∈ Matrix.unitaryGroup (Fin (1 + 2)) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [witnessU] <;> norm_num
  have hB_pos : witnessB.PosDef := by
    dsimp only [witnessB]
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hB_ne : witnessB ≠ 1 := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [witnessB] at h11
    norm_num at h11
  have hsqrtB : CFC.sqrt witnessB = witnessSqrtB := by
    have h94 : √(9 / 4 : ℝ) = 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
    have hd : ∀ i : Fin (1 + 2),
        0 ≤ (match i with | 0 => (1 : ℝ) | 1 => 9 / 4 | 2 => 9 / 4) := by
      intro i; fin_cases i <;> norm_num
    change CFC.sqrt (Matrix.diagonal _) = _
    rw [cfcSqrt_diagonal_real _ hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessSqrtB, h94]
  have hsqrtB_unit : IsUnit witnessSqrtB := by
    rw [← hsqrtB]; exact isUnit_cfcSqrt_of_posDef hB_pos
  have hsqrtB_det : IsUnit witnessSqrtB.det :=
    (Matrix.isUnit_iff_isUnit_det witnessSqrtB).1 hsqrtB_unit
  have hsqrtB_herm : witnessSqrtB.IsHermitian := by
    rw [← hsqrtB]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg witnessB)).isHermitian
  have hH_hat_herm : witnessH_hat.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [witnessH_hat]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA_herm : witnessA.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [witnessA]
    simp only [Matrix.conjTranspose_mul, hsqrtB_herm.eq, hH_hat_herm.eq, Matrix.mul_assoc]
  have hA_nondiag : witnessA 0 1 ≠ 0 := by
    simp [witnessA, witnessH_hat, witnessSqrtB, witnessU, witnessLam,
      Matrix.mul_apply, Fin.sum_univ_three]
  have hD_unit : IsUnit witnessD := by
    refine isUnit_diagonal_real fun i ↦ ?_
    fin_cases i <;> norm_num
  have hD_ne : witnessD ≠ witnessB := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [witnessD, witnessB] at h11
    norm_num at h11
  have hB_inv : witnessB⁻¹ = Matrix.diagonal (fun i : Fin (1 + 2) ↦ match i with
      | 0 => 1 | 1 => 4 / 9 | 2 => 4 / 9) := by
    have hd : ∀ i : Fin (1 + 2),
        (match i with | 0 => (1 : ℝ) | 1 => 9 / 4 | 2 => 9 / 4) ≠ 0 := by
      intro i; fin_cases i <;> norm_num
    change (Matrix.diagonal _)⁻¹ = _
    rw [inv_diagonal_real hd]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD_inv : witnessD⁻¹ = Matrix.diagonal (fun i : Fin (1 + 2) ↦ match i with
      | 0 => 1 | 1 => 100000000 / 225000001 | 2 => 100000000 / 225000001) := by
    have hd : ∀ i : Fin (1 + 2), (match i with
        | 0 => (1 : ℝ) | 1 => 225000001 / 100000000 | 2 => 225000001 / 100000000) ≠ 0 := by
      intro i; fin_cases i <;> norm_num
    change (Matrix.diagonal _)⁻¹ = _
    rw [inv_diagonal_real hd]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsqrtB_inv : witnessSqrtB⁻¹ = Matrix.diagonal (fun i : Fin (1 + 2) ↦ match i with
      | 0 => 1 | 1 => 2 / 3 | 2 => 2 / 3) := by
    have hd : ∀ i : Fin (1 + 2),
        (match i with | 0 => (1 : ℝ) | 1 => 3 / 2 | 2 => 3 / 2) ≠ 0 := by
      intro i; fin_cases i <;> norm_num
    change (Matrix.diagonal _)⁻¹ = _
    rw [inv_diagonal_real hd]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB_norm : ‖witnessB‖ ≤ 9 / 4 := by
    refine l2_opNorm_diagonal_le_of_abs _ (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num
  have hBinv_norm : ‖witnessB⁻¹‖ ≤ 1 := by
    rw [hB_inv]
    refine l2_opNorm_diagonal_le_of_abs _ zero_le_one fun i ↦ ?_
    fin_cases i <;> norm_num
  have hDinv_norm : ‖witnessD⁻¹‖ ≤ 1 := by
    rw [hD_inv]
    refine l2_opNorm_diagonal_le_of_abs _ zero_le_one fun i ↦ ?_
    fin_cases i <;> norm_num
  have hsqrtB_norm : ‖witnessSqrtB‖ ≤ 3 / 2 := by
    refine l2_opNorm_diagonal_le_of_abs _ (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num
  have hsqrtBinv_norm : ‖witnessSqrtB⁻¹‖ ≤ 1 := by
    rw [hsqrtB_inv]
    refine l2_opNorm_diagonal_le_of_abs _ zero_le_one fun i ↦ ?_
    fin_cases i <;> norm_num
  have hzeta_le : ‖witnessD⁻¹ - witnessB⁻¹‖ ≤ 1 / 500000000 := by
    have hdiff : witnessD⁻¹ - witnessB⁻¹ = Matrix.diagonal (fun i : Fin (1 + 2) ↦ match i with
        | 0 => 0 | 1 => -4 / 2025000009 | 2 => -4 / 2025000009) := by
      rw [hD_inv, hB_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hdiff]
    refine l2_opNorm_diagonal_le_of_abs _ (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num
  have hclose : ‖witnessB‖ * ‖witnessD⁻¹ - witnessB⁻¹‖ ≤ 1 / 2 := by
    have h1 := mul_le_mul hB_norm hzeta_le (norm_nonneg _) (by norm_num)
    linarith
  have hlam_mono : Monotone witnessLam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [witnessLam]
    · exact le_rfl
    · norm_num
    · norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
    · norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hspec : transformedHermitian witnessB witnessA =
      witnessU * Matrix.diagonal (RCLike.ofReal ∘ witnessLam) * witnessUᴴ := by
    rw [transformedHermitian_def, hsqrtB]
    dsimp only [witnessA, witnessH_hat]
    calc
      witnessSqrtB⁻¹ * (witnessSqrtB * (witnessU * Matrix.diagonal (RCLike.ofReal ∘ witnessLam) *
          witnessUᴴ) * witnessSqrtB) * witnessSqrtB⁻¹
        = (witnessSqrtB⁻¹ * witnessSqrtB) *
            (witnessU * Matrix.diagonal (RCLike.ofReal ∘ witnessLam) * witnessUᴴ) *
            (witnessSqrtB * witnessSqrtB⁻¹) := by simp only [Matrix.mul_assoc]
      _ = witnessU * Matrix.diagonal (RCLike.ofReal ∘ witnessLam) * witnessUᴴ := by
        rw [Matrix.nonsing_inv_mul witnessSqrtB hsqrtB_det,
          Matrix.mul_nonsing_inv witnessSqrtB hsqrtB_det, Matrix.one_mul, Matrix.mul_one]
  have hH_hat_norm : ‖transformedHermitian witnessB witnessA‖ ≤ 3 := by
    rw [hspec]
    have hUHU : witnessUᴴ * witnessU = 1 := Matrix.mem_unitaryGroup_iff'.1 hU_mem
    have hU_norm : ‖witnessU‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hUHU
    have hUH_norm : ‖witnessUᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU_norm
    have hd_norm : ‖Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ witnessLam)‖ ≤ 3 := by
      refine l2_opNorm_diagonal_le_of_abs _ (by norm_num) fun i ↦ ?_
      fin_cases i
      · simp [witnessLam]
      · simp [witnessLam]; norm_num
      · simp [witnessLam]
    calc
      ‖witnessU * Matrix.diagonal (RCLike.ofReal ∘ witnessLam) * witnessUᴴ‖
        ≤ ‖witnessU * Matrix.diagonal (RCLike.ofReal ∘ witnessLam)‖ * ‖witnessUᴴ‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖witnessU‖ * ‖Matrix.diagonal (RCLike.ofReal ∘ witnessLam)‖) * ‖witnessUᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * 3) * 1 := by gcongr
      _ = 3 := by norm_num
  have hA_norm : ‖witnessA‖ ≤ 27 / 4 := by
    dsimp only [witnessA]
    have hHh : ‖witnessH_hat‖ ≤ 3 := by
      have heq : witnessH_hat = transformedHermitian witnessB witnessA := by rw [hspec]; rfl
      rwa [heq]
    calc
      ‖witnessSqrtB * witnessH_hat * witnessSqrtB‖
        ≤ ‖witnessSqrtB * witnessH_hat‖ * ‖witnessSqrtB‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖witnessSqrtB‖ * ‖witnessH_hat‖) * ‖witnessSqrtB‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((3 / 2) * 3) * (3 / 2) := by gcongr
      _ = 27 / 4 := by norm_num
  have hH_norm : ‖ghepOp witnessB witnessA‖ ≤ 27 / 4 := by
    rw [ghepOp_def]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hBinv_norm hA_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hX₀_orth : witnessX₀ᴴ * witnessB * witnessX₀ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [witnessX₀, witnessB, Matrix.mul_apply, Fin.sum_univ_three]
  have hsqrtX₀ : CFC.sqrt witnessB * witnessX₀ = witnessX₀ := by
    rw [hsqrtB]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessSqrtB, witnessX₀, Matrix.mul_apply, Fin.sum_univ_three]
  set U₁ := witnessU.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set U₂ := witnessU.submatrix id (finSumFinEquiv ∘ Sum.inr)
  have hfin0 : finSumFinEquiv (Sum.inl (0 : Fin 1)) = (0 : Fin (1 + 2)) := rfl
  have hfin1 : finSumFinEquiv (Sum.inr (0 : Fin 2)) = (1 : Fin (1 + 2)) := rfl
  have hfin2 : finSumFinEquiv (Sum.inr (1 : Fin 2)) = (2 : Fin (1 + 2)) := rfl
  have hU₁_X : U₁ᴴ * (CFC.sqrt witnessB * witnessX₀) = Matrix.of fun _ _ ↦ (3 / 5 : ℝ) := by
    rw [hsqrtX₀]
    ext i j
    fin_cases i; fin_cases j
    simp [U₁, witnessU, witnessX₀, Matrix.mul_apply, Fin.sum_univ_three, hfin0]
  have hZ₁₀ : IsUnit (U₁ᴴ * (CFC.sqrt witnessB * witnessX₀)) := by
    rw [hU₁_X]
    refine ⟨⟨Matrix.of fun _ _ ↦ (3 / 5 : ℝ), Matrix.of fun _ _ ↦ (5 / 3 : ℝ), ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hU₁_inv : (U₁ᴴ * (CFC.sqrt witnessB * witnessX₀))⁻¹ = Matrix.of fun _ _ ↦ (5 / 3 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hU₁_X]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hU₂_X : U₂ᴴ * (CFC.sqrt witnessB * witnessX₀) =
      Matrix.of fun i _ ↦ match i with | 0 => (-4 / 5 : ℝ) | 1 => 0 := by
    rw [hsqrtX₀]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₂, witnessU, witnessX₀, Matrix.mul_apply, Fin.sum_univ_three, hfin1, hfin2]
  obtain ⟨hθ₀_lt, htan₀_eq⟩ := tan_maxPrincipalAngle_range_unitary_cols hU_mem hZ₁₀
  have htan₀_val : Real.tan
      ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt witnessB * witnessX₀))).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin U₁))) = 4 / 3 := by
    rw [htan₀_eq, hU₂_X, hU₁_inv]
    let vcol : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ match i with | 0 => (-4 / 3 : ℝ) | 1 => 0
    have hprod :
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ match i with | 0 => (-4 / 5 : ℝ) | 1 => 0) *
          (Matrix.of fun (_ _ : Fin 1) ↦ (5 / 3 : ℝ)) = vcol := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [vcol, Matrix.mul_apply]; norm_num
      · simp [vcol, Matrix.mul_apply]
    rw [hprod]
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      change ‖vcol.toEuclideanLin v‖ ≤ (4 / 3) * ‖v‖
      have hv : ‖v‖ = |v.ofLp 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs]
      have hMv : ‖vcol.toEuclideanLin v‖ = (4 / 3) * |v.ofLp 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : (vcol.toEuclideanLin v).ofLp 0 = (-4 / 3) * v.ofLp 0 := by
          simp [vcol, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        have h1 : (vcol.toEuclideanLin v).ofLp 1 = 0 := by
          simp [vcol, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [h0, h1, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs, abs_mul]
        norm_num
      rw [hMv, hv]
    · have h00 := Matrix.norm_apply_le_l2_opNorm vcol 0 0
      simpa [vcol, Real.norm_eq_abs] using h00
  have hθ₀_pos : 0 <
      (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt witnessB * witnessX₀))).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin U₁)) := by
    have hnn := Submodule.maxPrincipalAngle_nonneg
      (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt witnessB * witnessX₀)))
      (LinearMap.range (Matrix.toEuclideanLin U₁))
    refine lt_of_le_of_ne hnn fun heq ↦ ?_
    rw [← heq, Real.tan_zero] at htan₀_val
    norm_num at htan₀_val
  have hγ_nn : 0 ≤ ((1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 1000000000 : ℝ) /
      (1 - ((1 + 2 : ℕ) : ℝ) * (1 / 1000000000 : ℝ)) := by norm_num
  have hγ_le : ((1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 1000000000 : ℝ) /
      (1 - ((1 + 2 : ℕ) : ℝ) * (1 / 1000000000 : ℝ)) ≤ 1 / 100000000 := by norm_num
  have hmul : ∀ (M : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) (Y : Matrix (Fin (1 + 2)) (Fin 1) ℝ),
      ‖FloatingPoint.flMatMul M Y (δ M Y) (η M Y) - M * Y‖ ≤
        (((1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 1000000000 : ℝ) /
          (1 - ((1 + 2 : ℕ) : ℝ) * (1 / 1000000000 : ℝ))) * ‖M‖ * ‖Y‖ := fun M Y ↦ by
    rw [norm_sub_rev]
    exact fpErrorMatmul_real M Y (δ M Y) (η M Y) (by norm_num) (by norm_num) (hδ M Y) (hη M Y)
  have hC1_coeff0 : (scaledChebPoly 0 2 3 1).coeff 0 = 1 := by
    rw [scaledChebPoly_one, chebSigma_one, chebCenter_def, chebHalfWidth_def]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub]
    norm_num
  have hC1_coeff1 : (scaledChebPoly 0 2 3 1).coeff 1 = -2 / 5 := by
    rw [scaledChebPoly_one, chebSigma_one, chebCenter_def, chebHalfWidth_def]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_one,
      Polynomial.coeff_C_succ, sub_zero]
    norm_num
  have hpoly1_le : rChFSIPolyBoundUnif witnessB witnessA 0 2 3 1 ≤ 2 / 5 := by
    have hdef : rChFSIPolyBoundUnif witnessB witnessA 0 2 3 1 =
        ∑ j ∈ Finset.range (1 + 1), ∑ r ∈ Finset.range j,
          |(scaledChebPoly 0 2 3 1).coeff j| *
            ‖ghepOp witnessB witnessA ^ (j - 1 - r)‖ *
            ‖transformedHermitian witnessB witnessA‖ ^ r := rfl
    rw [hdef, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, hC1_coeff1]
    norm_num
  have ha1_val : |chebRecCoeffA 0 2 3 1| = 20 / 49 := by
    rw [chebRecCoeffA_def, chebSigma_succ_succ, chebSigma_one, chebCenter_def, chebHalfWidth_def]
    norm_num
  have hb1_val : |chebRecCoeffB 0 2 3 1| = 50 / 49 := by
    rw [chebRecCoeffB_def, chebSigma_succ_succ, chebSigma_one, chebCenter_def, chebHalfWidth_def]
    norm_num
  have hc1_val : |chebRecCoeffC 0 2 3 1| = 1 / 49 := by
    rw [chebRecCoeffC_def, chebSigma_succ_succ, chebSigma_one, chebCenter_def, chebHalfWidth_def]
    norm_num
  have hg₀_le : errRecG0 (ghepOp witnessB witnessA) (chebRecCoeffA 0 2 3)
      (chebRecCoeffB 0 2 3) (chebRecCoeffC 0 2 3)
      ((2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessB⁻¹‖ * ‖witnessA‖) 1 ≤ 400 := by
    rw [errRecG0_succ, errRecG0_zero, mul_one]
    refine (l2_opNorm_finTwo_le_of_entryAbs (c := 200) (by norm_num) fun i j ↦ ?_).trans
      (by norm_num)
    rw [errRecStepMat_def]
    fin_cases i <;> fin_cases j
    · have habs_nn : 0 ≤ |chebRecCoeffA 0 2 3 (0 + 1)| * ‖ghepOp witnessB witnessA‖ +
          |chebRecCoeffB 0 2 3 (0 + 1)| +
          |chebRecCoeffA 0 2 3 (0 + 1)| *
            ((2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessB⁻¹‖ * ‖witnessA‖) := by positivity
      have hh₀_le : (2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessB⁻¹‖ * ‖witnessA‖ ≤ 160 := by
        have h1 : 2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖ ≤ 2 + 9 * 1 * (9 / 4) := by gcongr
        have h2 : (2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessB⁻¹‖ * ‖witnessA‖ ≤
            (2 + 9 * 1 * (9 / 4)) * 1 * (27 / 4) := by gcongr
        linarith
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [abs_of_nonneg habs_nn, zero_add, ha1_val, hb1_val]
      linarith [hH_norm]
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add, hc1_val]
      norm_num
    · norm_num
    · norm_num
  have heta_unif_le : rChFSIErrEtaUnif witnessB witnessA 0 2 3 2 ≤ 70000 := by
    have hsucc : rChFSIErrEtaUnif witnessB witnessA 0 2 3 2 =
        ((3 / 2) * ‖witnessB⁻¹‖ * (1 + 6 * ‖witnessB⁻¹‖ * ‖witnessB‖)) * ‖witnessA‖ *
          errRecG0 (ghepOp witnessB witnessA) (chebRecCoeffA 0 2 3)
            (chebRecCoeffB 0 2 3) (chebRecCoeffC 0 2 3)
            ((2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessB⁻¹‖ * ‖witnessA‖) 1 *
          ∑ j ∈ Finset.range 1,
            |chebRecCoeffA 0 2 3 (j + 1)| *
              rChFSIPolyBoundUnif witnessB witnessA 0 2 3 (j + 1) := rfl
    rw [hsucc, Finset.sum_range_one, zero_add, ha1_val]
    have hcu_le : (3 / 2) * ‖witnessB⁻¹‖ * (1 + 6 * ‖witnessB⁻¹‖ * ‖witnessB‖) ≤ 25 := by
      have h1 : (3 / 2) * ‖witnessB⁻¹‖ * (1 + 6 * ‖witnessB⁻¹‖ * ‖witnessB‖) ≤
          (3 / 2) * 1 * (1 + 6 * 1 * (9 / 4)) := by gcongr
      linarith
    have hsum_le : (20 / 49 : ℝ) * rChFSIPolyBoundUnif witnessB witnessA 0 2 3 1 ≤ 1 := by
      linarith [hpoly1_le]
    have hp1 := rChFSIPolyBoundUnif_nonneg witnessB witnessA 0 2 3 1
    have hg0 := errRecG0_nonneg (ghepOp witnessB witnessA) (chebRecCoeffA 0 2 3)
      (chebRecCoeffB 0 2 3) (chebRecCoeffC 0 2 3)
      ((2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessB⁻¹‖ * ‖witnessA‖) 1
    have h1 : (3 / 2) * ‖witnessB⁻¹‖ * (1 + 6 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessA‖ *
        errRecG0 (ghepOp witnessB witnessA) (chebRecCoeffA 0 2 3) (chebRecCoeffB 0 2 3)
          (chebRecCoeffC 0 2 3)
          ((2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessB⁻¹‖ * ‖witnessA‖) 1 *
        ((20 / 49 : ℝ) * rChFSIPolyBoundUnif witnessB witnessA 0 2 3 1) ≤
        25 * (27 / 4) * 400 * 1 := by gcongr
    linarith
  have hetatilde_unif_le : rChFSIErrEtaTildeUnif witnessB witnessA 0 2 3 2 ≤ 4000 := by
    let a := chebRecCoeffA 0 2 3
    let b := chebRecCoeffB 0 2 3
    let c := chebRecCoeffC 0 2 3
    let h₀_u := (2 + 9 * ‖witnessB⁻¹‖ * ‖witnessB‖) * ‖witnessB⁻¹‖ * ‖witnessA‖
    let g₀_u := errRecG0 (ghepOp witnessB witnessA) a b c h₀_u 1
    have hsucc : rChFSIErrEtaTildeUnif witnessB witnessA 0 2 3 2 =
        g₀_u * (|chebSigma 0 2 3 1 / chebHalfWidth 2 3| * ‖witnessB‖) +
          g₀_u * ∑ j ∈ Finset.range 1, |a (j + 1)| *
            (‖witnessA‖ * rChFSIPolyBoundUnif witnessB witnessA 0 2 3 (j + 1) +
              ‖witnessB‖ * ∑ l ∈ Finset.range (j + 2),
                |(scaledChebPoly 0 2 3 (j + 1)).coeff l| *
                  ‖transformedHermitian witnessB witnessA‖ ^ l) := rfl
    rw [hsucc, Finset.sum_range_one, zero_add]
    have ha1' : |a 1| = 20 / 49 := ha1_val
    rw [ha1']
    have hsig_val : |chebSigma 0 2 3 1 / chebHalfWidth 2 3| = 2 / 5 := by
      rw [chebSigma_one, chebCenter_def, chebHalfWidth_def]; norm_num
    have hcoeff_sum_le : ∑ l ∈ Finset.range 2,
        |(scaledChebPoly 0 2 3 1).coeff l| *
          ‖transformedHermitian witnessB witnessA‖ ^ l ≤ 11 / 5 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, hC1_coeff0, hC1_coeff1]
      simp only [pow_zero, mul_one, pow_one]
      have h1 : |(1 : ℝ)| + |(-2 / 5 : ℝ)| * ‖transformedHermitian witnessB witnessA‖ ≤
          |(1 : ℝ)| + |(-2 / 5 : ℝ)| * 3 := by gcongr
      linarith
    have hg0 : 0 ≤ g₀_u := errRecG0_nonneg (ghepOp witnessB witnessA) a b c h₀_u 1
    have hg0' : g₀_u ≤ 400 := hg₀_le
    have hp1 := rChFSIPolyBoundUnif_nonneg witnessB witnessA 0 2 3 1
    have hc_nn : 0 ≤ ∑ l ∈ Finset.range 2,
        |(scaledChebPoly 0 2 3 1).coeff l| * ‖transformedHermitian witnessB witnessA‖ ^ l :=
      Finset.sum_nonneg fun l _ ↦ by positivity
    have hterm1 : g₀_u * (|chebSigma 0 2 3 1 / chebHalfWidth 2 3| * ‖witnessB‖) ≤
        400 * ((2 / 5) * (9 / 4)) := by
      rw [hsig_val]; gcongr
    have hterm2 : g₀_u * ((20 / 49) * (‖witnessA‖ * rChFSIPolyBoundUnif witnessB witnessA 0 2 3 1 +
          ‖witnessB‖ * ∑ l ∈ Finset.range 2,
            |(scaledChebPoly 0 2 3 1).coeff l| * ‖transformedHermitian witnessB witnessA‖ ^ l)) ≤
        400 * ((20 / 49) * ((27 / 4) * (2 / 5) + (9 / 4) * (11 / 5))) := by
      gcongr
    linarith
  have hC2_diff : |(scaledChebPoly 0 2 3 2).eval
        (witnessLam (finSumFinEquiv (Sum.inl ⟨1 - 1, by omega⟩)))| -
      |(scaledChebPoly 0 2 3 2).eval
        (witnessLam (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))| = 48 / 49 := by
    have hidx0 : witnessLam (finSumFinEquiv (Sum.inl ⟨1 - 1, by omega⟩)) = 0 := rfl
    have hidx1 : witnessLam (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) = 2 := rfl
    rw [hidx0, hidx1, eval_scaledChebPoly, eval_scaledChebPoly, chebAffineScalar_def,
      chebAffineScalar_def, chebCenter_def, chebHalfWidth_def]
    have hT2 : Polynomial.Chebyshev.T ℝ (2 : ℕ) = 2 * Polynomial.X ^ 2 - 1 := by
      exact_mod_cast Polynomial.Chebyshev.T_two ℝ
    rw [hT2]
    norm_num
  have hsuff : rChFSIUnifErrorCoeff witnessB witnessA 0 2 3
        (((1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 1000000000 : ℝ) /
          (1 - ((1 + 2 : ℕ) : ℝ) * (1 / 1000000000 : ℝ))) ‖witnessD⁻¹ - witnessB⁻¹‖ 2 *
        (1 + Real.tan
          ((LinearMap.range
            (Matrix.toEuclideanLin (CFC.sqrt witnessB * witnessX₀))).maxPrincipalAngle
            (LinearMap.range (Matrix.toEuclideanLin U₁)))) <
      |(scaledChebPoly 0 2 3 2).eval
          (witnessLam (finSumFinEquiv (Sum.inl ⟨1 - 1, by omega⟩)))| -
        |(scaledChebPoly 0 2 3 2).eval
          (witnessLam (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))| := by
    rw [rChFSIUnifErrorCoeff_def, hC2_diff, htan₀_val, hsqrtB]
    have he1_nn := rChFSIErrEtaUnif_nonneg witnessB witnessA 0 2 3 2
    have he2_nn := rChFSIErrEtaTildeUnif_nonneg witnessB witnessA 0 2 3 2
    have h1 : ((1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 1000000000 : ℝ) /
          (1 - ((1 + 2 : ℕ) : ℝ) * (1 / 1000000000 : ℝ)) *
        rChFSIErrEtaUnif witnessB witnessA 0 2 3 2 ≤ (1 / 100000000) * 70000 :=
      mul_le_mul hγ_le heta_unif_le he1_nn (by norm_num)
    have h2 : ‖witnessD⁻¹ - witnessB⁻¹‖ * rChFSIErrEtaTildeUnif witnessB witnessA 0 2 3 2 ≤
        (1 / 500000000) * 4000 :=
      mul_le_mul hzeta_le hetatilde_unif_le he2_nn (by norm_num)
    have hsum_nn : 0 ≤ ((1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 1000000000 : ℝ) /
          (1 - ((1 + 2 : ℕ) : ℝ) * (1 / 1000000000 : ℝ)) *
        rChFSIErrEtaUnif witnessB witnessA 0 2 3 2 +
        ‖witnessD⁻¹ - witnessB⁻¹‖ * rChFSIErrEtaTildeUnif witnessB witnessA 0 2 3 2 :=
      add_nonneg (mul_nonneg hγ_nn he1_nn) (mul_nonneg (norm_nonneg _) he2_nn)
    have hprod_le : 2 * (‖witnessSqrtB‖ * ‖witnessSqrtB⁻¹‖) *
        ‖transformedHermitian witnessB witnessA‖ *
        (((1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 1000000000 : ℝ) /
            (1 - ((1 + 2 : ℕ) : ℝ) * (1 / 1000000000 : ℝ)) *
          rChFSIErrEtaUnif witnessB witnessA 0 2 3 2 +
          ‖witnessD⁻¹ - witnessB⁻¹‖ * rChFSIErrEtaTildeUnif witnessB witnessA 0 2 3 2) *
        (1 + (4 / 3 : ℝ)) ≤
        2 * ((3 / 2) * 1) * 3 * ((1 / 100000000) * 70000 + (1 / 500000000) * 4000) *
          (1 + (4 / 3 : ℝ)) := by
      have hsum_le : ((1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 1000000000 : ℝ) /
            (1 - ((1 + 2 : ℕ) : ℝ) * (1 / 1000000000 : ℝ)) *
          rChFSIErrEtaUnif witnessB witnessA 0 2 3 2 +
          ‖witnessD⁻¹ - witnessB⁻¹‖ * rChFSIErrEtaTildeUnif witnessB witnessA 0 2 3 2 ≤
          (1 / 100000000) * 70000 + (1 / 500000000) * 4000 := add_le_add h1 h2
      gcongr
    linarith
  exact ⟨hA_herm, hA_nondiag, hB_pos, hB_ne, hD_unit, hD_ne, hclose, hU_mem, hlam_mono, hspec,
    by norm_num, by norm_num, by change witnessLam (1 : Fin (1 + 2)) ≤ 2; norm_num [witnessLam],
    fun i ↦ by
      fin_cases i
      · simp [witnessLam]
      · simp [witnessLam]; norm_num
      · simp [witnessLam],
    hγ_nn, by linarith, hmul, hX₀_orth, hZ₁₀, hθ₀_pos, hθ₀_lt, hsuff⟩

end NonVacuityWitness

end Papers.arxiv_2503_22652
