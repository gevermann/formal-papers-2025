module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2512_06137.EquilibriaAndRates

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Local Convergence Rates and Hessians at Isotropic Equilibria

Local relaxation rates of the chamber gradient flow `chamberFlowVec E N d β` at isotropic
equilibria `vecDiag d s` (`arXiv:2512.06137v1`, Section 1.2 Theorem 1.3 and Section 6.4
Lemmas 6.5–6.6 and Remarks 6.7–6.8): Euclidean Hessians `H_S` and `H_E` on `vecDiag d s`,
invariant splitting `ℝ^d = span {1} ⊕ {w | ∑ w_i = 0}`, explicit linearized eigenvalues
`ρ_1` and `ρ_⊥`, and the rate-limiting comparison `ρ_1 < ρ_⊥ < 0`.

## Main declarations

* `Papers.«arxiv-2512.06137».euclThetaOneEntropy`,
  `Papers.«arxiv-2512.06137».euclThetaPerpEntropy`,
  `Papers.«arxiv-2512.06137».entropyEuclideanHessian_vecDiag_entries`,
  `Papers.«arxiv-2512.06137».entropyEuclideanHessian_vecDiag_mulVec_ones`,
  `Papers.«arxiv-2512.06137».entropyEuclideanHessian_vecDiag_mulVec_of_sum_eq_zero`:
  eigenvalues of `∇²_σ S_N(vecDiag d s)` on `span {1}` and `{w | ∑ w_i = 0}` (Lemma 6.5).
* `Papers.«arxiv-2512.06137».spectralEnergyHessian`, `Papers.«arxiv-2512.06137».h1Energy`,
  `Papers.«arxiv-2512.06137».h2Energy`, `Papers.«arxiv-2512.06137».thetaOneEnergy`,
  `Papers.«arxiv-2512.06137».thetaPerpEnergy`,
  `Papers.«arxiv-2512.06137».hasFDerivAt_fderiv_evalChamber`,
  `Papers.«arxiv-2512.06137».spectralEnergyHessian_vecDiag_diag`,
  `Papers.«arxiv-2512.06137».spectralEnergyHessian_vecDiag_offDiag`,
  `Papers.«arxiv-2512.06137».spectralEnergyHessian_vecDiag_mulVec_ones`,
  `Papers.«arxiv-2512.06137».spectralEnergyHessian_vecDiag_mulVec_of_sum_eq_zero`: second
  derivative and Euclidean Hessian of `E.evalChamber` at `vecDiag d s` (Lemma 6.6).
* `Papers.«arxiv-2512.06137».rhoOne`, `Papers.«arxiv-2512.06137».rhoPerp`,
  `Papers.«arxiv-2512.06137».sumZeroSubspace`,
  `Papers.«arxiv-2512.06137».hasFDerivAt_chamberFlowVec_vecDiag`,
  `Papers.«arxiv-2512.06137».linearizedChamberFlow_mulVec_ones`,
  `Papers.«arxiv-2512.06137».linearizedChamberFlow_mulVec_of_sum_eq_zero`,
  `Papers.«arxiv-2512.06137».finrank_sum_eq_zero`,
  `Papers.«arxiv-2512.06137».isCompl_span_ones_sumZeroSubspace`: linearization of `chamberFlowVec`
  at `vecDiag d s`, invariant splitting, and eigenvalues `ρ_1`, `ρ_⊥` (Theorem 1.3).
* `Papers.«arxiv-2512.06137».rhoOne_eq_explicit`, `Papers.«arxiv-2512.06137».rhoPerp_eq_explicit`,
  `Papers.«arxiv-2512.06137».thetaPerpEnergy_le_thetaOneEnergy`,
  `Papers.«arxiv-2512.06137».euclThetaOneEntropy_lt_euclThetaPerpEntropy`,
  `Papers.«arxiv-2512.06137».rhoOne_lt_rhoPerp`: explicit formulas in `(N, d, β)` and strict
  rate-limiting hierarchy `ρ_1 < ρ_⊥ < 0` (Remarks 6.7–6.8).

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`, lines 240–257):
  - Theorem 1.3 (`\label{thm:local-rates}`): `rhoOne`, `rhoPerp`,
    `hasFDerivAt_chamberFlowVec_vecDiag`, `linearizedChamberFlow_mulVec_ones`,
    `linearizedChamberFlow_mulVec_of_sum_eq_zero`, `finrank_sum_eq_zero`.
* Section 6 (`\label{subsec:local-rates}`, `chen_kotwal_menon-v2.tex`, lines 1571–1679):
  - Lemma 6.5 (`\label{lem:HS-sigma-equal}`, `\label{eq:HS-entries}`–`\label{eq:eigs-S-perp}`):
    `euclThetaOneEntropy`, `euclThetaPerpEntropy`, `entropyEuclideanHessian_vecDiag_entries`,
    `entropyEuclideanHessian_vecDiag_mulVec_ones`,
    `entropyEuclideanHessian_vecDiag_mulVec_of_sum_eq_zero`.
  - Lemma 6.6 (`\label{lem:HE-sigma-equal}`, `\label{eq:h1h2-HE}`–`\label{eq:eigs-E-perp}`):
    `spectralEnergyHessian`, `h1Energy`, `h2Energy`, `thetaOneEnergy`, `thetaPerpEnergy`,
    `hasFDerivAt_fderiv_evalChamber`, `spectralEnergyHessian_vecDiag_diag`,
    `spectralEnergyHessian_vecDiag_offDiag`, `spectralEnergyHessian_vecDiag_mulVec_ones`,
    `spectralEnergyHessian_vecDiag_mulVec_of_sum_eq_zero`.
  - Remark 6.7 (`\label{rem:explicit-rates}`, `\label{eq:rho-1-explicit}`–
    `\label{eq:rho-perp-explicit}`): `rhoOne_eq_explicit`, `rhoPerp_eq_explicit`.
  - Remark 6.8 (`\label{eq:slow-rate-ineq}`): `thetaPerpEnergy_le_thetaOneEnergy`,
    `euclThetaOneEntropy_lt_euclThetaPerpEntropy`, `rhoOne_lt_rhoPerp`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2512_06137

open Filter Matrix Topology
open scoped BigOperators

/-! ### 1. Constant-Entry Matrix Spectral Helpers and Lemma 6.5 (`H_S`) -/

private lemma mulVec_ones_of_const_entries {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hdiag : ∀ i : Fin d, M i i = a) (hoff : ∀ i j : Fin d, i ≠ j → M i j = b) :
    M *ᵥ vecDiag d 1 = (a + ((d : ℝ) - 1) * b) • vecDiag d 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecDiag_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
  have hsum : ∑ j ∈ Finset.univ.erase i, M i j = ((d : ℝ) - 1) * b := by
    rw [Finset.sum_congr rfl fun j hj ↦ hoff i j (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  rw [hsum]

private lemma mulVec_of_sum_eq_zero_of_const_entries {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hdiag : ∀ i : Fin d, M i i = a) (hoff : ∀ i j : Fin d, i ≠ j → M i j = b)
    {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    M *ᵥ w = (a - b) • w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
  have hsum : ∑ j ∈ Finset.univ.erase i, M i j * w j = -b * w i := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hoff i j (Finset.mem_erase.mp hj).1.symm],
      ← Finset.mul_sum]
    have hw_erase : ∑ j ∈ Finset.univ.erase i, w j = -w i := by
      have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
      linarith
    rw [hw_erase]
    ring
  rw [hsum]
  ring

/-- Euclidean Hessian eigenvalue `θ_1(S_N) = (d - 1)(q_⋆ + p_⋆)` of `S_N` along `span {1}`. -/
noncomputable def euclThetaOneEntropy (N d : ℕ) (s : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (qStar N s + pStar N s)

/-- Definitional expansion of `euclThetaOneEntropy`. -/
theorem euclThetaOneEntropy_def (N d : ℕ) (s : ℝ) :
    euclThetaOneEntropy N d s = ((d : ℝ) - 1) * (qStar N s + pStar N s) := by rfl

/-- Euclidean Hessian eigenvalue `θ_⊥(S_N) = (d - 1) q_⋆ - p_⋆` of `S_N` on
`{w : Fin d → ℝ | ∑ i, w i = 0}`. -/
noncomputable def euclThetaPerpEntropy (N d : ℕ) (s : ℝ) : ℝ :=
  ((d : ℝ) - 1) * qStar N s - pStar N s

/-- Definitional expansion of `euclThetaPerpEntropy`. -/
theorem euclThetaPerpEntropy_def (N d : ℕ) (s : ℝ) :
    euclThetaPerpEntropy N d s = ((d : ℝ) - 1) * qStar N s - pStar N s := by rfl

/-- Lemma 6.5 (`\label{eq:HS-entries}`): entrywise formula for
`entropyEuclideanHessian N d (vecDiag d s)` (`1 ≤ N`, `1 ≤ d`, `0 < s`). -/
theorem entropyEuclideanHessian_vecDiag_entries {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) (i j : Fin d) :
    entropyEuclideanHessian N d (vecDiag d s) i j =
      if i = j then ((d : ℝ) - 1) * qStar N s else pStar N s := by
  split_ifs with hij
  · subst hij; exact entropyEuclideanHessian_vecDiag_diag hN hd hs i
  · exact entropyEuclideanHessian_vecDiag_offDiag hN hs hij

/-- Lemma 6.5 (`\label{eq:eigs-S-1}`): `H_S *ᵥ 1 = euclThetaOneEntropy N d s • 1` at
`vecDiag d s`. -/
theorem entropyEuclideanHessian_vecDiag_mulVec_ones {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    entropyEuclideanHessian N d (vecDiag d s) *ᵥ vecDiag d 1 =
      euclThetaOneEntropy N d s • vecDiag d 1 := by
  have h := mulVec_ones_of_const_entries hd
    (fun i ↦ entropyEuclideanHessian_vecDiag_diag hN hd hs i)
    (fun i j hij ↦ entropyEuclideanHessian_vecDiag_offDiag hN hs hij)
  rwa [show ((d : ℝ) - 1) * qStar N s + ((d : ℝ) - 1) * pStar N s =
      euclThetaOneEntropy N d s by rw [euclThetaOneEntropy_def]; ring] at h

/-- Lemma 6.5 (`\label{eq:eigs-S-perp}`): `H_S *ᵥ w = euclThetaPerpEntropy N d s • w` for any
`w` with `∑ i, w i = 0`. -/
theorem entropyEuclideanHessian_vecDiag_mulVec_of_sum_eq_zero {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    entropyEuclideanHessian N d (vecDiag d s) *ᵥ w =
      euclThetaPerpEntropy N d s • w := by
  have h := mulVec_of_sum_eq_zero_of_const_entries
    (fun i ↦ entropyEuclideanHessian_vecDiag_diag hN hd hs i)
    (fun i j hij ↦ entropyEuclideanHessian_vecDiag_offDiag hN hs hij) hw
  rwa [← euclThetaPerpEntropy_def] at h

/-! ### 2. Spectral Energy Euclidean Hessian and Lemma 6.6 (`H_E`) -/

/-- Coordinate Euclidean Hessian matrix `∇²_σ E(σ)` of `E.evalChamber`. -/
noncomputable def spectralEnergyHessian (E : SpectralEnergy) (d : ℕ) (σ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ E.evalChamber) σ (Pi.single i 1) (Pi.single j 1)

/-- Definitional expansion of `spectralEnergyHessian`. -/
theorem spectralEnergyHessian_def (E : SpectralEnergy) (d : ℕ) (σ : Fin d → ℝ) :
    spectralEnergyHessian E d σ = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ E.evalChamber) σ (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Coordinate `(i, j)` entry of `spectralEnergyHessian`. -/
@[simp]
theorem spectralEnergyHessian_apply (E : SpectralEnergy) (d : ℕ) (σ : Fin d → ℝ) (i j : Fin d) :
    spectralEnergyHessian E d σ i j =
      fderiv ℝ (fderiv ℝ E.evalChamber) σ (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Diagonal entry `h_1(E, d, s) = g''(d f(s)) f'(s)^2 + g'(d f(s)) f''(s)` of `H_E` at
`vecDiag d s`. -/
noncomputable def h1Energy (E : SpectralEnergy) (d : ℕ) (s : ℝ) : ℝ :=
  iteratedDeriv 2 E.g ((d : ℝ) * E.f s) * deriv E.f s ^ 2 +
    deriv E.g ((d : ℝ) * E.f s) * iteratedDeriv 2 E.f s

/-- Definitional expansion of `h1Energy`. -/
theorem h1Energy_def (E : SpectralEnergy) (d : ℕ) (s : ℝ) :
    h1Energy E d s =
      iteratedDeriv 2 E.g ((d : ℝ) * E.f s) * deriv E.f s ^ 2 +
        deriv E.g ((d : ℝ) * E.f s) * iteratedDeriv 2 E.f s := by rfl

/-- Off-diagonal entry `h_2(E, d, s) = g''(d f(s)) f'(s)^2` of `H_E` at `vecDiag d s`. -/
noncomputable def h2Energy (E : SpectralEnergy) (d : ℕ) (s : ℝ) : ℝ :=
  iteratedDeriv 2 E.g ((d : ℝ) * E.f s) * deriv E.f s ^ 2

/-- Definitional expansion of `h2Energy`. -/
theorem h2Energy_def (E : SpectralEnergy) (d : ℕ) (s : ℝ) :
    h2Energy E d s = iteratedDeriv 2 E.g ((d : ℝ) * E.f s) * deriv E.f s ^ 2 := by rfl

/-- Eigenvalue `θ_1(E) = h_1 + (d - 1) h_2` of `H_E` along `span {1}`. -/
noncomputable def thetaOneEnergy (E : SpectralEnergy) (d : ℕ) (s : ℝ) : ℝ :=
  h1Energy E d s + ((d : ℝ) - 1) * h2Energy E d s

/-- Definitional expansion of `thetaOneEnergy`. -/
theorem thetaOneEnergy_def (E : SpectralEnergy) (d : ℕ) (s : ℝ) :
    thetaOneEnergy E d s = h1Energy E d s + ((d : ℝ) - 1) * h2Energy E d s := by rfl

/-- Eigenvalue `θ_⊥(E) = h_1 - h_2` of `H_E` on `{w : Fin d → ℝ | ∑ i, w i = 0}`. -/
noncomputable def thetaPerpEnergy (E : SpectralEnergy) (d : ℕ) (s : ℝ) : ℝ :=
  h1Energy E d s - h2Energy E d s

/-- Definitional expansion of `thetaPerpEnergy`. -/
theorem thetaPerpEnergy_def (E : SpectralEnergy) (d : ℕ) (s : ℝ) :
    thetaPerpEnergy E d s = h1Energy E d s - h2Energy E d s := by rfl

private lemma hasDerivAt_deriv_of_contDiffAt {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hderiv_diff : DifferentiableAt ℝ (deriv φ) x := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x hf1.hasFDerivAt
    exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableAt
  have hd := hasDerivAt_deriv_iff.mpr hderiv_diff
  rwa [show deriv (deriv φ) x = iteratedDeriv 2 φ x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    at hd

/-- Second Fréchet derivative of `E.evalChamber` at any `σ` with `∀ i, 0 < σ i` when `E.g` is
`C²` on `ℝ` and `E.f` is `C²` on `(0, ∞)`. -/
theorem hasFDerivAt_fderiv_evalChamber {E : SpectralEnergy} {d : ℕ} {σ : Fin d → ℝ}
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    (hpos : ∀ i : Fin d, 0 < σ i) :
    HasFDerivAt (fderiv ℝ E.evalChamber)
      (∑ i : Fin d, ContinuousLinearMap.smulRight
        ((∑ j : Fin d,
          (iteratedDeriv 2 E.g (∑ m : Fin d, E.f (σ m)) *
            deriv E.f (σ j) * deriv E.f (σ i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) +
          (deriv E.g (∑ m : Fin d, E.f (σ m)) * iteratedDeriv 2 E.f (σ i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)) σ := by
  let U : Set (Fin d → ℝ) := {τ | ∀ i, 0 < τ i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, {τ : Fin d → ℝ | 0 < τ i} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hg_diff : Differentiable ℝ E.g := hg_c2.differentiable (by norm_num)
  have hf_diffAt : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f x := fun x hx ↦
    (hf_c2.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)
  have hfderiv_eq : ∀ τ ∈ U, fderiv ℝ E.evalChamber τ =
      ∑ i : Fin d, (deriv E.g (∑ m : Fin d, E.f (τ m)) * deriv E.f (τ i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i := fun τ hτ ↦
    (hasFDerivAt_evalChamber (hg_diff _) fun k ↦ hf_diffAt _ (hτ k)).fderiv
  have hsum_fderiv : HasFDerivAt (fun τ : Fin d → ℝ ↦ ∑ m : Fin d, E.f (τ m))
      (∑ j : Fin d, deriv E.f (σ j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) σ :=
    HasFDerivAt.fun_sum fun j _ ↦ by
      have hj := (hf_diffAt _ (hpos j)).hasDerivAt.comp_hasFDerivAt σ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt
      exact hj.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdg_comp : HasFDerivAt (fun τ : Fin d → ℝ ↦ deriv E.g (∑ m : Fin d, E.f (τ m)))
      (∑ j : Fin d,
        (iteratedDeriv 2 E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) σ := by
    have h1 := (hasDerivAt_deriv_of_contDiffAt (hg_c2.contDiffAt)).comp_hasFDerivAt σ hsum_fderiv
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  have hterm : ∀ i : Fin d, HasFDerivAt
      (fun τ : Fin d → ℝ ↦ (deriv E.g (∑ m : Fin d, E.f (τ m)) * deriv E.f (τ i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
      (ContinuousLinearMap.smulRight
        ((∑ j : Fin d,
          (iteratedDeriv 2 E.g (∑ m : Fin d, E.f (σ m)) *
            deriv E.f (σ j) * deriv E.f (σ i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) +
          (deriv E.g (∑ m : Fin d, E.f (σ m)) * iteratedDeriv 2 E.f (σ i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)) σ := by
    intro i
    have hdf_i : HasFDerivAt (fun τ : Fin d → ℝ ↦ deriv E.f (τ i))
        (iteratedDeriv 2 E.f (σ i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
      have h1 := (hasDerivAt_deriv_of_contDiffAt
        (hf_c2.contDiffAt (isOpen_Ioi.mem_nhds (hpos i)))).comp_hasFDerivAt σ
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmul := (hdg_comp.mul hdf_i).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
    refine hmul.congr_fderiv (congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦
      L.smulRight (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i))
      (ContinuousLinearMap.ext fun v ↦ ?_))
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU_open.mem_nhds hpos) hfderiv_eq)

/-- Bilinear second Fréchet derivative of `E.evalChamber` as quadratic form of
`spectralEnergyHessian E d σ`. -/
theorem fderiv_fderiv_evalChamber_apply (E : SpectralEnergy) (d : ℕ) (σ u v : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ E.evalChamber) σ u v =
      ∑ i : Fin d, ∑ j : Fin d, spectralEnergyHessian E d σ i j * u i * v j := by
  have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, spectralEnergyHessian_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinate `(i, j)` entry of `spectralEnergyHessian E d σ` for positive `σ`. -/
theorem spectralEnergyHessian_apply_eq {E : SpectralEnergy} {d : ℕ} {σ : Fin d → ℝ}
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    (hpos : ∀ k : Fin d, 0 < σ k) (i j : Fin d) :
    spectralEnergyHessian E d σ i j =
      iteratedDeriv 2 E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ i) * deriv E.f (σ j) +
        if i = j then deriv E.g (∑ m : Fin d, E.f (σ m)) * iteratedDeriv 2 E.f (σ i) else 0 := by
  rw [spectralEnergyHessian_apply, (hasFDerivAt_fderiv_evalChamber hg_c2 hf_c2 hpos).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hki; simp [hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro m _ hmj; simp [hmj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Symmetry (`IsHermitian` over `ℝ`) of `spectralEnergyHessian E d σ` for positive `σ`. -/
theorem isHermitian_spectralEnergyHessian {E : SpectralEnergy} {d : ℕ} {σ : Fin d → ℝ}
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    (hpos : ∀ k : Fin d, 0 < σ k) :
    (spectralEnergyHessian E d σ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial,
    spectralEnergyHessian_apply_eq hg_c2 hf_c2 hpos j i,
    spectralEnergyHessian_apply_eq hg_c2 hf_c2 hpos i j]
  by_cases hij : j = i
  · subst hij; rfl
  · simp [hij, Ne.symm hij]; ring

/-- Lemma 6.6 (`\label{eq:h1h2-HE}`): diagonal entry `(H_E)_{ii} = h_1` at `vecDiag d s`. -/
theorem spectralEnergyHessian_vecDiag_diag {E : SpectralEnergy} {d : ℕ}
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {s : ℝ} (hs : 0 < s) (i : Fin d) :
    spectralEnergyHessian E d (vecDiag d s) i i = h1Energy E d s := by
  rw [spectralEnergyHessian_apply_eq hg_c2 hf_c2 (fun _ ↦ by simpa using hs) i i, h1Energy_def]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  ring

/-- Lemma 6.6 (`\label{eq:h1h2-HE}`): off-diagonal entry `(H_E)_{ij} = h_2` (`i ≠ j`) at
`vecDiag d s`. -/
theorem spectralEnergyHessian_vecDiag_offDiag {E : SpectralEnergy} {d : ℕ}
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {s : ℝ} (hs : 0 < s) {i j : Fin d} (hij : i ≠ j) :
    spectralEnergyHessian E d (vecDiag d s) i j = h2Energy E d s := by
  rw [spectralEnergyHessian_apply_eq hg_c2 hf_c2 (fun _ ↦ by simpa using hs) i j, h2Energy_def]
  simp [hij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  ring

/-- Lemma 6.6 (`\label{eq:eigs-E-1}`): `H_E *ᵥ 1 = thetaOneEnergy E d s • 1` at `vecDiag d s`. -/
theorem spectralEnergyHessian_vecDiag_mulVec_ones {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {s : ℝ} (hs : 0 < s) :
    spectralEnergyHessian E d (vecDiag d s) *ᵥ vecDiag d 1 =
      thetaOneEnergy E d s • vecDiag d 1 := by
  have h := mulVec_ones_of_const_entries hd
    (fun i ↦ spectralEnergyHessian_vecDiag_diag hg_c2 hf_c2 hs i)
    (fun i j hij ↦ spectralEnergyHessian_vecDiag_offDiag hg_c2 hf_c2 hs hij)
  rwa [← thetaOneEnergy_def] at h

/-- Lemma 6.6 (`\label{eq:eigs-E-perp}`): `H_E *ᵥ w = thetaPerpEnergy E d s • w` for any
`w` with `∑ i, w i = 0`. -/
theorem spectralEnergyHessian_vecDiag_mulVec_of_sum_eq_zero {E : SpectralEnergy} {d : ℕ}
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {s : ℝ} (hs : 0 < s) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    spectralEnergyHessian E d (vecDiag d s) *ᵥ w =
      thetaPerpEnergy E d s • w := by
  have h := mulVec_of_sum_eq_zero_of_const_entries
    (fun i ↦ spectralEnergyHessian_vecDiag_diag hg_c2 hf_c2 hs i)
    (fun i j hij ↦ spectralEnergyHessian_vecDiag_offDiag hg_c2 hf_c2 hs hij) hw
  rwa [← thetaPerpEnergy_def] at h

/-! ### 3. Linearized Chamber Flow and Theorem 1.3 (`\label{thm:local-rates}`) -/

/-- Radial eigenvalue `ρ_1 = -N s^{2 - 2/N} (θ_1(E) - β⁻¹ θ_1(S_N))` of the linearized chamber
gradient flow at `vecDiag d s`. -/
noncomputable def rhoOne (E : SpectralEnergy) (N d : ℕ) (β s : ℝ) : ℝ :=
  -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) * (thetaOneEnergy E d s - β⁻¹ * euclThetaOneEntropy N d s)

/-- Definitional expansion of `rhoOne`. -/
theorem rhoOne_def (E : SpectralEnergy) (N d : ℕ) (β s : ℝ) :
    rhoOne E N d β s =
      -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) *
        (thetaOneEnergy E d s - β⁻¹ * euclThetaOneEntropy N d s) := by rfl

/-- Off-diagonal (anisotropy-damping) eigenvalue `ρ_⊥ = -N s^{2 - 2/N} (θ_⊥(E) - β⁻¹ θ_⊥(S_N))`
of the linearized chamber gradient flow at `vecDiag d s` (with multiplicity `d - 1`). -/
noncomputable def rhoPerp (E : SpectralEnergy) (N d : ℕ) (β s : ℝ) : ℝ :=
  -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) * (thetaPerpEnergy E d s - β⁻¹ * euclThetaPerpEntropy N d s)

/-- Definitional expansion of `rhoPerp`. -/
theorem rhoPerp_def (E : SpectralEnergy) (N d : ℕ) (β s : ℝ) :
    rhoPerp E N d β s =
      -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) *
        (thetaPerpEnergy E d s - β⁻¹ * euclThetaPerpEntropy N d s) := by rfl

/-- Zero-sum hyperplane `{w : Fin d → ℝ | ∑ i, w i = 0}` orthogonal to `vecDiag d 1`. -/
def sumZeroSubspace (d : ℕ) : Submodule ℝ (Fin d → ℝ) where
  carrier := {w | ∑ i : Fin d, w i = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hu hv ⊢
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {w} hw := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hw ⊢
    rw [← Finset.mul_sum, hw, mul_zero]

@[simp]
theorem mem_sumZeroSubspace_iff (d : ℕ) (w : Fin d → ℝ) :
    w ∈ sumZeroSubspace d ↔ ∑ i : Fin d, w i = 0 := by rfl

/-- Direct-sum splitting `ℝ^d = span {1} ⊕ {w | ∑ w_i = 0}` for `1 ≤ d`. -/
theorem isCompl_span_ones_sumZeroSubspace {d : ℕ} (hd : 1 ≤ d) :
    IsCompl (Submodule.span ℝ {vecDiag d 1}) (sumZeroSubspace d) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_span_singleton, mem_sumZeroSubspace_iff] at hx
    rcases hx with ⟨⟨c, rfl⟩, hsum⟩
    simp only [Pi.smul_apply, vecDiag_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hc : c = 0 := (mul_eq_zero.mp hsum).resolve_left hd_ne
    simp [hc]
  · rw [Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_sup]
    let c : ℝ := (∑ i : Fin d, v i) / (d : ℝ)
    refine ⟨c • vecDiag d 1, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
      v - c • vecDiag d 1, ?_, by simp⟩
    rw [mem_sumZeroSubspace_iff]
    simp only [Pi.sub_apply, Pi.smul_apply, vecDiag_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c]
    field_simp [hd_ne]
    ring

/-- Dimension formula `dim {w : Fin d → ℝ | ∑ i, w i = 0} = d - 1` for `1 ≤ d`. -/
theorem finrank_sum_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ (sumZeroSubspace d) = d - 1 := by
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ i : Fin d, w i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hker : sumZeroSubspace d = LinearMap.ker φ := by
    ext w
    simp [mem_sumZeroSubspace_iff, LinearMap.mem_ker, φ]
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • Pi.single ⟨0, by omega⟩ (1 : ℝ), ?_⟩
    simp [φ, Pi.single_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun, ← hker] at hrank
  omega

/-- Theorem 1.3 (`\label{thm:local-rates}`): at any positive equilibrium `vecDiag d s` solving
`IsBalanceSolution E N d β s` (`1 ≤ N`, `1 ≤ d`, `0 < β`), `chamberFlowVec E N d β` is Fréchet
differentiable at `vecDiag d s` with Jacobian matrix
`-(N : ℝ) * s ^ (2 - 2 / N) • (H_E - β⁻¹ • H_S)`. -/
theorem hasFDerivAt_chamberFlowVec_vecDiag {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceSolution E N d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0)) :
    HasFDerivAt (chamberFlowVec E N d β)
      (((-(N : ℝ) * s ^ (2 - (2 : ℝ) / N)) •
        (spectralEnergyHessian E d (vecDiag d s) -
          β⁻¹ • entropyEuclideanHessian N d (vecDiag d s))).mulVecLin.toContinuousLinearMap)
      (vecDiag d s) := by
  let U : Set (Fin d → ℝ) := {τ | ∀ i, 0 < τ i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, {τ : Fin d → ℝ | 0 < τ i} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hpos_vec : ∀ i : Fin d, 0 < vecDiag d s i := fun _ ↦ by simpa using hs
  have hg_diff : Differentiable ℝ E.g := hg_c2.differentiable (by norm_num)
  have hf_diffAt : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f x := fun x hx ↦
    (hf_c2.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)
  have hfderiv_F_eq : ∀ τ ∈ U, fderiv ℝ (freeEnergyChamber E N d β) τ =
      fderiv ℝ E.evalChamber τ - β⁻¹ • fderiv ℝ (dlnEntropyChamber N d) τ := fun τ hτ ↦ by
    have hE := hasFDerivAt_evalChamber (hg_diff _) fun k ↦ hf_diffAt _ (hτ k)
    have hS := (hasFDerivAt_dlnEntropyChamber hN hτ).const_smul β⁻¹
    have hF := (hE.sub hS).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ freeEnergyChamber_def E N d β y)
    rw [hF.fderiv, hE.fderiv, ← hS.fderiv]
    congr 1
    exact fderiv_const_smul (hasFDerivAt_dlnEntropyChamber hN hτ).differentiableAt β⁻¹
  let H_F : Matrix (Fin d) (Fin d) ℝ :=
    spectralEnergyHessian E d (vecDiag d s) - β⁻¹ • entropyEuclideanHessian N d (vecDiag d s)
  let J : Matrix (Fin d) (Fin d) ℝ := (-(N : ℝ) * s ^ (2 - (2 : ℝ) / N)) • H_F
  have hE2 := hasFDerivAt_fderiv_evalChamber hg_c2 hf_c2 hpos_vec
  have hS2 := hasFDerivAt_fderiv_dlnEntropyChamber hN hpos_vec
  have hF2 : HasFDerivAt (fderiv ℝ (freeEnergyChamber E N d β))
      (fderiv ℝ (fderiv ℝ E.evalChamber) (vecDiag d s) -
        β⁻¹ • fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) (vecDiag d s)) (vecDiag d s) := by
    have hsub := hE2.sub (hS2.const_smul β⁻¹)
    rw [← hE2.fderiv, ← hS2.fderiv] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hpos_vec)
      hfderiv_F_eq)
  have hHerm_E := isHermitian_spectralEnergyHessian hg_c2 hf_c2 hpos_vec
  have hHerm_S := isHermitian_entropyEuclideanHessian hN hpos_vec
  have hcoord : ∀ i : Fin d, HasFDerivAt (fun τ : Fin d → ℝ ↦ chamberFlowRHS E N d β τ i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
        J.mulVecLin.toContinuousLinearMap) (vecDiag d s) := by
    intro i
    have hα_diff : DifferentiableAt ℝ (fun τ : Fin d → ℝ ↦
        -(N : ℝ) * (τ i) ^ (2 - (2 : ℝ) / N)) (vecDiag d s) := by
      have hne : vecDiag d s i ≠ 0 := by rw [vecDiag_apply]; exact hs.ne'
      have hpow := (Real.hasDerivAt_rpow_const (p := 2 - (2 : ℝ) / N)
        (Or.inl hne)).const_mul (-(N : ℝ))
      have hcomp := hpow.comp_hasFDerivAt (vecDiag d s)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
      exact (hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableAt
    have hg_zero : fderiv ℝ (freeEnergyChamber E N d β) (vecDiag d s) (Pi.single i 1) = 0 := by
      rw [partial_freeEnergyChamber_eq hN β hpos_vec (hg_diff _)
        (fun k ↦ hf_diffAt _ (hpos_vec k)) i]
      simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hd,
        Nat.cast_one, rN_self]
      rw [(isBalanceSolution_iff E N d β s).mp hsol]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hβ.ne', hs.ne', hN0]
      ring
    have hg_fderiv : HasFDerivAt
        (fun τ : Fin d → ℝ ↦ fderiv ℝ (freeEnergyChamber E N d β) τ (Pi.single i 1))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
          H_F.mulVecLin.toContinuousLinearMap) (vecDiag d s) := by
      have hev := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp
        (vecDiag d s) hF2
      refine hev.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, sub_apply,
        smul_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, H_F, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [fderiv_fderiv_evalChamber_apply, fderiv_fderiv_dlnEntropyChamber_apply]
      have hE_sum : (∑ a : Fin d, ∑ b : Fin d,
          spectralEnergyHessian E d (vecDiag d s) a b * v a *
            (Pi.single i (1 : ℝ) : Fin d → ℝ) b) =
          ∑ a : Fin d, spectralEnergyHessian E d (vecDiag d s) i a * v a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one]
          have hsym := congrFun (congrFun hHerm_E.eq a) i
          simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
          rw [hsym]
        · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hS_sum : (∑ a : Fin d, ∑ b : Fin d,
          entropyEuclideanHessian N d (vecDiag d s) a b * v a *
            (Pi.single i (1 : ℝ) : Fin d → ℝ) b) =
          ∑ a : Fin d, entropyEuclideanHessian N d (vecDiag d s) i a * v a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one]
          have hsym := congrFun (congrFun hHerm_S.eq a) i
          simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
          rw [hsym]
        · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hE_sum, hS_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hprod := hα_diff.hasFDerivAt.mul hg_fderiv
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
      chamberFlowRHS_apply E N d β τ i)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, vecDiag_apply, hg_zero,
      zero_smul, add_zero, smul_eq_mul, J, Matrix.smul_mulVec, Pi.smul_apply]
  exact ((hasFDerivAt_pi.mpr hcoord).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ funext (chamberFlowVec_apply E N d β τ))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      ext i
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, J, H_F])

/-- Theorem 1.3 (`\label{thm:local-rates}`): `vecDiag d 1` is an eigenvector of the linearized
chamber flow Jacobian with eigenvalue `rhoOne E N d β s`. -/
theorem linearizedChamberFlow_mulVec_ones {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) (β s : ℝ) (hs : 0 < s) (hg_c2 : ContDiff ℝ 2 E.g)
    (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0)) :
    ((-(N : ℝ) * s ^ (2 - (2 : ℝ) / N)) •
      (spectralEnergyHessian E d (vecDiag d s) -
        β⁻¹ • entropyEuclideanHessian N d (vecDiag d s))) *ᵥ vecDiag d 1 =
      rhoOne E N d β s • vecDiag d 1 := by
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    spectralEnergyHessian_vecDiag_mulVec_ones hd hg_c2 hf_c2 hs,
    entropyEuclideanHessian_vecDiag_mulVec_ones hN hd hs, smul_smul, ← sub_smul, smul_smul,
    ← rhoOne_def]

/-- Theorem 1.3 (`\label{thm:local-rates}`): every `w` with `∑ i, w i = 0` is an eigenvector of
the linearized chamber flow Jacobian with eigenvalue `rhoPerp E N d β s`. -/
theorem linearizedChamberFlow_mulVec_of_sum_eq_zero {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) (β s : ℝ) (hs : 0 < s) (hg_c2 : ContDiff ℝ 2 E.g)
    (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0)) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    ((-(N : ℝ) * s ^ (2 - (2 : ℝ) / N)) •
      (spectralEnergyHessian E d (vecDiag d s) -
        β⁻¹ • entropyEuclideanHessian N d (vecDiag d s))) *ᵥ w =
      rhoPerp E N d β s • w := by
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    spectralEnergyHessian_vecDiag_mulVec_of_sum_eq_zero hg_c2 hf_c2 hs hw,
    entropyEuclideanHessian_vecDiag_mulVec_of_sum_eq_zero hN hd hs hw, smul_smul, ← sub_smul,
    smul_smul, ← rhoPerp_def]

/-! ### 4. Explicit Rates and Rate-Limiting Comparison (Remarks 6.7–6.8) -/

/-- Remark 6.7 (`\label{eq:rho-1-explicit}`): explicit form of `rhoOne E N d β s` in `(N, d, β)`
for `1 ≤ N`, `0 < β`, `0 < s`. -/
theorem rhoOne_eq_explicit (E : SpectralEnergy) {N : ℕ} (hN : 1 ≤ N) (d : ℕ)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    rhoOne E N d β s =
      -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) * thetaOneEnergy E d s -
        (N : ℝ) * s ^ (-(2 : ℝ) / N) * (((d : ℝ) - 1) / (2 * β) * (1 - 1 / (N : ℝ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow : s ^ (2 - (2 : ℝ) / N) / s ^ 2 = s ^ (-(2 : ℝ) / N) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_sub hs]
    congr 1
    ring
  rw [rhoOne_def, euclThetaOneEntropy_def, qStar_add_pStar hN hs.ne']
  calc
    -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) *
        (thetaOneEnergy E d s -
          β⁻¹ * (((d : ℝ) - 1) * (-(1 / (2 * s ^ 2)) * (1 - 1 / (N : ℝ)))))
        = -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) * thetaOneEnergy E d s -
            (N : ℝ) * (s ^ (2 - (2 : ℝ) / N) / s ^ 2) *
              (((d : ℝ) - 1) / (2 * β) * (1 - 1 / (N : ℝ))) := by
          field_simp [hβ.ne', hs.ne', hN0]; ring
    _ = _ := by rw [hrpow]

/-- Remark 6.7 (`\label{eq:rho-perp-explicit}`): explicit form of `rhoPerp E N d β s` in
`(N, d, β)` for `1 ≤ N`, `0 < β`, `0 < s`. -/
theorem rhoPerp_eq_explicit (E : SpectralEnergy) {N : ℕ} (hN : 1 ≤ N) (d : ℕ)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    rhoPerp E N d β s =
      -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) * thetaPerpEnergy E d s -
        (N : ℝ) * s ^ (-(2 : ℝ) / N) *
          ((1 / (6 * β)) * (2 * (d : ℝ) - 3 - 3 * ((d : ℝ) - 1) / (N : ℝ) +
            (d : ℝ) / (N : ℝ) ^ 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow : s ^ (2 - (2 : ℝ) / N) / s ^ 2 = s ^ (-(2 : ℝ) / N) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_sub hs]
    congr 1
    ring
  have hθ : euclThetaPerpEntropy N d s =
      -(1 / (6 * s ^ 2)) *
        (2 * (d : ℝ) - 3 - 3 * ((d : ℝ) - 1) / (N : ℝ) + (d : ℝ) / (N : ℝ) ^ 2) := by
    rw [euclThetaPerpEntropy_def, qStar_def, pStar_def]
    field_simp [hs.ne', hN0]
    ring
  rw [rhoPerp_def, hθ]
  calc
    -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) *
        (thetaPerpEnergy E d s -
          β⁻¹ * (-(1 / (6 * s ^ 2)) *
            (2 * (d : ℝ) - 3 - 3 * ((d : ℝ) - 1) / (N : ℝ) + (d : ℝ) / (N : ℝ) ^ 2)))
        = -(N : ℝ) * s ^ (2 - (2 : ℝ) / N) * thetaPerpEnergy E d s -
            (N : ℝ) * (s ^ (2 - (2 : ℝ) / N) / s ^ 2) *
              ((1 / (6 * β)) *
                (2 * (d : ℝ) - 3 - 3 * ((d : ℝ) - 1) / (N : ℝ) + (d : ℝ) / (N : ℝ) ^ 2)) := by
          field_simp [hβ.ne', hs.ne', hN0]; ring
    _ = _ := by rw [hrpow]

/-- Remark 6.8 (`\label{eq:slow-rate-ineq}`): whenever `0 ≤ g''(d f(s))`,
`thetaPerpEnergy E d s ≤ thetaOneEnergy E d s`. -/
theorem thetaPerpEnergy_le_thetaOneEnergy {E : SpectralEnergy} {d : ℕ} {s : ℝ}
    (hg2 : 0 ≤ iteratedDeriv 2 E.g ((d : ℝ) * E.f s)) :
    thetaPerpEnergy E d s ≤ thetaOneEnergy E d s := by
  rw [thetaPerpEnergy_def, thetaOneEnergy_def, h1Energy_def, h2Energy_def]
  have hdiff : 0 ≤ (d : ℝ) * (iteratedDeriv 2 E.g ((d : ℝ) * E.f s) * deriv E.f s ^ 2) :=
    mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hg2 (sq_nonneg _))
  linarith

/-- Remark 6.8 (`\label{eq:slow-rate-ineq}`): for `2 ≤ N`, `2 ≤ d`, and `0 < s`,
`euclThetaOneEntropy N d s < euclThetaPerpEntropy N d s`. -/
theorem euclThetaOneEntropy_lt_euclThetaPerpEntropy {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    euclThetaOneEntropy N d s < euclThetaPerpEntropy N d s := by
  rw [euclThetaOneEntropy_def, euclThetaPerpEntropy_def]
  have hp : pStar N s < 0 := pStar_neg hN hs
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : 0 < -(d : ℝ) * pStar N s := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hd_pos) hp
  linarith

private lemma euclThetaPerpEntropy_nonpos {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    euclThetaPerpEntropy N d s ≤ 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrew : euclThetaPerpEntropy N d s =
      -((2 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1) * (d : ℝ) - 3 * (N : ℝ) * ((N : ℝ) - 1)) /
        (6 * s ^ 2 * (N : ℝ) ^ 2) := by
    rw [euclThetaPerpEntropy_def, qStar_def, pStar_def]
    field_simp [hs.ne', hN0]
    ring
  rw [hrew]
  have hcoeff : 0 < 2 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1 := by nlinarith
  have hnum : 0 ≤ (2 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1) * (d : ℝ) -
      3 * (N : ℝ) * ((N : ℝ) - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hd_real hcoeff.le
    nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (by positivity)

private lemma euclThetaPerpEntropy_neg {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    (hNd : (N, d) ≠ (2, 2)) {s : ℝ} (hs : 0 < s) :
    euclThetaPerpEntropy N d s < 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : euclThetaPerpEntropy N d s =
      -((2 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1) * (d : ℝ) - 3 * (N : ℝ) * ((N : ℝ) - 1)) /
        (6 * s ^ 2 * (N : ℝ) ^ 2) := by
    rw [euclThetaPerpEntropy_def, qStar_def, pStar_def]
    field_simp [hs.ne', hN0]
    ring
  rw [hrew]
  have hnum : 0 < (2 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1) * (d : ℝ) -
      3 * (N : ℝ) * ((N : ℝ) - 1) := by
    by_cases hN2 : N = 2
    · subst hN2
      have hd3 : 3 ≤ d := by
        by_contra hlt
        exact hNd (Prod.ext rfl (by omega))
      have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      norm_num
      linarith
    · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hcoeff : 0 < 2 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left hd_real hcoeff.le
      nlinarith
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (by positivity)

private lemma iteratedDeriv_two_nonneg_of_convexOn {φ : ℝ → ℝ} {S : Set ℝ}
    (hconv : ConvexOn ℝ S φ) (hS : IsOpen S) {x : ℝ} (hx : x ∈ S)
    (hφ : ContDiffAt ℝ 2 φ x) (hdiff : ∀ y ∈ S, DifferentiableAt ℝ φ y) :
    0 ≤ iteratedDeriv 2 φ x := by
  have hmono : MonotoneOn (deriv φ) S := hconv.monotoneOn_deriv hdiff
  have hd : HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := hasDerivAt_deriv_of_contDiffAt hφ
  have htend := hd.tendsto_slope_zero_right
  have hnhds : {t : ℝ | x + t ∈ S} ∈ 𝓝 (0 : ℝ) :=
    (continuousAt_const.add continuousAt_id).preimage_mem_nhds (by simpa using hS.mem_nhds hx)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (deriv φ (x + t) - deriv φ x) := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t hxt ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hle : x ≤ x + t := by linarith
    have hderiv_le : deriv φ x ≤ deriv φ (x + t) := hmono hx hxt hle
    rw [smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr ht_pos).le (sub_nonneg.mpr hderiv_le)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev

/-- Remark 6.8 (`\label{eq:slow-rate-ineq}`): under `2 ≤ N`, `2 ≤ d`, `0 < β`, `0 < s`,
`0 ≤ g''(d f(s))`, `0 ≤ θ_⊥(E)`, and either `(N, d) ≠ (2, 2)` or `0 < θ_⊥(E)`, the radial rate
strictly precedes the anisotropy rate: `ρ_1 < ρ_⊥ < 0`. -/
theorem rhoOne_lt_rhoPerp {E : SpectralEnergy} {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (hg2 : 0 ≤ iteratedDeriv 2 E.g ((d : ℝ) * E.f s))
    (hperp : 0 ≤ thetaPerpEnergy E d s)
    (hstrict : (N, d) ≠ (2, 2) ∨ 0 < thetaPerpEnergy E d s) :
    rhoOne E N d β s < rhoPerp E N d β s ∧ rhoPerp E N d β s < 0 := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpref : 0 < (N : ℝ) * s ^ (2 - (2 : ℝ) / N) :=
    mul_pos hNpos (Real.rpow_pos_of_pos hs _)
  have hE_le := thetaPerpEnergy_le_thetaOneEnergy hg2
  have hS_lt := euclThetaOneEntropy_lt_euclThetaPerpEntropy hN hd hs
  have hgap : thetaPerpEnergy E d s - β⁻¹ * euclThetaPerpEntropy N d s <
      thetaOneEnergy E d s - β⁻¹ * euclThetaOneEntropy N d s := by
    have h1 : β⁻¹ * euclThetaOneEntropy N d s < β⁻¹ * euclThetaPerpEntropy N d s :=
      mul_lt_mul_of_pos_left hS_lt (inv_pos.mpr hβ)
    linarith
  have hlt : rhoOne E N d β s < rhoPerp E N d β s := by
    rw [rhoOne_def, rhoPerp_def]
    have hmul := mul_lt_mul_of_pos_left hgap hpref
    linarith
  have hperp_pos : 0 < thetaPerpEnergy E d s - β⁻¹ * euclThetaPerpEntropy N d s := by
    rcases hstrict with hNd | hE_pos
    · have hS_neg := euclThetaPerpEntropy_neg hN hd hNd hs
      have h2 : β⁻¹ * euclThetaPerpEntropy N d s < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.mpr hβ) hS_neg
      linarith
    · have hS_nonpos := euclThetaPerpEntropy_nonpos hN hd hs
      have h2 : β⁻¹ * euclThetaPerpEntropy N d s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hβ).le hS_nonpos
      linarith
  have hneg : rhoPerp E N d β s < 0 := by
    rw [rhoPerp_def]
    have hmul := mul_pos hpref hperp_pos
    linarith
  exact ⟨hlt, hneg⟩

/-- Remark 6.8 (`\label{eq:slow-rate-ineq}`), `C²` version: for any `E : SpectralEnergy` with
`ConvexOn ℝ Set.univ E.g`, `ContDiff ℝ 2 E.g`, and `ContDiffOn ℝ 2 E.f (Set.Ioi 0)`, if
`(N, d) ≠ (2, 2)` or `0 < thetaPerpEnergy E d s`, then `ρ_1 < ρ_⊥ < 0`. -/
theorem rhoOne_lt_rhoPerp_of_contDiff {E : SpectralEnergy} {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_c2 : ContDiff ℝ 2 E.g)
    (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    (hstrict : (N, d) ≠ (2, 2) ∨ 0 < thetaPerpEnergy E d s) :
    rhoOne E N d β s < rhoPerp E N d β s ∧ rhoPerp E N d β s < 0 := by
  have hg_diff : Differentiable ℝ E.g := hg_c2.differentiable (by norm_num)
  have hf_diff : ∀ y ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f y := fun y hy ↦
    (hf_c2.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)
  have hg2 : 0 ≤ iteratedDeriv 2 E.g ((d : ℝ) * E.f s) :=
    iteratedDeriv_two_nonneg_of_convexOn hg_conv isOpen_univ (Set.mem_univ _)
      hg_c2.contDiffAt fun y _ ↦ hg_diff y
  have hf2 : 0 ≤ iteratedDeriv 2 E.f s :=
    iteratedDeriv_two_nonneg_of_convexOn E.f_convex isOpen_Ioi hs
      (hf_c2.contDiffAt (isOpen_Ioi.mem_nhds hs)) hf_diff
  have hperp : 0 ≤ thetaPerpEnergy E d s := by
    rw [thetaPerpEnergy_def, h1Energy_def, h2Energy_def]
    have hg1 : 0 ≤ deriv E.g ((d : ℝ) * E.f s) := E.g_mono.deriv_nonneg
    have hmul := mul_nonneg hg1 hf2
    linarith
  exact rhoOne_lt_rhoPerp hN hd hβ hs hg2 hperp hstrict

end Papers.arxiv_2512_06137
