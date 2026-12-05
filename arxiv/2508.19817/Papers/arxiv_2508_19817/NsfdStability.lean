module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. O. Tijani, I. Ghosh, S. D. Oloniiju, H.
   O. Fatoyinbo, "Disrupting the scammer lifecycle: A dynamically-consistent numerical analysis
   of a compartment model for scam-victim dynamics", arXiv:2508.19817,
   https://arxiv.org/abs/2508.19817. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19817.NsfdScheme
public import PaperLib.Dynamics.DifferenceEquation.Stability

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NSFD Scam-Free Equilibrium Invariance and Threshold Schur Stability

This module formalizes Proposition 4.2 of Tijani, Ghosh, Oloniiju, and Fatoyinbo
(`arXiv:2508.19817`), establishing invariance of the scam-free equilibrium (SFE)
$\phi_0 = (N, 0, 0, 0, 0)$ under the NSFD scheme and proving that the discrete scheme is locally
asymptotically stable on the infected-recovered subspace for every step size $h > 0$ if and only
if $\mathcal{R}_0 < 1$ and $\mu + \lambda > \delta$:

- `nsfdStep_sfe`, `nsfdOrbit_sfe`: invariance of $\phi_0 = (N, 0, 0, 0, 0)$ under single and
  iterated NSFD steps (Proposition 4.2(i)).
- `nsfdSfeJacobian`, `hasFDerivAt_nsfdStep_sfe`, `nsfdSfeInfectedSubmatrix`,
  `charpoly_nsfdSfeJacobian`: explicit $5 \times 5$ Jacobian of `nsfdStep p h` at $\phi_0$ and
  factorization of its characteristic polynomial into $(X - 1)^2$,
  $X - \frac{1}{1 + \theta(h)\sigma}$, and the $2 \times 2$ infected submatrix characteristic
  polynomial.
- `isSchurStable_nsfdSfeInfectedSubmatrix_iff`: Jury–Schur–Cohn threshold equivalence showing that
  the $2 \times 2$ infected submatrix is Schur stable for every $h > 0$ if and only if
  $\mathcal{R}_0 < 1$ and $\delta < \mu + \lambda$ (Proposition 4.2(ii)).
- `nsfdSfeReducedJacobian`, `isSchurStable_nsfdSfeReducedJacobian`,
  `nsfdInfectedReducedStep`, `isDiscreteLocallyAsymptoticallyStable_nsfdInfectedReduced`:
  Poincaré–Lyapunov discrete-time local asymptotic stability of the reduced `(V, R, A_s)` slice
  map at `0`.

## Main declarations

- `Papers.arxiv_2508_19817.nsfdStep_sfe`, `Papers.arxiv_2508_19817.nsfdOrbit_sfe`.
- `Papers.arxiv_2508_19817.nsfdSfeJacobian`, `Papers.arxiv_2508_19817.hasFDerivAt_nsfdStep_sfe`,
  `Papers.arxiv_2508_19817.nsfdSfeInfectedSubmatrix`,
  `Papers.arxiv_2508_19817.charpoly_nsfdSfeJacobian`.
- `Papers.arxiv_2508_19817.isSchurStable_nsfdSfeInfectedSubmatrix_iff`.
- `Papers.arxiv_2508_19817.nsfdSfeReducedJacobian`,
  `Papers.arxiv_2508_19817.isSchurStable_nsfdSfeReducedJacobian`,
  `Papers.arxiv_2508_19817.nsfdInfectedReducedStep`,
  `Papers.arxiv_2508_19817.isDiscreteLocallyAsymptoticallyStable_nsfdInfectedReduced`.

## Source correspondence

- `scammain.tex` (`arXiv:2508.19817`):
  - Section 4.2.2, Proposition 4.2(i) (`\label{gas+nsfd}`, lines 614–618):
    `nsfdStep_sfe`, `nsfdOrbit_sfe`.
  - Section 4.2.2, Proposition 4.2(ii) (`\label{gas+nsfd}`, lines 619–620):
    `nsfdSfeJacobian`, `hasFDerivAt_nsfdStep_sfe`, `nsfdSfeInfectedSubmatrix`,
    `charpoly_nsfdSfeJacobian`, `isSchurStable_nsfdSfeInfectedSubmatrix_iff`,
    `isDiscreteLocallyAsymptoticallyStable_nsfdInfectedReduced` (the two unit eigenvalues
    $z_1 = z_2 = 1$ from $(X - 1)^2$ correspond to the two-dimensional invariant continuum of
    scam-free states $(S^*, 0, 0, 0, R_s^*)$, so asymptotic stability holds on the transversal
    $(V, R, A_s)$ subspace).
-/

public section

namespace Papers.arxiv_2508_19817

open Filter
open scoped Topology Matrix

/-- **Proposition 4.2 (i) (Single-step SFE invariance)**: $\phi_0 = (N, 0, 0, 0, 0)$ is a fixed
point of `nsfdStep p h` for every $N, h \in \mathbb{R}$. -/
@[simp]
theorem nsfdStep_sfe (p : Params) (h N : ℝ) : nsfdStep p h (sfe N) = sfe N := by
  ext i; fin_cases i <;> simp

/-- **Proposition 4.2 (i) (Orbit SFE invariance)**: `nsfdOrbit p h (sfe N) k = sfe N` for all
$k \in \mathbb{N}$. -/
@[simp]
theorem nsfdOrbit_sfe (p : Params) (h N : ℝ) (k : ℕ) : nsfdOrbit p h (sfe N) k = sfe N := by
  induction k with
  | zero => simp
  | succ k ih => rw [nsfdOrbit_succ, ih, nsfdStep_sfe]

/-- Explicit $5 \times 5$ Jacobian matrix $J_{\mathrm{NSFD}}(\phi_0)$ of `nsfdStep p h` at the
scam-free equilibrium $\phi_0 = (N, 0, 0, 0, 0)$. -/
noncomputable def nsfdSfeJacobian (p : Params) (h N : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let θ := scamNsfdDenom p h
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 2 => θ * p.σ
    | 0, 3 => -(θ * p.β * N)
    | 1, 1 => 1 / (1 + θ * (p.γ + p.ψ))
    | 1, 3 => (θ * p.β * N) / (1 + θ * (p.γ + p.ψ))
    | 2, 1 => (θ * p.γ) / (1 + θ * p.σ)
    | 2, 2 => 1 / (1 + θ * p.σ)
    | 3, 1 => (θ * p.ψ) / (1 + θ * (p.μ + p.lam))
    | 3, 3 => (1 + θ * p.δ) / (1 + θ * (p.μ + p.lam))
    | 4, 3 => θ * p.lam
    | 4, 4 => 1
    | _, _ => 0

/-- Entrywise evaluation of `nsfdSfeJacobian`. -/
@[simp]
theorem nsfdSfeJacobian_apply (p : Params) (h N : ℝ) (i j : Fin 5) :
    nsfdSfeJacobian p h N i j =
      let θ := scamNsfdDenom p h
      match i, j with
      | 0, 0 => 1
      | 0, 2 => θ * p.σ
      | 0, 3 => -(θ * p.β * N)
      | 1, 1 => 1 / (1 + θ * (p.γ + p.ψ))
      | 1, 3 => (θ * p.β * N) / (1 + θ * (p.γ + p.ψ))
      | 2, 1 => (θ * p.γ) / (1 + θ * p.σ)
      | 2, 2 => 1 / (1 + θ * p.σ)
      | 3, 1 => (θ * p.ψ) / (1 + θ * (p.μ + p.lam))
      | 3, 3 => (1 + θ * p.δ) / (1 + θ * (p.μ + p.lam))
      | 4, 3 => θ * p.lam
      | 4, 4 => 1
      | _, _ => 0 := by
  dsimp [nsfdSfeJacobian]; rfl

/-- Fréchet differentiability of `nsfdStep p h` at `sfe N` with Jacobian matrix
`nsfdSfeJacobian p h N`. -/
theorem hasFDerivAt_nsfdStep_sfe (p : Params) {h : ℝ} (hh : 0 < h)
    (hpos : 0 < p.σ + p.μ + p.γ + p.lam + p.ψ) (N : ℝ) :
    HasFDerivAt (nsfdStep p h)
      (LinearMap.toContinuousLinearMap (nsfdSfeJacobian p h N).mulVecLin) (sfe N) := by
  have _ := scamNsfdDenom_pos p hpos hh
  set θ := scamNsfdDenom p h
  have hden0 : 1 + θ * p.β * sfe N 3 ≠ 0 := by simp
  let proj (j : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j
  have hproj (j : Fin 5) : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x j) (proj j) (sfe N) :=
    (proj j).hasFDerivAt
  have hc0 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ nsfdStep p h x 0)
      (((1 : ℝ) ^ 2)⁻¹ •
        ((1 : ℝ) • (proj 0 + (θ * p.σ) • proj 2) - N • ((θ * p.β) • proj 3))) (sfe N) := by
    have hnum : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 0 + θ * p.σ * x 2)
        (proj 0 + (θ * p.σ) • proj 2) (sfe N) :=
      (hproj 0).add ((hproj 2).const_mul (θ * p.σ))
    have hden : HasFDerivAt (fun x : Fin 5 → ℝ ↦ 1 + θ * p.β * x 3)
        ((θ * p.β) • proj 3) (sfe N) := by
      convert (hasFDerivAt_const (1 : ℝ) (sfe N)).add ((hproj 3).const_mul (θ * p.β)) using 1
      simp
    have hinv : HasFDerivAt (fun x : Fin 5 → ℝ ↦ (1 + θ * p.β * x 3)⁻¹)
        (-((1 : ℝ) ^ 2)⁻¹ • ((θ * p.β) • proj 3)) (sfe N) := by
      have hcomp := (hasDerivAt_inv hden0).comp_hasFDerivAt (sfe N) hden
      have hden_val : 1 + θ * p.β * sfe N 3 = 1 := by simp
      rw [hden_val] at hcomp; exact hcomp
    have hmul := hnum.mul hinv
    have hnum_val : sfe N 0 + θ * p.σ * sfe N 2 = N := by simp
    have hinv_val : (1 + θ * p.β * sfe N 3)⁻¹ = (1 : ℝ) := by simp
    rw [hnum_val, hinv_val] at hmul
    convert hmul using 1
    · ext x; simp [nsfdStep_apply_zero, div_eq_mul_inv, θ]
    · ext v; simp; ring
  have hc1 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ nsfdStep p h x 1)
      ((1 + θ * p.γ + θ * p.ψ)⁻¹ •
        (proj 1 + (θ * p.β) • (sfe N 0 • proj 3 + sfe N 3 • proj 0))) (sfe N) := by
    have hmul := (hproj 0).mul (hproj 3)
    have hnum : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 1 + θ * p.β * x 0 * x 3)
        (proj 1 + (θ * p.β) • (sfe N 0 • proj 3 + sfe N 3 • proj 0)) (sfe N) := by
      convert (hproj 1).add (hmul.const_mul (θ * p.β)) using 1
      ext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
    convert hnum.const_mul (1 + θ * p.γ + θ * p.ψ)⁻¹ using 1
    ext x; simp [nsfdStep_apply_one, div_eq_inv_mul, θ]
  have hc2 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ nsfdStep p h x 2)
      ((1 + θ * p.σ)⁻¹ • (proj 2 + (θ * p.γ) • proj 1)) (sfe N) := by
    have hnum := (hproj 2).add ((hproj 1).const_mul (θ * p.γ))
    convert hnum.const_mul (1 + θ * p.σ)⁻¹ using 1
    ext x; simp [nsfdStep_apply_two, div_eq_inv_mul, θ]
  have hc3 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ nsfdStep p h x 3)
      ((1 + θ * (p.μ + p.lam))⁻¹ •
        ((1 + θ * p.δ) • proj 3 + (θ * p.ψ) • proj 1)) (sfe N) := by
    have hterm1 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 3 * (1 + θ * p.δ))
        ((1 + θ * p.δ) • proj 3) (sfe N) := by
      convert (hproj 3).const_mul (1 + θ * p.δ) using 1
      ext x; ring
    have hnum := hterm1.add ((hproj 1).const_mul (θ * p.ψ))
    convert hnum.const_mul (1 + θ * (p.μ + p.lam))⁻¹ using 1
    ext x; simp [nsfdStep_apply_three, div_eq_inv_mul, θ]
  have hc4 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ nsfdStep p h x 4)
      (proj 4 + (θ * p.lam) • proj 3) (sfe N) := by
    convert (hproj 4).add ((hproj 3).const_mul (θ * p.lam)) using 1
    ext x; simp [nsfdStep_apply_four, θ]
  have hpi : HasFDerivAt (nsfdStep p h)
      (ContinuousLinearMap.pi fun i : Fin 5 ↦ match i with
        | 0 => (((1 : ℝ) ^ 2)⁻¹ •
            ((1 : ℝ) • (proj 0 + (θ * p.σ) • proj 2) - N • ((θ * p.β) • proj 3)))
        | 1 => ((1 + θ * p.γ + θ * p.ψ)⁻¹ •
            (proj 1 + (θ * p.β) • (sfe N 0 • proj 3 + sfe N 3 • proj 0)))
        | 2 => ((1 + θ * p.σ)⁻¹ • (proj 2 + (θ * p.γ) • proj 1))
        | 3 => ((1 + θ * (p.μ + p.lam))⁻¹ •
            ((1 + θ * p.δ) • proj 3 + (θ * p.ψ) • proj 1))
        | 4 => (proj 4 + (θ * p.lam) • proj 3)) (sfe N) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  convert hpi using 1
  ext v i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, proj, θ] <;> ring

/-- The $2 \times 2$ infected-compartment submatrix $(V, A_s)$ of `nsfdSfeJacobian p h N`. -/
noncomputable def nsfdSfeInfectedSubmatrix (p : Params) (h N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let θ := scamNsfdDenom p h
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / (1 + θ * (p.γ + p.ψ))
    | 0, 1 => (θ * p.β * N) / (1 + θ * (p.γ + p.ψ))
    | 1, 0 => (θ * p.ψ) / (1 + θ * (p.μ + p.lam))
    | 1, 1 => (1 + θ * p.δ) / (1 + θ * (p.μ + p.lam))

/-- Entrywise evaluation of `nsfdSfeInfectedSubmatrix`. -/
@[simp]
theorem nsfdSfeInfectedSubmatrix_apply (p : Params) (h N : ℝ) (i j : Fin 2) :
    nsfdSfeInfectedSubmatrix p h N i j =
      let θ := scamNsfdDenom p h
      match i, j with
      | 0, 0 => 1 / (1 + θ * (p.γ + p.ψ))
      | 0, 1 => (θ * p.β * N) / (1 + θ * (p.γ + p.ψ))
      | 1, 0 => (θ * p.ψ) / (1 + θ * (p.μ + p.lam))
      | 1, 1 => (1 + θ * p.δ) / (1 + θ * (p.μ + p.lam)) := by
  dsimp [nsfdSfeInfectedSubmatrix]; rfl

private lemma det_five_block (x a02 a03 a11 a13 a21 a22 a31 a33 a43 : ℝ) :
    (Matrix.of ![![x - 1, 0, -a02, -a03, 0],
                 ![0, x - a11, 0, -a13, 0],
                 ![0, -a21, x - a22, 0, 0],
                 ![0, -a31, 0, x - a33, 0],
                 ![0, 0, 0, -a43, x - 1]]).det =
      (x - 1) ^ 2 * (x - a22) *
        (Matrix.of ![![x - a11, -a13], ![-a31, x - a33]]).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp_rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove]
  simp; ring

/-- Factorization of the characteristic polynomial of the $5 \times 5$ Jacobian
`nsfdSfeJacobian p h N` into the two unit factors $(X - 1)^2$, the recovered-compartment factor
$X - \frac{1}{1 + \theta(h)\sigma}$, and the characteristic polynomial of the $2 \times 2$
infected submatrix `nsfdSfeInfectedSubmatrix p h N`. -/
theorem charpoly_nsfdSfeJacobian (p : Params) (h N : ℝ) :
    (nsfdSfeJacobian p h N).charpoly =
      (Polynomial.X - 1) ^ 2 *
        (Polynomial.X - Polynomial.C (1 / (1 + scamNsfdDenom p h * p.σ))) *
        (nsfdSfeInfectedSubmatrix p h N).charpoly := by
  refine Polynomial.funext fun x ↦ ?_
  have heval_jac : (nsfdSfeJacobian p h N).charpoly.eval x =
      (Matrix.scalar (Fin 5) x - nsfdSfeJacobian p h N).det := by
    rw [← Matrix.eval_charpoly]
  have heval_sub : (nsfdSfeInfectedSubmatrix p h N).charpoly.eval x =
      (Matrix.scalar (Fin 2) x - nsfdSfeInfectedSubmatrix p h N).det := by
    rw [← Matrix.eval_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, heval_jac, heval_sub]
  set θ := scamNsfdDenom p h
  have hM5 : Matrix.scalar (Fin 5) x - nsfdSfeJacobian p h N =
      Matrix.of ![![x - 1, 0, -(θ * p.σ), -(-(θ * p.β * N)), 0],
                   ![0, x - 1 / (1 + θ * (p.γ + p.ψ)), 0,
                     -((θ * p.β * N) / (1 + θ * (p.γ + p.ψ))), 0],
                   ![0, -((θ * p.γ) / (1 + θ * p.σ)), x - 1 / (1 + θ * p.σ), 0, 0],
                   ![0, -((θ * p.ψ) / (1 + θ * (p.μ + p.lam))), 0,
                     x - (1 + θ * p.δ) / (1 + θ * (p.μ + p.lam)), 0],
                   ![0, 0, 0, -(θ * p.lam), x - 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, nsfdSfeJacobian_apply, θ]
  have hM2 : Matrix.scalar (Fin 2) x - nsfdSfeInfectedSubmatrix p h N =
      Matrix.of ![![x - 1 / (1 + θ * (p.γ + p.ψ)),
                     -((θ * p.β * N) / (1 + θ * (p.γ + p.ψ)))],
                   ![-((θ * p.ψ) / (1 + θ * (p.μ + p.lam))),
                     x - (1 + θ * p.δ) / (1 + θ * (p.μ + p.lam))]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, nsfdSfeInfectedSubmatrix_apply, θ]
  rw [hM5, hM2]
  exact det_five_block x (θ * p.σ) (-(θ * p.β * N)) (1 / (1 + θ * (p.γ + p.ψ)))
    ((θ * p.β * N) / (1 + θ * (p.γ + p.ψ))) ((θ * p.γ) / (1 + θ * p.σ)) (1 / (1 + θ * p.σ))
    ((θ * p.ψ) / (1 + θ * (p.μ + p.lam))) ((1 + θ * p.δ) / (1 + θ * (p.μ + p.lam))) (θ * p.lam)

private lemma nsfdSfeInfectedSubmatrix_identities (p : Params) (h N : ℝ)
    (hd₁ : 1 + scamNsfdDenom p h * (p.γ + p.ψ) ≠ 0)
    (hd₂ : 1 + scamNsfdDenom p h * (p.μ + p.lam) ≠ 0) :
    let θ := scamNsfdDenom p h
    let d₁ := 1 + θ * (p.γ + p.ψ)
    let d₂ := 1 + θ * (p.μ + p.lam)
    let M := nsfdSfeInfectedSubmatrix p h N
    M.det = (1 + θ * p.δ - θ ^ 2 * p.β * p.ψ * N) / (d₁ * d₂) ∧
      d₁ * d₂ * (1 - M.trace + M.det) =
        θ ^ 2 * ((p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N) ∧
      d₁ * d₂ * (1 + M.trace + M.det) =
        4 + 2 * θ * (p.γ + p.ψ) + 2 * θ * (p.μ + p.lam + p.δ) +
          θ ^ 2 * (p.γ + p.ψ) * (p.μ + p.lam + p.δ) - θ ^ 2 * (p.β * p.ψ * N) := by
  dsimp only
  set θ := scamNsfdDenom p h
  set d₁ : ℝ := 1 + θ * (p.γ + p.ψ)
  set d₂ : ℝ := 1 + θ * (p.μ + p.lam)
  set M := nsfdSfeInfectedSubmatrix p h N
  have htr : M.trace = 1 / d₁ + (1 + θ * p.δ) / d₂ := by
    simp [M, Matrix.trace, Fin.sum_univ_two, d₁, d₂, θ]
  have hdet : M.det = (1 + θ * p.δ - θ ^ 2 * p.β * p.ψ * N) / (d₁ * d₂) := by
    rw [Matrix.det_fin_two]; simp only [M, nsfdSfeInfectedSubmatrix_apply, d₁, d₂, θ]
    field_simp [hd₁, hd₂]
  refine ⟨hdet, ?_, ?_⟩
  · rw [htr, hdet]; field_simp [hd₁, hd₂]; dsimp only [d₁, d₂]; ring
  · rw [htr, hdet]; field_simp [hd₁, hd₂]; dsimp only [d₁, d₂]; ring

private lemma isSchurStable_nsfdSfeInfectedSubmatrix_of_lt (p : Params) {h : ℝ} (hh : 0 < h)
    (hpos : 0 < p.σ + p.μ + p.γ + p.lam + p.ψ) (hγψ : 0 < p.γ + p.ψ)
    {N : ℝ} (hN : 0 ≤ N) (hR0 : basicReproNum p N < 1) (hδ_lt : p.δ < p.μ + p.lam) :
    (nsfdSfeInfectedSubmatrix p h N).IsSchurStable := by
  have hβ := p.hβ; have hψ := p.hψ; have hδ := p.hδ; have hμ := p.hμ; have hlam := p.hlam
  set θ := scamNsfdDenom p h
  have hθ : 0 < θ := scamNsfdDenom_pos p hpos hh
  set d₁ : ℝ := 1 + θ * (p.γ + p.ψ); set d₂ : ℝ := 1 + θ * (p.μ + p.lam)
  have hd₁ : 0 < d₁ := by positivity
  have hd₂ : 0 < d₂ := by positivity
  have hd₁₂ : 0 < d₁ * d₂ := mul_pos hd₁ hd₂
  have hsub_pos : 0 < p.μ + p.lam - p.δ := sub_pos.mpr hδ_lt
  have hprod_pos : 0 < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) := mul_pos hγψ hsub_pos
  have hR0_mul : p.β * p.ψ * N < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) := by
    rwa [basicReproNum_def, div_lt_one hprod_pos] at hR0
  have hnum_nn : 0 ≤ p.β * p.ψ * N := by positivity
  obtain ⟨hdet, hc1_eq, hc2_eq⟩ := nsfdSfeInfectedSubmatrix_identities p h N hd₁.ne' hd₂.ne'
  set M := nsfdSfeInfectedSubmatrix p h N
  have hbound1 : θ ^ 2 * (p.β * p.ψ * N) < θ ^ 2 * ((p.γ + p.ψ) * (p.μ + p.lam - p.δ)) :=
    mul_lt_mul_of_pos_left hR0_mul (sq_pos_of_pos hθ)
  have hbound2 : θ ^ 2 * (p.β * p.ψ * N) < θ ^ 2 * ((p.γ + p.ψ) * (p.μ + p.lam)) :=
    hbound1.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hγψ.le) (sq_nonneg θ))
  rw [Matrix.isSchurStable_fin_two_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine pos_of_mul_pos_right ?_ hd₁₂.le
    rw [hc1_eq]; nlinarith [sq_pos_of_pos hθ]
  · refine pos_of_mul_pos_right ?_ hd₁₂.le
    rw [hc2_eq]
    have h1 : 0 ≤ θ * (p.γ + p.ψ) := by positivity
    have h2 : 0 ≤ θ * (p.μ + p.lam + p.δ) := by positivity
    have h3 : 0 ≤ θ ^ 2 * (p.γ + p.ψ) * p.δ := by positivity
    nlinarith
  · rw [hdet, abs_lt]
    refine ⟨(lt_div_iff₀ hd₁₂).mpr ?_, (div_lt_iff₀ hd₁₂).mpr ?_⟩
    · dsimp only [d₁, d₂]
      have h1 : 0 ≤ θ * (p.γ + p.ψ) := by positivity
      have h2 : 0 ≤ θ * (p.μ + p.lam + p.δ) := by positivity
      nlinarith
    · dsimp only [d₁, d₂]
      have h1 : 0 < θ * (p.γ + p.ψ) := mul_pos hθ hγψ
      have h2 : 0 < θ * (p.μ + p.lam - p.δ) := mul_pos hθ hsub_pos
      have h3 : 0 ≤ θ ^ 2 * (p.γ + p.ψ) * (p.μ + p.lam) := by positivity
      have h4 : 0 ≤ θ ^ 2 * p.β * p.ψ * N := by positivity
      nlinarith

/-- **Proposition 4.2 (ii) (Jury–Schur–Cohn threshold equivalence)**: for every $h > 0$,
`nsfdSfeInfectedSubmatrix p h N` is Schur stable if and only if $\mathcal{R}_0 < 1$ and
$\delta < \mu + \lambda$. -/
theorem isSchurStable_nsfdSfeInfectedSubmatrix_iff (p : Params) {h : ℝ} (hh : 0 < h)
    (hpos : 0 < p.σ + p.μ + p.γ + p.lam + p.ψ)
    (hβ : 0 < p.β) (hψ : 0 < p.ψ) {N : ℝ} (hN : 0 < N)
    (hγψ : 0 < p.γ + p.ψ) (hμlam : 0 < p.μ + p.lam) :
    (nsfdSfeInfectedSubmatrix p h N).IsSchurStable ↔
      basicReproNum p N < 1 ∧ p.δ < p.μ + p.lam := by
  refine ⟨fun hstab ↦ ?_, fun ⟨hR0, hδ_lt⟩ ↦
    isSchurStable_nsfdSfeInfectedSubmatrix_of_lt p hh hpos hγψ hN.le hR0 hδ_lt⟩
  set θ := scamNsfdDenom p h
  have hθ : 0 < θ := scamNsfdDenom_pos p hpos hh
  set d₁ : ℝ := 1 + θ * (p.γ + p.ψ); set d₂ : ℝ := 1 + θ * (p.μ + p.lam)
  have hd₁ : 0 < d₁ := by positivity
  have hd₂ : 0 < d₂ := by positivity
  have hd₁₂ : 0 < d₁ * d₂ := mul_pos hd₁ hd₂
  obtain ⟨_, hc1_eq, _⟩ := nsfdSfeInfectedSubmatrix_identities p h N hd₁.ne' hd₂.ne'
  set M := nsfdSfeInfectedSubmatrix p h N
  have hc1_mul : 0 < d₁ * d₂ * (1 - M.trace + M.det) :=
    mul_pos hd₁₂ ((Matrix.isSchurStable_fin_two_iff M).mp hstab).1
  rw [hc1_eq] at hc1_mul
  have hdiff_pos : 0 < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N :=
    pos_of_mul_pos_right hc1_mul (sq_nonneg θ)
  have hnum_pos : 0 < p.β * p.ψ * N := mul_pos (mul_pos hβ hψ) hN
  have hprod_pos : 0 < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) := by linarith
  have hsub_pos : 0 < p.μ + p.lam - p.δ := pos_of_mul_pos_right hprod_pos hγψ.le
  refine ⟨?_, by linarith⟩
  rw [basicReproNum_def, div_lt_one hprod_pos]; linarith

/-- The $3 \times 3$ Jacobian matrix on the `(V, R, A_s)` compartments at the SFE. -/
noncomputable def nsfdSfeReducedJacobian (p : Params) (h N : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let θ := scamNsfdDenom p h
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / (1 + θ * (p.γ + p.ψ))
    | 0, 2 => (θ * p.β * N) / (1 + θ * (p.γ + p.ψ))
    | 1, 0 => (θ * p.γ) / (1 + θ * p.σ)
    | 1, 1 => 1 / (1 + θ * p.σ)
    | 2, 0 => (θ * p.ψ) / (1 + θ * (p.μ + p.lam))
    | 2, 2 => (1 + θ * p.δ) / (1 + θ * (p.μ + p.lam))
    | _, _ => 0

/-- Schur stability of the $3 \times 3$ `(V, R, A_s)` Jacobian whenever $\sigma > 0$,
$\gamma + \psi > 0$, $N \ge 0$, $\mathcal{R}_0 < 1$, and $\delta < \mu + \lambda$. -/
theorem isSchurStable_nsfdSfeReducedJacobian (p : Params) {h : ℝ} (hh : 0 < h)
    (hσ : 0 < p.σ) (hγψ : 0 < p.γ + p.ψ) {N : ℝ} (hN : 0 ≤ N)
    (hR0 : basicReproNum p N < 1) (hδ_lt : p.δ < p.μ + p.lam) :
    (nsfdSfeReducedJacobian p h N).IsSchurStable := by
  have hpos : 0 < p.σ + p.μ + p.γ + p.lam + p.ψ := by linarith [p.hμ, p.hγ, p.hlam, p.hψ]
  set θ := scamNsfdDenom p h
  have hθ : 0 < θ := scamNsfdDenom_pos p hpos hh
  have hchar : (nsfdSfeReducedJacobian p h N).charpoly =
      (Polynomial.X - Polynomial.C (1 / (1 + θ * p.σ))) *
        (nsfdSfeInfectedSubmatrix p h N).charpoly := by
    refine Polynomial.funext fun x ↦ ?_
    have heval_red : (nsfdSfeReducedJacobian p h N).charpoly.eval x =
        (Matrix.scalar (Fin 3) x - nsfdSfeReducedJacobian p h N).det := by
      rw [← Matrix.eval_charpoly]
    have heval_sub : (nsfdSfeInfectedSubmatrix p h N).charpoly.eval x =
        (Matrix.scalar (Fin 2) x - nsfdSfeInfectedSubmatrix p h N).det := by
      rw [← Matrix.eval_charpoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      heval_red, heval_sub]
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp [-scamNsfdDenom_apply, Matrix.scalar_apply, nsfdSfeReducedJacobian,
      nsfdSfeInfectedSubmatrix, θ]
    ring
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, hchar,
    Polynomial.hasRootsInUnitDisk_mul_iff, ← Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk]
  refine ⟨?_, isSchurStable_nsfdSfeInfectedSubmatrix_of_lt p hh hpos hγψ hN hR0 hδ_lt⟩
  rw [Polynomial.hasRootsInUnitDisk_iff]
  intro z hz
  simp only [Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hz
  have hpos_term : 0 < 1 / (1 + θ * p.σ) := by positivity
  simp only [hz, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_term]
  rw [div_lt_one (by positivity)]; linarith [mul_pos hθ hσ]

/-- Reduced nonlinear NSFD step map on the `(V, R, A_s)` compartments around the SFE
$\phi_0 = (N, 0, 0, 0, 0)$, induced by setting $S = N - (V + R + A_s)$ in `nsfdStep`. -/
noncomputable def nsfdInfectedReducedStep (p : Params) (h N : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => nsfdStep p h ![N - y 0 - y 1 - y 2, y 0, y 1, y 2, 0] 1
  | 1 => nsfdStep p h ![N - y 0 - y 1 - y 2, y 0, y 1, y 2, 0] 2
  | 2 => nsfdStep p h ![N - y 0 - y 1 - y 2, y 0, y 1, y 2, 0] 3

/-- Definition lemma for `nsfdInfectedReducedStep`. -/
theorem nsfdInfectedReducedStep_def (p : Params) (h N : ℝ) (y : Fin 3 → ℝ) :
    nsfdInfectedReducedStep p h N y = fun i : Fin 3 ↦ match i with
      | 0 => nsfdStep p h ![N - y 0 - y 1 - y 2, y 0, y 1, y 2, 0] 1
      | 1 => nsfdStep p h ![N - y 0 - y 1 - y 2, y 0, y 1, y 2, 0] 2
      | 2 => nsfdStep p h ![N - y 0 - y 1 - y 2, y 0, y 1, y 2, 0] 3 := by
  ext i; fin_cases i <;> rfl

@[simp] theorem nsfdInfectedReducedStep_apply_zero (p : Params) (h N : ℝ) (y : Fin 3 → ℝ) :
    nsfdInfectedReducedStep p h N y 0 =
      (y 0 + scamNsfdDenom p h * p.β * (N - y 0 - y 1 - y 2) * y 2) /
        (1 + scamNsfdDenom p h * p.γ + scamNsfdDenom p h * p.ψ) := by
  dsimp [nsfdInfectedReducedStep]; simp

@[simp] theorem nsfdInfectedReducedStep_apply_one (p : Params) (h N : ℝ) (y : Fin 3 → ℝ) :
    nsfdInfectedReducedStep p h N y 1 =
      (y 1 + scamNsfdDenom p h * p.γ * y 0) / (1 + scamNsfdDenom p h * p.σ) := by
  dsimp [nsfdInfectedReducedStep]; simp

@[simp] theorem nsfdInfectedReducedStep_apply_two (p : Params) (h N : ℝ) (y : Fin 3 → ℝ) :
    nsfdInfectedReducedStep p h N y 2 =
      (y 2 * (1 + scamNsfdDenom p h * p.δ) + scamNsfdDenom p h * p.ψ * y 0) /
        (1 + scamNsfdDenom p h * (p.μ + p.lam)) := by
  dsimp [nsfdInfectedReducedStep]; simp

@[simp] theorem nsfdInfectedReducedStep_zero (p : Params) (h N : ℝ) :
    nsfdInfectedReducedStep p h N 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Fréchet differentiability of `nsfdInfectedReducedStep p h N` at `0` with Jacobian matrix
`nsfdSfeReducedJacobian p h N`. -/
theorem hasFDerivAt_nsfdInfectedReducedStep_zero (p : Params) (h N : ℝ) :
    HasFDerivAt (nsfdInfectedReducedStep p h N)
      (LinearMap.toContinuousLinearMap (nsfdSfeReducedJacobian p h N).mulVecLin) 0 := by
  set θ := scamNsfdDenom p h
  let x₀ : Fin 3 → ℝ := 0
  let proj (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hproj (j : Fin 3) : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y j) (proj j) x₀ :=
    (proj j).hasFDerivAt
  have hS : HasFDerivAt (fun y : Fin 3 → ℝ ↦ N - y 0 - y 1 - y 2)
      (-proj 0 - proj 1 - proj 2) x₀ := by
    convert (((hasFDerivAt_const N x₀).sub (hproj 0)).sub (hproj 1)).sub (hproj 2) using 1
    ext y; simp [sub_eq_add_neg]
  have hprod : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (N - y 0 - y 1 - y 2) * y 2)
      (N • proj 2 + (0 : ℝ) • (-proj 0 - proj 1 - proj 2)) x₀ := by
    convert hS.mul (hproj 2) using 1
    ext v; simp [x₀]
  have hc0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ nsfdInfectedReducedStep p h N y 0)
      ((1 + θ * p.γ + θ * p.ψ)⁻¹ •
        (proj 0 + (θ * p.β) • (N • proj 2 + (0 : ℝ) • (-proj 0 - proj 1 - proj 2)))) x₀ := by
    have hnum : HasFDerivAt
        (fun y : Fin 3 → ℝ ↦ y 0 + θ * p.β * (N - y 0 - y 1 - y 2) * y 2)
        (proj 0 + (θ * p.β) • (N • proj 2 + (0 : ℝ) • (-proj 0 - proj 1 - proj 2))) x₀ := by
      convert (hproj 0).add (hprod.const_mul (θ * p.β)) using 1
      ext y; simp only [Pi.add_apply]; ring
    convert hnum.const_mul (1 + θ * p.γ + θ * p.ψ)⁻¹ using 1
    ext y; simp [nsfdInfectedReducedStep_apply_zero, div_eq_inv_mul, θ]
  have hc1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ nsfdInfectedReducedStep p h N y 1)
      ((1 + θ * p.σ)⁻¹ • (proj 1 + (θ * p.γ) • proj 0)) x₀ := by
    have hnum := (hproj 1).add ((hproj 0).const_mul (θ * p.γ))
    convert hnum.const_mul (1 + θ * p.σ)⁻¹ using 1
    ext y; simp [nsfdInfectedReducedStep_apply_one, div_eq_inv_mul, θ]
  have hc2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ nsfdInfectedReducedStep p h N y 2)
      ((1 + θ * (p.μ + p.lam))⁻¹ •
        ((1 + θ * p.δ) • proj 2 + (θ * p.ψ) • proj 0)) x₀ := by
    have hterm1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 * (1 + θ * p.δ))
        ((1 + θ * p.δ) • proj 2) x₀ := by
      convert (hproj 2).const_mul (1 + θ * p.δ) using 1
      ext y; ring
    have hnum := hterm1.add ((hproj 0).const_mul (θ * p.ψ))
    convert hnum.const_mul (1 + θ * (p.μ + p.lam))⁻¹ using 1
    ext y; simp [nsfdInfectedReducedStep_apply_two, div_eq_inv_mul, θ]
  have hpi : HasFDerivAt (nsfdInfectedReducedStep p h N)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => ((1 + θ * p.γ + θ * p.ψ)⁻¹ •
            (proj 0 + (θ * p.β) • (N • proj 2 + (0 : ℝ) • (-proj 0 - proj 1 - proj 2))))
        | 1 => ((1 + θ * p.σ)⁻¹ • (proj 1 + (θ * p.γ) • proj 0))
        | 2 => ((1 + θ * (p.μ + p.lam))⁻¹ •
            ((1 + θ * p.δ) • proj 2 + (θ * p.ψ) • proj 0))) x₀ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  convert hpi using 1
  ext v i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, nsfdSfeReducedJacobian, proj, θ] <;> ring

/-- **Proposition 4.2 (ii) (Unconditional threshold local asymptotic stability)**: for every step
size $h > 0$, the reduced `(V, R, A_s)` NSFD slice map is discrete-time locally asymptotically
stable at `0` whenever $\sigma > 0$, $\gamma + \psi > 0$, $N \ge 0$, $\mathcal{R}_0 < 1$, and
$\delta < \mu + \lambda$. -/
theorem isDiscreteLocallyAsymptoticallyStable_nsfdInfectedReduced (p : Params)
    {h : ℝ} (hh : 0 < h) (hσ : 0 < p.σ) (hγψ : 0 < p.γ + p.ψ) {N : ℝ} (hN : 0 ≤ N)
    (hR0 : basicReproNum p N < 1) (hδ_lt : p.δ < p.μ + p.lam) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (nsfdInfectedReducedStep p h N) 0 :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable
    (nsfdInfectedReducedStep_zero p h N)
    (hasFDerivAt_nsfdInfectedReducedStep_zero p h N)
    (fun _ ↦ rfl)
    (isSchurStable_nsfdSfeReducedJacobian p hh hσ hγψ hN hR0 hδ_lt)

end Papers.arxiv_2508_19817
