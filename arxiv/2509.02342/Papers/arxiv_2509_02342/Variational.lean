module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Slepova, Ivan Etoku Oiye, Martin B.
   van Gijzen, "Multi-stage PDE-based image processing techniques for noisy MRI scans",
   arXiv:2509.02342, https://arxiv.org/abs/2509.02342v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2509_02342.Diffusion

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Unitary Fourier Reconstruction, Variational Denoising, Euler–Lagrange Correspondence, and ADMM

This module formalizes the image reconstruction, continuous variational denoising, Euler–Lagrange
stationarity correspondence, and constrained Alternating Direction Method of Multipliers (ADMM)
splitting theory under standard Lean axioms.

1. **Unitary 1D and 2D Discrete Fourier Transforms and Parseval Fidelity**:
   We construct the explicit normalized one-dimensional discrete Fourier transform matrix
   `dftMatrix1D` on `Fin N` and the separable two-dimensional discrete Fourier transform matrix
   `dftMatrix2D` on `Fin H × Fin W`, prove full matrix unitarity (`Uᴴ * U = 1` and `U * Uᴴ = 1`),
   and bundle the induced unitary operators `dft1DLinearIsometryEquiv` and
   `dft2DLinearIsometryEquiv` on Euclidean space. For any linear isometric equivalence `𝒜`, we
   define the frequency-domain fidelity objective `mriReconObjective` and establish exact Parseval
   equivalence between frequency-domain and spatial-domain least-squares reconstruction whenever
   `𝒜 u₀ = f`.
2. **Continuous Variational Denoising and Classical Euler–Lagrange Equivalence**:
   On an open spatial domain `Ω ⊆ EuclideanSpace ℝ (Fin d)`, we formalize both the factor-corrected
   variational energy `variationalEnergy` (carrying the `1 / 2` regularizer prefactor) and the
   printed functional `printedVariationalEnergy`, verify reduction of `variationalEnergy` with
   `tvRegularizer` to the Rudin–Osher–Fatemi total variation functional, compute the exact
   distributional first variation along smooth compactly supported test functions `φ : 𝓓(Ω, ℝ)`
   with explicit integrability guards, prove the classical Euler–Lagrange equivalence identifying
   stationarity of `variationalEnergy` with `SatisfiesStationaryNordstrom`, and specialize to the
   smooth `ε`-regularized generalized elastic net density `elasticNetRegRegularizer`. (The companion
   module `Papers.arxiv_2509_02342.VariationalCounterexample` proves a self-contained
   two-dimensional counterexample on `(0, π) × (0, π)` demonstrating both printed variational pair
   discrepancies.)
3. **Constrained Split Minimization and ADMM Subproblem Theory**:
   We prove the exact equivalence between the equality-constrained split problem
   `min_{v, u : u - v = 0} (h(v) + g(u))` and unconstrained minimization of `h(u) + g(u)`,
   instantiate `PaperLib.Optimization.ADMM.Basic` on real inner product spaces for the splitting
   constraint `-v + u = 0`, derive saddle-point primal feasibility and optimality, and prove the
   unique closed-form Hilbert-space solution `mriAdmmVUpdate` of the MRI ADMM `v`-subproblem.

## Main declarations

* `Papers.arxiv_2509_02342.dftMatrix1D`, `Papers.arxiv_2509_02342.dftMatrix2D`,
  `Papers.arxiv_2509_02342.dft1DLinearIsometryEquiv`,
  `Papers.arxiv_2509_02342.dft2DLinearIsometryEquiv`: explicit 1D and 2D unitary discrete Fourier
  transform matrices and linear isometric equivalences on `EuclideanSpace`.
* `Papers.arxiv_2509_02342.mriReconObjective`,
  `Papers.arxiv_2509_02342.mriReconObjective_eq_spatial`,
  `Papers.arxiv_2509_02342.isMinOn_mriReconObjective_iff`,
  `Papers.arxiv_2509_02342.isMinOn_univ_mriReconObjective_iff`: MRI frequency-domain fidelity
  objective and Parseval minimization equivalence.
* `Papers.arxiv_2509_02342.variationalEnergy`,
  `Papers.arxiv_2509_02342.printedVariationalEnergy`,
  `Papers.arxiv_2509_02342.variationalEnergy_tvRegularizer`: continuous variational denoising
  energies and Rudin–Osher–Fatemi total-variation specialization.
* `Papers.arxiv_2509_02342.hasDerivAt_variationalEnergy_testFunction`,
  `Papers.arxiv_2509_02342.hasDerivAt_printedVariationalEnergy_testFunction`,
  `Papers.arxiv_2509_02342.eulerLagrange_variationalEnergy_iff`,
  `Papers.arxiv_2509_02342.eulerLagrange_elasticNetReg_iff`: first variation along `𝓓(Ω, ℝ)` and
  classical Euler–Lagrange equivalence with `SatisfiesStationaryNordstrom`.
* `Papers.arxiv_2509_02342.splitConstrained_isMinOn_iff`,
  `Papers.arxiv_2509_02342.splitAdmmLagrangian`,
  `Papers.arxiv_2509_02342.splitAdmmAugLagrangian`,
  `Papers.arxiv_2509_02342.IsSplitAdmmSaddlePoint`,
  `Papers.arxiv_2509_02342.IsSplitAdmmVMin`, `Papers.arxiv_2509_02342.IsSplitAdmmUMin`,
  `Papers.arxiv_2509_02342.splitAdmmDualUpdate`, `Papers.arxiv_2509_02342.mriAdmmVUpdate`,
  `Papers.arxiv_2509_02342.isSplitAdmmVMin_mriReconObjective_iff`: split ADMM instantiation and
  unique closed-form `v`-update.

## Source correspondence

* `slepova_jcam.tex`, Section 3:
  - Section 3.1 (lines 380–386): `dftMatrix1D`, `dftMatrix2D`, `dft2DLinearIsometryEquiv`,
    `dft2DLinearIsometryEquiv_eq_iff`.
  - Section 3.2 (, , ,
    lines 388–418): `variationalEnergy`, `printedVariationalEnergy`,
    `variationalEnergy_tvRegularizer`, `hasDerivAt_variationalEnergy_testFunction`,
    `hasDerivAt_printedVariationalEnergy_testFunction`, `eulerLagrange_variationalEnergy_iff`,
    `eulerLagrange_elasticNetReg_iff`.
  - Section 3.3 (, , lines 420–440): `mriReconObjective`,
    `mriReconObjective_eq_spatial`, `isMinOn_mriReconObjective_iff`,
    `isMinOn_univ_mriReconObjective_iff`, `splitConstrained_isMinOn_iff`, `splitAdmmLagrangian`,
    `splitAdmmAugLagrangian`, `IsSplitAdmmSaddlePoint`, `IsSplitAdmmVMin`, `IsSplitAdmmUMin`,
    `splitAdmmDualUpdate`, `mriAdmmVUpdate`, `isSplitAdmmVMin_mriReconObjective_iff`,
    `existsUnique_isSplitAdmmVMin_mriReconObjective`.

## Formalization Notes

* In `slepova_jcam.tex` (`arXiv:2509.02342v1`), Section 3.2
  (lines 392–401), Eq. writes the regularization term without an
  integral sign and without a `1 / 2` prefactor while Table 1 defines
  `R(s)` in terms of `s = ‖∇u‖²` (`R(s) = 2 √s` for TV and `R(s) = s^(d_p / 2) + K s` for elastic
  net), and Eq. writes `∇ · (R'(‖∇u‖) ∇u) + η (u_0 - u) = 0`. First,
  differentiating `∫_Ω R(‖∇u‖²) dx` with respect to `u` produces an extra chain-rule factor of `2`
  from `∇_p (‖p‖²) = 2 p`, so exact coincidence with `∇ · (c(‖∇u‖) ∇u) + η (u_0 - u) = 0`
  (`c(g) = R'(g²)`) requires the factor `(1 / 2) ∫_Ω R(‖∇u‖²) dx` formalized in
  `variationalEnergy` (which also recovers `∫_Ω ‖∇u‖ dx` for `R(s) = 2 √s`). Second, inside the
  flux `R'` must be evaluated at the squared gradient norm `‖∇u‖²` rather than `‖∇u‖`. Both
  discrepancies are exhibited on a smooth 2D minimizer over `(0, π) × (0, π)` in
  `Papers.arxiv_2509_02342.VariationalCounterexample`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Distributions Gradient InnerProductSpace Topology

namespace Papers.arxiv_2509_02342

/-! ### Section 3.1 & 3.3: Unitary 1D/2D Discrete Fourier Transform and Parseval Fidelity -/

section Fourier

/-- Normalized one-dimensional unitary discrete Fourier transform matrix on `Fin N`,
with entries `(1 / √N) * exp(-2π i k j / N)`. -/
noncomputable def dftMatrix1D (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k j ↦
    (1 / (Real.sqrt N : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / (N : ℂ))

/-- Definitional matrix unfolding of `dftMatrix1D`. -/
theorem dftMatrix1D_def (N : ℕ) :
    dftMatrix1D N =
      Matrix.of fun k j ↦
        (1 / (Real.sqrt N : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / (N : ℂ)) := rfl

@[simp, grind =]
theorem dftMatrix1D_apply (N : ℕ) (k j : Fin N) :
    dftMatrix1D N k j =
      (1 / (Real.sqrt N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / (N : ℂ)) := rfl

/-- Symmetry of the 1D unitary DFT matrix: `(dftMatrix1D N)ᵀ = dftMatrix1D N`. -/
theorem transpose_dftMatrix1D (N : ℕ) :
    (dftMatrix1D N).transpose = dftMatrix1D N := by
  ext k j; simp [dftMatrix1D_apply, Nat.mul_comm]

private lemma dft1D_phase_ne_one {N : ℕ} [NeZero N] {i j : Fin N} (hij : i ≠ j) :
    Complex.exp (2 * Real.pi * Complex.I * (((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) / (N : ℂ)) ≠ 1 := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  intro hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hmul : (2 * Real.pi * Complex.I) * (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) =
      (2 * Real.pi * Complex.I) * ((n * (N : ℤ) : ℤ) : ℂ) := by
    have hn' : (2 * Real.pi * Complex.I * (((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) / (N : ℂ)) * (N : ℂ) =
        ((n : ℂ) * (2 * Real.pi * Complex.I)) * (N : ℂ) := congrArg (· * (N : ℂ)) hn
    rw [div_mul_cancel₀ _ hN_ne] at hn'
    push_cast; linear_combination hn'
  have hd : (i.1 : ℤ) - (j.1 : ℤ) = n * (N : ℤ) :=
    Int.cast_injective (mul_left_cancel₀ h2piI hmul)
  have hij_val : (i.1 : ℤ) ≠ (j.1 : ℤ) := fun heq ↦ hij (Fin.ext (Int.ofNat.inj heq))
  have hi := i.2; have hj := j.2
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have : n * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
    omega
  · omega
  · have : (N : ℤ) ≤ n * (N : ℤ) := by nlinarith
    omega

/-- Left unitarity of the 1D DFT matrix: `(dftMatrix1D N)ᴴ * dftMatrix1D N = 1`. -/
theorem conjTranspose_mul_dftMatrix1D (N : ℕ) [NeZero N] :
    (dftMatrix1D N).conjTranspose * dftMatrix1D N = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt_mul : ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) = (N : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg N)
  ext i j; rw [Matrix.mul_apply]
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      (dftMatrix1D N).conjTranspose i k * dftMatrix1D N k j = (1 / (N : ℂ)) * w ^ k.1 := by
    intro k
    rw [Matrix.conjTranspose_apply, dftMatrix1D_apply, dftMatrix1D_apply,
      star_mul', star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj_arg : (starRingEnd ℂ)
        (-2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / (N : ℂ) := by
      simp [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj_arg]
    have hpref : (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) = 1 / (N : ℂ) := by
      rw [one_div_mul_one_div, hsqrt_mul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / (N : ℂ)) = w ^ k.1 := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    linear_combination (norm := ring)
      hpref * (Complex.exp (2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / (N : ℂ))) +
        (1 / (N : ℂ)) * hexp
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m ↦ w ^ m)]
  by_cases hij : i = j
  · subst hij
    have hw1 : w = 1 := by simp [w]
    simp [hw1, hN_ne]
  · rw [Matrix.one_apply_ne hij, geom_sum_eq (dft1D_phase_ne_one hij)]
    have hw_pow : w ^ N = 1 := by
      dsimp only [w]; rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) *
          (2 * Real.pi * Complex.I * (((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) / (N : ℂ)) =
          (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [harg]; exact Complex.exp_eq_one_iff.mpr ⟨(i.1 : ℤ) - (j.1 : ℤ), rfl⟩
    rw [hw_pow, sub_self, zero_div, mul_zero]

/-- Right unitarity of the 1D DFT matrix: `dftMatrix1D N * (dftMatrix1D N)ᴴ = 1`. -/
theorem mul_conjTranspose_dftMatrix1D (N : ℕ) [NeZero N] :
    dftMatrix1D N * (dftMatrix1D N).conjTranspose = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_dftMatrix1D N)

/-- Separable two-dimensional unitary discrete Fourier transform matrix on `Fin H × Fin W`. -/
noncomputable def dftMatrix2D (H W : ℕ) :
    Matrix (Fin H × Fin W) (Fin H × Fin W) ℂ :=
  Matrix.of fun p q ↦ dftMatrix1D H p.1 q.1 * dftMatrix1D W p.2 q.2

/-- Definitional matrix unfolding of `dftMatrix2D`. -/
theorem dftMatrix2D_def (H W : ℕ) :
    dftMatrix2D H W = Matrix.of fun p q ↦ dftMatrix1D H p.1 q.1 * dftMatrix1D W p.2 q.2 := rfl

@[simp, grind =]
theorem dftMatrix2D_apply (H W : ℕ) (p q : Fin H × Fin W) :
    dftMatrix2D H W p q = dftMatrix1D H p.1 q.1 * dftMatrix1D W p.2 q.2 := rfl

/-- Left unitarity of the 2D DFT matrix: `(dftMatrix2D H W)ᴴ * dftMatrix2D H W = 1`. -/
theorem conjTranspose_mul_dftMatrix2D (H W : ℕ) [NeZero H] [NeZero W] :
    (dftMatrix2D H W).conjTranspose * dftMatrix2D H W = 1 := by
  ext p q; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfactor : (∑ r₁ : Fin H, ∑ r₂ : Fin W,
      (dftMatrix2D H W).conjTranspose p (r₁, r₂) * dftMatrix2D H W (r₁, r₂) q) =
      ((dftMatrix1D H).conjTranspose * dftMatrix1D H) p.1 q.1 *
        ((dftMatrix1D W).conjTranspose * dftMatrix1D W) p.2 q.2 := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, dftMatrix2D_apply, star_mul']; ring
  rw [hfactor, conjTranspose_mul_dftMatrix1D H, conjTranspose_mul_dftMatrix1D W]
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;> simp [Matrix.one_apply, h1, h2]

/-- Right unitarity of the 2D DFT matrix: `dftMatrix2D H W * (dftMatrix2D H W)ᴴ = 1`. -/
theorem mul_conjTranspose_dftMatrix2D (H W : ℕ) [NeZero H] [NeZero W] :
    dftMatrix2D H W * (dftMatrix2D H W).conjTranspose = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_dftMatrix2D H W)

/-- Bundle any unitary square complex matrix (`Uᴴ * U = 1` and `U * Uᴴ = 1`) as a `ℂ`-linear
isometric equivalence on `EuclideanSpace ℂ ι`. -/
noncomputable def unitaryMatrixLinearIsometryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU₁ : U.conjTranspose * U = 1) (hU₂ : U * U.conjTranspose = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearEquiv :=
    { toLinearMap := Matrix.toEuclideanLin U
      invFun := Matrix.toEuclideanLin U.conjTranspose
      left_inv x := by
        change (Matrix.toEuclideanLin U.conjTranspose ∘ₗ Matrix.toEuclideanLin U) x = x
        rw [← Matrix.toLpLin_mul_same, hU₁, Matrix.toLpLin_one]; rfl
      right_inv x := by
        change (Matrix.toEuclideanLin U ∘ₗ Matrix.toEuclideanLin U.conjTranspose) x = x
        rw [← Matrix.toLpLin_mul_same, hU₂, Matrix.toLpLin_one]; rfl }
  norm_map' x := by
    change ‖Matrix.toEuclideanLin U x‖ = ‖x‖
    have hinner : ⟪Matrix.toEuclideanLin U x, Matrix.toEuclideanLin U x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change ⟪x, (Matrix.toEuclideanLin U.conjTranspose ∘ₗ Matrix.toEuclideanLin U) x⟫_ℂ = ⟪x, x⟫_ℂ
      rw [← Matrix.toLpLin_mul_same, hU₁, Matrix.toLpLin_one]; rfl
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hinner]

/-- The 1D unitary discrete Fourier transform bundled as a `ℂ`-linear isometric equivalence on
`EuclideanSpace ℂ (Fin N)`. -/
noncomputable def dft1DLinearIsometryEquiv (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  unitaryMatrixLinearIsometryEquiv (dftMatrix1D N)
    (conjTranspose_mul_dftMatrix1D N) (mul_conjTranspose_dftMatrix1D N)

/-- Action of `dft1DLinearIsometryEquiv` via `Matrix.toEuclideanLin (dftMatrix1D N)`. -/
theorem dft1DLinearIsometryEquiv_apply (N : ℕ) [NeZero N] (x : EuclideanSpace ℂ (Fin N)) :
    dft1DLinearIsometryEquiv N x = Matrix.toEuclideanLin (dftMatrix1D N) x := rfl

/-- Inverse action of `dft1DLinearIsometryEquiv` via `(dftMatrix1D N)ᴴ`. -/
theorem dft1DLinearIsometryEquiv_symm_apply (N : ℕ) [NeZero N] (y : EuclideanSpace ℂ (Fin N)) :
    (dft1DLinearIsometryEquiv N).symm y =
      Matrix.toEuclideanLin (dftMatrix1D N).conjTranspose y := rfl

/-- The 2D unitary discrete Fourier transform bundled as a `ℂ`-linear isometric equivalence on
`EuclideanSpace ℂ (Fin H × Fin W)`. -/
noncomputable def dft2DLinearIsometryEquiv (H W : ℕ) [NeZero H] [NeZero W] :
    EuclideanSpace ℂ (Fin H × Fin W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin H × Fin W) :=
  unitaryMatrixLinearIsometryEquiv (dftMatrix2D H W)
    (conjTranspose_mul_dftMatrix2D H W) (mul_conjTranspose_dftMatrix2D H W)

/-- Action of `dft2DLinearIsometryEquiv` via `Matrix.toEuclideanLin (dftMatrix2D H W)`. -/
theorem dft2DLinearIsometryEquiv_apply (H W : ℕ) [NeZero H] [NeZero W]
    (u : EuclideanSpace ℂ (Fin H × Fin W)) :
    dft2DLinearIsometryEquiv H W u = Matrix.toEuclideanLin (dftMatrix2D H W) u := rfl

/-- Inverse action of `dft2DLinearIsometryEquiv` via `(dftMatrix2D H W)ᴴ`. -/
theorem dft2DLinearIsometryEquiv_symm_apply (H W : ℕ) [NeZero H] [NeZero W]
    (f : EuclideanSpace ℂ (Fin H × Fin W)) :
    (dft2DLinearIsometryEquiv H W).symm f =
      Matrix.toEuclideanLin (dftMatrix2D H W).conjTranspose f := rfl

/-- Inverse Fourier image reconstruction equivalence `𝒜 u₀ = f ↔ u₀ = 𝒜⁻¹ f` for the 2D unitary
discrete Fourier transform. -/
theorem dft2DLinearIsometryEquiv_eq_iff (H W : ℕ) [NeZero H] [NeZero W]
    (u₀ f : EuclideanSpace ℂ (Fin H × Fin W)) :
    dft2DLinearIsometryEquiv H W u₀ = f ↔ u₀ = (dft2DLinearIsometryEquiv H W).symm f :=
  ⟨fun h ↦ by rw [← h, LinearIsometryEquiv.symm_apply_apply],
   fun h ↦ by rw [h, LinearIsometryEquiv.apply_symm_apply]⟩

/-- MRI frequency-domain reconstruction objective `h(v) = (η / 2) ‖𝒜 v - f‖²` associated with a
unitary/isometric transform `𝒜 : E ≃ₗᵢ[𝕜] F` and measured frequency data `f : F`. -/
noncomputable def mriReconObjective {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (η : ℝ) (𝒜 : E ≃ₗᵢ[𝕜] F) (f : F) (v : E) : ℝ :=
  (η / 2) * ‖𝒜 v - f‖ ^ 2

/-- Function-level unfolding of `mriReconObjective`. -/
theorem mriReconObjective_def {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (η : ℝ) (𝒜 : E ≃ₗᵢ[𝕜] F) (f : F) :
    mriReconObjective η 𝒜 f = fun v ↦ (η / 2) * ‖𝒜 v - f‖ ^ 2 := rfl

@[simp, grind =]
theorem mriReconObjective_apply {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (η : ℝ) (𝒜 : E ≃ₗᵢ[𝕜] F) (f : F) (v : E) :
    mriReconObjective η 𝒜 f v = (η / 2) * ‖𝒜 v - f‖ ^ 2 := rfl

private lemma norm_map_sub_data_sq_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (𝒜 : E ≃ₗᵢ[𝕜] F) {u₀ : E} {f : F} (hf : 𝒜 u₀ = f) (v : E) :
    ‖𝒜 v - f‖ ^ 2 = ‖𝒜 v - 𝒜 u₀‖ ^ 2 := by rw [hf]

private lemma norm_map_sub_map_sq {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (𝒜 : E ≃ₗᵢ[𝕜] F) (v u₀ : E) :
    ‖𝒜 v - 𝒜 u₀‖ ^ 2 = ‖v - u₀‖ ^ 2 := by rw [← map_sub, LinearIsometryEquiv.norm_map]

private lemma norm_map_sub_data_sq_eq_spatial {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (𝒜 : E ≃ₗᵢ[𝕜] F) {u₀ : E} {f : F} (hf : 𝒜 u₀ = f) (v : E) :
    ‖𝒜 v - f‖ ^ 2 = ‖v - u₀‖ ^ 2 := by
  rw [norm_map_sub_data_sq_eq 𝒜 hf v, norm_map_sub_map_sq]

/-- Parseval identity for the MRI reconstruction objective: when `𝒜 u₀ = f`,
`mriReconObjective η 𝒜 f v = (η / 2) * ‖v - u₀‖²`. -/
theorem mriReconObjective_eq_spatial {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (η : ℝ) (𝒜 : E ≃ₗᵢ[𝕜] F) {u₀ : E} {f : F} (hf : 𝒜 u₀ = f) (v : E) :
    mriReconObjective η 𝒜 f v = (η / 2) * ‖v - u₀‖ ^ 2 := by
  rw [mriReconObjective_apply, norm_map_sub_data_sq_eq_spatial 𝒜 hf v]

/-- For `0 < η` and `𝒜 u₀ = f`, minimizing `mriReconObjective η 𝒜 f` over any constraint set `S`
is equivalent to minimizing `w ↦ ‖w - u₀‖²` over `S`. -/
theorem isMinOn_mriReconObjective_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {η : ℝ} (hη : 0 < η) (𝒜 : E ≃ₗᵢ[𝕜] F) {u₀ : E} {f : F} (hf : 𝒜 u₀ = f)
    (S : Set E) (v : E) :
    IsMinOn (mriReconObjective η 𝒜 f) S v ↔ IsMinOn (fun w ↦ ‖w - u₀‖ ^ 2) S v := by
  simp only [isMinOn_iff, mriReconObjective_eq_spatial η 𝒜 hf]
  exact forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ (half_pos hη)

/-- For `0 < η` and `𝒜 u₀ = f` on a normed space `E`, `u₀` is the unique global minimizer of
`mriReconObjective η 𝒜 f` on `Set.univ`. -/
theorem isMinOn_univ_mriReconObjective_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {η : ℝ} (hη : 0 < η) (𝒜 : E ≃ₗᵢ[𝕜] F) {u₀ : E} {f : F} (hf : 𝒜 u₀ = f) (v : E) :
    IsMinOn (mriReconObjective η 𝒜 f) Set.univ v ↔ v = u₀ := by
  rw [isMinOn_mriReconObjective_iff hη 𝒜 hf Set.univ v, isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hsq : ‖v - u₀‖ ^ 2 = 0 :=
      le_antisymm (by simpa using hmin u₀ (Set.mem_univ u₀)) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl w _; simp

end Fourier

/-! ### Section 3.2: Continuous Variational Denoising and Classical Euler–Lagrange Equivalence -/

section VariationalEulerLagrange

/-- Factor-corrected continuous variational denoising energy
`E(u) = (η / 2) ∫_Ω (u₀(x) - u(x))² dx + (1 / 2) ∫_Ω R(‖∇u(x)‖²) dx` on
`Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def variationalEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (η / 2) * (∫ x in Ω, (u₀ x - u x) ^ 2) + (1 / 2) * ∫ x in Ω, R (‖gradient u x‖ ^ 2)

/-- Function-level unfolding of `variationalEnergy`. -/
theorem variationalEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ → ℝ) :
    variationalEnergy Ω η u₀ R =
      fun u ↦ (η / 2) * (∫ x in Ω, (u₀ x - u x) ^ 2) +
        (1 / 2) * ∫ x in Ω, R (‖gradient u x‖ ^ 2) := rfl

@[simp, grind =]
theorem variationalEnergy_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    variationalEnergy Ω η u₀ R u =
      (η / 2) * (∫ x in Ω, (u₀ x - u x) ^ 2) +
        (1 / 2) * ∫ x in Ω, R (‖gradient u x‖ ^ 2) := rfl

/-- Printed continuous variational denoising energy
`E_print(u) = (η / 2) ∫_Ω (u₀(x) - u(x))² dx + ∫_Ω R(‖∇u(x)‖²) dx` omitting the `1 / 2`
regularizer prefactor. -/
noncomputable def printedVariationalEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (η / 2) * (∫ x in Ω, (u₀ x - u x) ^ 2) + ∫ x in Ω, R (‖gradient u x‖ ^ 2)

/-- Function-level unfolding of `printedVariationalEnergy`. -/
theorem printedVariationalEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ → ℝ) :
    printedVariationalEnergy Ω η u₀ R =
      fun u ↦ (η / 2) * (∫ x in Ω, (u₀ x - u x) ^ 2) + ∫ x in Ω, R (‖gradient u x‖ ^ 2) := rfl

@[simp, grind =]
theorem printedVariationalEnergy_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    printedVariationalEnergy Ω η u₀ R u =
      (η / 2) * (∫ x in Ω, (u₀ x - u x) ^ 2) + ∫ x in Ω, R (‖gradient u x‖ ^ 2) := rfl

/-- With `R = tvRegularizer` (`R(s) = 2 √s`), `variationalEnergy` reduces to the Rudin–Osher–Fatemi
total variation functional `(η / 2) ∫_Ω (u₀(x) - u(x))² dx + ∫_Ω ‖∇u(x)‖ dx`. -/
theorem variationalEnergy_tvRegularizer {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    variationalEnergy Ω η u₀ tvRegularizer u =
      (η / 2) * (∫ x in Ω, (u₀ x - u x) ^ 2) + ∫ x in Ω, ‖gradient u x‖ := by
  rw [variationalEnergy_apply]
  have hpoint : (fun x : EuclideanSpace ℝ (Fin d) ↦ tvRegularizer (‖gradient u x‖ ^ 2)) =
      fun x ↦ (2 : ℝ) * ‖gradient u x‖ := by
    ext x; rw [tvRegularizer_apply, Real.sqrt_sq (norm_nonneg _)]
  rw [hpoint, integral_const_mul]; ring

private lemma contDiffOn_gradient_of_isOpen {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {m n : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ n u Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (gradient u) Ω := by
  have hgrad : gradient u =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ u := by
    ext1 x; rw [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hΩ hmn)

private lemma continuousOn_spatialDiv_of_contDiffOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hW : ContDiffOn ℝ 1 W Ω) :
    ContinuousOn (spatialDiv W) Ω := by
  have htr : spatialDiv W =
      fun x ↦ TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ W x) := by
    ext x; rw [spatialDiv_apply, TauCeti.traceCLM_apply]
  rw [htr]
  exact (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn
    (hW.continuousOn_fderiv_of_isOpen hΩ le_rfl)

private lemma contDiffOn_flux_and_continuousOn_spatialDiv {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) {R : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hR : ContDiffOn ℝ 2 R (Ioi (-ε))) :
    ContDiffOn ℝ 1 (fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y) Ω ∧
      ContinuousOn (spatialDiv (fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y)) Ω := by
  have hu_grad_c1 : ContDiffOn ℝ 1 (gradient u) Ω :=
    contDiffOn_gradient_of_isOpen Ω.isOpen hu (by norm_num)
  have hR_deriv_c1 : ContDiffOn ℝ 1 (deriv R) (Ioi (-ε)) :=
    hR.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hW_c1 : ContDiffOn ℝ 1 (fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y) Ω :=
    (hR_deriv_c1.comp (hu_grad_c1.norm_sq ℝ)
      fun _ _ ↦ lt_of_lt_of_le (neg_neg_of_pos hε) (sq_nonneg _)).smul hu_grad_c1
  exact ⟨hW_c1, continuousOn_spatialDiv_of_contDiffOn Ω.isOpen hW_c1⟩

private lemma hasDerivAt_setIntegral_fidelity_testFunction {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hu₀ : ContinuousOn u₀ Ω)
    (hint_fid : IntegrableOn (fun x ↦ (u₀ x - u x) ^ 2) Ω) (φ : 𝓓(Ω, ℝ)) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (u₀ x - (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x) ^ 2)
      (-2 * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x)) 0 := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hK_comp : IsCompact K := φ.hasCompactSupport
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_sub : K ⊆ Ω := φ.tsupport_subset
  have hu_cont : ContinuousOn u Ω := hu.continuousOn
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ (u₀ x - (u x + t * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)) ^ 2
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ -2 * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (u₀ x - (u x + t * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x))
  have hdiff_split : ∀ t : ℝ,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (u₀ x - (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x) ^ 2 =
        (∫ x in K, F t x) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) \ K, (u₀ x - u x) ^ 2 := by
    intro t
    have hK_int : IntegrableOn (F t) K := ContinuousOn.integrableOn_compact hK_comp <|
      ((hu₀.mono hK_sub).sub ((hu_cont.mono hK_sub).add
        (continuousOn_const.mul φ.contDiff.continuous.continuousOn))).pow 2
    have hdiff_eq : EqOn
        (fun x ↦ (u₀ x - (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x) ^ 2)
        (fun x ↦ (u₀ x - u x) ^ 2) ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K) := fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx.2]
    have hrest_int := (hint_fid.mono_set sdiff_subset).congr_fun hdiff_eq.symm
      (Ω.isOpen.measurableSet.diff hK_meas)
    calc
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (u₀ x - (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x) ^ 2
        = ∫ x in K ∪ ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K),
            (u₀ x - (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x) ^ 2 := by
          rw [union_sdiff_cancel hK_sub]
      _ = (∫ x in K, F t x) + ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) \ K,
            (u₀ x - (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x) ^ 2 :=
        setIntegral_union disjoint_sdiff_self_right (Ω.isOpen.measurableSet.diff hK_meas)
          (by simpa [F, Pi.add_apply, Pi.smul_apply] using hK_int) hrest_int
      _ = _ := by rw [setIntegral_congr_fun (Ω.isOpen.measurableSet.diff hK_meas) hdiff_eq]
  have hFunc_cont : ContinuousOn (Function.uncurry F) (Ioo (-1 : ℝ) 1 ×ˢ K) := by
    have hu₀_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u₀ p.2)
        (Ioo (-1 : ℝ) 1 ×ˢ K) :=
      (hu₀.mono hK_sub).comp continuous_snd.continuousOn
        (fun (_ : ℝ × EuclideanSpace ℝ (Fin d)) hp ↦ hp.2)
    have hu_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.2)
        (Ioo (-1 : ℝ) 1 ×ˢ K) :=
      (hu_cont.mono hK_sub).comp continuous_snd.continuousOn
        (fun (_ : ℝ × EuclideanSpace ℝ (Fin d)) hp ↦ hp.2)
    exact (hu₀_p.sub (hu_p.add
      (continuous_fst.continuousOn.mul
        (φ.contDiff.continuous.comp continuous_snd).continuousOn))).pow 2
  let normF' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ‖F' p.1 p.2‖
  have hF'_cont : ContinuousOn normF' (Icc (-1 : ℝ) 1 ×ˢ K) := by
    have hu₀_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u₀ p.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (hu₀.mono hK_sub).comp continuous_snd.continuousOn
        (fun (_ : ℝ × EuclideanSpace ℝ (Fin d)) hp ↦ hp.2)
    have hu_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (hu_cont.mono hK_sub).comp continuous_snd.continuousOn
        (fun (_ : ℝ × EuclideanSpace ℝ (Fin d)) hp ↦ hp.2)
    have hφ_p : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) p.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) := (φ.contDiff.continuous.comp continuous_snd).continuousOn
    exact ((continuousOn_const.mul hφ_p).mul
      (hu₀_p.sub (hu_p.add (continuous_fst.continuousOn.mul hφ_p)))).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK_comp).bddAbove_image hF'_cont
  have hderiv_K : HasDerivAt (fun t : ℝ ↦ ∫ x in K, F t x) (∫ x in K, F' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (-1 : ℝ) 1)
      (bound := fun _ ↦ max B 0) (Ioo_mem_nhds (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with t ht
      exact (hFunc_cont.uncurry_left t ht).aestronglyMeasurable hK_meas
    · exact (hFunc_cont.uncurry_left 0 (by norm_num)).integrableOn_compact hK_comp
    · have hF'0 : ContinuousOn (F' 0) K := by
        have hrew0 : F' 0 =
            fun x ↦ (-2 * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) * (u₀ x - u x) := by
          ext x; simp [F']
        rw [hrew0]
        exact (continuousOn_const.mul φ.contDiff.continuous.continuousOn).mul
          ((hu₀.mono hK_sub).sub (hu_cont.mono hK_sub))
      exact hF'0.aestronglyMeasurable hK_meas
    · filter_upwards [ae_restrict_mem hK_meas] with x hx t ht
      have hmem : (t, x) ∈ Icc (-1 : ℝ) 1 ×ˢ K := ⟨Ioo_subset_Icc_self ht, hx⟩
      exact (hB (mem_image_of_mem normF' hmem)).trans (le_max_left B 0)
    · exact integrableOn_const hK_comp.measure_lt_top.ne
    · filter_upwards [ae_restrict_mem hK_meas] with x _ t _
      have ha : HasDerivAt (fun s : ℝ ↦ s * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x) t := by
        simpa using (hasDerivAt_id t).mul_const ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x)
      have h1 : HasDerivAt (fun s : ℝ ↦ u₀ x - (u x + s * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x))
          (-(φ : EuclideanSpace ℝ (Fin d) → ℝ) x) t := by
        simpa using (ha.const_add (u x)).const_sub (u₀ x)
      convert h1.pow 2 using 1; dsimp only [F']; ring
  have hK_eq_all : ∫ x in K, F' 0 x =
      -2 * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by simp [F', image_eq_zero_of_notMem_tsupport hx])]
    have hrew : F' 0 = fun x ↦ -2 * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x)) := by
      ext x; simp [F']; ring
    rw [hrew, integral_const_mul]
  have hfinal := hderiv_K.add_const
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) \ K, (u₀ x - u x) ^ 2)
  rw [hK_eq_all] at hfinal
  exact hfinal.congr_of_eventuallyEq (Eventually.of_forall hdiff_split)

private lemma hasDerivAt_setIntegral_regularizer_testFunction {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) {R : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hR : ContDiffOn ℝ 2 R (Ioi (-ε)))
    (hint_reg : IntegrableOn (fun x ↦ R (‖gradient u x‖ ^ 2)) Ω) (φ : 𝓓(Ω, ℝ)) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        R (‖gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ^ 2))
      (-2 * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        spatialDiv (fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y) x) 0 := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hK_comp : IsCompact K := φ.hasCompactSupport
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_sub : K ⊆ Ω := φ.tsupport_subset
  have hu_grad_c1 : ContDiffOn ℝ 1 (gradient u) Ω :=
    contDiffOn_gradient_of_isOpen Ω.isOpen hu (by norm_num)
  have hu_grad_cont : ContinuousOn (gradient u) Ω := hu_grad_c1.continuousOn
  have hφ_grad_cont : Continuous (gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    φ.contDiff.continuous_gradient (by simp)
  have hgrad_pert : ∀ (t : ℝ), ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x =
        gradient u x + t • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro t x hx
    have hu_diff := (hu.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hx)
    have hφ_diff := (φ.contDiff.differentiable (by simp)) x
    rw [TauCeti.gradient_add hu_diff (hφ_diff.const_smul t), TauCeti.gradient_const_smul]; simp
  let G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ R (‖gradient u x + t • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2)
  let G' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ deriv R (‖gradient u x + t • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) *
      (2 * ⟪gradient u x + t • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x,
        gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ)
  have hdiff_split : ∀ t : ℝ,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          R (‖gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ^ 2) =
        (∫ x in K, G t x) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) \ K, R (‖gradient u x‖ ^ 2) := by
    intro t
    have hK_eq : EqOn
        (fun x ↦ R (‖gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ^ 2))
        (G t) K := fun x hx ↦ by dsimp only [G]; rw [hgrad_pert t x (hK_sub hx)]
    have hK_int : IntegrableOn (G t) K := by
      refine ContinuousOn.integrableOn_compact hK_comp ?_
      have hvec : ContinuousOn
          (fun x ↦ gradient u x + t • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) K :=
        (hu_grad_cont.mono hK_sub).add
          ((continuousOn_const (c := t)).smul hφ_grad_cont.continuousOn)
      exact hR.continuousOn.comp (hvec.norm.pow 2)
        fun _ _ ↦ lt_of_lt_of_le (neg_neg_of_pos hε) (sq_nonneg _)
    have hrest_eq : EqOn
        (fun x ↦ R (‖gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ^ 2))
        (fun x ↦ R (‖gradient u x‖ ^ 2)) ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K) := by
      intro x hx; dsimp only
      rw [hgrad_pert t x hx.1, TauCeti.gradient_of_notMem_tsupport hx.2, smul_zero, add_zero]
    have hrest_int := (hint_reg.mono_set sdiff_subset).congr_fun hrest_eq.symm
      (Ω.isOpen.measurableSet.diff hK_meas)
    calc
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          R (‖gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ^ 2)
        = ∫ x in K ∪ ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K),
            R (‖gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ^ 2) := by
          rw [union_sdiff_cancel hK_sub]
      _ = (∫ x in K, R (‖gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ^ 2)) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) \ K,
            R (‖gradient (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ^ 2) :=
        setIntegral_union disjoint_sdiff_self_right (Ω.isOpen.measurableSet.diff hK_meas)
          (hK_int.congr_fun hK_eq.symm hK_meas) hrest_int
      _ = _ := by
        rw [setIntegral_congr_fun hK_meas hK_eq,
          setIntegral_congr_fun (Ω.isOpen.measurableSet.diff hK_meas) hrest_eq]
  have hR_deriv_c1 : ContDiffOn ℝ 1 (deriv R) (Ioi (-ε)) :=
    hR.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hR_deriv_cont : ContinuousOn (deriv R) (Ioi (-ε)) := hR_deriv_c1.continuousOn
  have hvec_cont_Icc : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        gradient u p.2 + p.1 • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) p.2)
      (Icc (-1 : ℝ) 1 ×ˢ K) := by
    have hu_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient u p.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (hu_grad_cont.mono hK_sub).comp continuous_snd.continuousOn
        (fun (_ : ℝ × EuclideanSpace ℝ (Fin d)) hp ↦ hp.2)
    exact hu_p.add
      (continuous_fst.continuousOn.smul (hφ_grad_cont.comp continuous_snd).continuousOn)
  have hG_cont : ContinuousOn (Function.uncurry G) (Ioo (-1 : ℝ) 1 ×ˢ K) :=
    hR.continuousOn.comp ((hvec_cont_Icc.mono (prod_mono_left Ioo_subset_Icc_self)).norm.pow 2)
      fun _ _ ↦ lt_of_lt_of_le (neg_neg_of_pos hε) (sq_nonneg _)
  let normG' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ‖G' p.1 p.2‖
  have hG'_cont : ContinuousOn normG' (Icc (-1 : ℝ) 1 ×ˢ K) :=
    ((hR_deriv_cont.comp (hvec_cont_Icc.norm.pow 2)
        fun _ _ ↦ lt_of_lt_of_le (neg_neg_of_pos hε) (sq_nonneg _)).mul
      (continuousOn_const.mul
        (hvec_cont_Icc.inner (hφ_grad_cont.comp continuous_snd).continuousOn))).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK_comp).bddAbove_image hG'_cont
  have hderiv_K : HasDerivAt (fun t : ℝ ↦ ∫ x in K, G t x) (∫ x in K, G' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (-1 : ℝ) 1)
      (bound := fun _ ↦ max B 0) (Ioo_mem_nhds (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with t ht
      exact (hG_cont.uncurry_left t ht).aestronglyMeasurable hK_meas
    · exact (hG_cont.uncurry_left 0 (by norm_num)).integrableOn_compact hK_comp
    · have hG'0 : ContinuousOn (G' 0) K := by
        have hrew0 : G' 0 = fun x ↦ deriv R (‖gradient u x‖ ^ 2) *
            (2 * ⟪gradient u x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) := by
          ext x; simp [G']
        rw [hrew0]
        exact (hR_deriv_cont.comp ((hu_grad_cont.mono hK_sub).norm.pow 2)
          fun _ _ ↦ lt_of_lt_of_le (neg_neg_of_pos hε) (sq_nonneg _)).mul
          (continuousOn_const.mul ((hu_grad_cont.mono hK_sub).inner hφ_grad_cont.continuousOn))
      exact hG'0.aestronglyMeasurable hK_meas
    · filter_upwards [ae_restrict_mem hK_meas] with x hx t ht
      have hmem : (t, x) ∈ Icc (-1 : ℝ) 1 ×ˢ K := ⟨Ioo_subset_Icc_self ht, hx⟩
      exact (hB (mem_image_of_mem normG' hmem)).trans (le_max_left B 0)
    · exact integrableOn_const hK_comp.measure_lt_top.ne
    · filter_upwards [ae_restrict_mem hK_meas] with x _ t _
      have hlin : HasDerivAt
          (fun s : ℝ ↦ gradient u x + s • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)
          (gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) t := by
        simpa using ((hasDerivAt_id t).smul_const
          (gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)).const_add (gradient u x)
      have hR_at : HasDerivAt R
          (deriv R (‖gradient u x + t • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2))
          (‖gradient u x + t • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) :=
        ((hR.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Ioi.mem_nhds (lt_of_lt_of_le (neg_neg_of_pos hε) (sq_nonneg _)))).hasDerivAt
      exact hR_at.comp t hlin.norm_sq
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y
  have hIBP : ∫ x in K, G' 0 x =
      -2 * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x := by
    have hvan : ∀ x ∉ K, G' 0 x = 0 := fun x hx ↦ by
      dsimp only [G']
      rw [TauCeti.gradient_of_notMem_tsupport hx, inner_zero_right, mul_zero, mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
    have hG'0_eq : G' 0 = fun x ↦ 2 * ⟪gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, W x⟫_ℝ := by
      ext x; dsimp only [G', W]; rw [zero_smul, add_zero, real_inner_smul_right, real_inner_comm]
      ring
    rw [hG'0_eq, integral_const_mul]
    have hW_c1 : ContDiffOn ℝ 1 W Ω :=
      (hR_deriv_c1.comp (hu_grad_c1.norm_sq ℝ)
        fun _ _ ↦ lt_of_lt_of_le (neg_neg_of_pos hε) (sq_nonneg _)).smul hu_grad_c1
    have hW_weak : TauCeti.HasWeakFDerivOn volume Ω W (fderiv ℝ W) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hW_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
          Ω.isOpen.measurableSet)
        fun x hx ↦ (hW_c1.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    rw [hW_weak.integral_inner_gradient_eq_neg_integral_smul_trace φ]
    simp only [smul_eq_mul, spatialDiv_apply]; ring
  have hfinal := hderiv_K.add_const
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) \ K, R (‖gradient u x‖ ^ 2))
  rw [hIBP] at hfinal
  exact hfinal.congr_of_eventuallyEq (Eventually.of_forall hdiff_split)

/-- First variation of `variationalEnergy Ω η u₀ R` along any test function `φ : 𝓓(Ω, ℝ)` at a `C²`
function `u` on an open set `Ω`, assuming `R` is `C²` on `(-ε, ∞)` (`0 < ε`), `u₀` is continuous on
`Ω`, and both energy integrands are integrable on `Ω`. -/
theorem hasDerivAt_variationalEnergy_testFunction_of_contDiffOn {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (η : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hu₀ : ContinuousOn u₀ Ω)
    {R : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hR : ContDiffOn ℝ 2 R (Ioi (-ε)))
    (hint_fid : IntegrableOn (fun x ↦ (u₀ x - u x) ^ 2) Ω)
    (hint_reg : IntegrableOn (fun x ↦ R (‖gradient u x‖ ^ 2)) Ω) (φ : 𝓓(Ω, ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦ variationalEnergy Ω η u₀ R (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)))
      (-∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (spatialDiv (fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y) x +
          η * (u₀ x - u x))) 0 := by
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y
  have hfid := hasDerivAt_setIntegral_fidelity_testFunction Ω u₀ u hu hu₀ hint_fid φ
  have hreg := hasDerivAt_setIntegral_regularizer_testFunction Ω u hu hε hR hint_reg φ
  have hcomb := (hfid.const_mul (η / 2)).add (hreg.const_mul (1 / 2))
  have hdivW_cont := (contDiffOn_flux_and_continuousOn_spatialDiv Ω hu hε hR).2
  have hint1 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x) := by
    simpa [smul_eq_mul] using
      φ.integrable_smul (hdivW_cont.locallyIntegrableOn Ω.isOpen.measurableSet)
  have hint2 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x)) := by
    simpa [smul_eq_mul] using
      φ.integrable_smul ((hu₀.sub hu.continuousOn).locallyIntegrableOn Ω.isOpen.measurableSet)
  convert hcomb using 1
  · ext t; exact variationalEnergy_apply Ω η u₀ R _
  · have hsum :
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (spatialDiv W x + η * (u₀ x - u x)) =
          (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x) +
            η * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x) := by
      calc
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (spatialDiv W x + η * (u₀ x - u x))
          = ∫ x, ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x +
              η * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x))) :=
            integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
        _ = (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x) +
            ∫ x, η * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x)) :=
          integral_add hint1 (hint2.const_mul η)
        _ = _ := by rw [integral_const_mul]
    rw [hsum]; ring

/-- First variation of `variationalEnergy Ω η u₀ R` along any test function `φ : 𝓓(Ω, ℝ)` when `R`
is globally `C²` on `ℝ`. -/
theorem hasDerivAt_variationalEnergy_testFunction {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (η : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hu₀ : ContinuousOn u₀ Ω) {R : ℝ → ℝ} (hR : ContDiff ℝ 2 R)
    (hint_fid : IntegrableOn (fun x ↦ (u₀ x - u x) ^ 2) Ω)
    (hint_reg : IntegrableOn (fun x ↦ R (‖gradient u x‖ ^ 2)) Ω) (φ : 𝓓(Ω, ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦ variationalEnergy Ω η u₀ R (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)))
      (-∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (spatialDiv (fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y) x +
          η * (u₀ x - u x))) 0 :=
  hasDerivAt_variationalEnergy_testFunction_of_contDiffOn Ω η u₀ u hu hu₀ zero_lt_one
    hR.contDiffOn hint_fid hint_reg φ

/-- First variation of `printedVariationalEnergy Ω η u₀ R` along any test function `φ : 𝓓(Ω, ℝ)` for
`R` of class `C²` on `(-ε, ∞)` (`0 < ε`), exhibiting the factor `2` in front of the divergence term.
-/
theorem hasDerivAt_printedVariationalEnergy_testFunction_of_contDiffOn {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (η : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hu₀ : ContinuousOn u₀ Ω)
    {R : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hR : ContDiffOn ℝ 2 R (Ioi (-ε)))
    (hint_fid : IntegrableOn (fun x ↦ (u₀ x - u x) ^ 2) Ω)
    (hint_reg : IntegrableOn (fun x ↦ R (‖gradient u x‖ ^ 2)) Ω) (φ : 𝓓(Ω, ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦ printedVariationalEnergy Ω η u₀ R (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)))
      (-∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (2 * spatialDiv (fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y) x +
          η * (u₀ x - u x))) 0 := by
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y
  have hfid := hasDerivAt_setIntegral_fidelity_testFunction Ω u₀ u hu hu₀ hint_fid φ
  have hreg := hasDerivAt_setIntegral_regularizer_testFunction Ω u hu hε hR hint_reg φ
  have hcomb := (hfid.const_mul (η / 2)).add hreg
  have hdivW_cont := (contDiffOn_flux_and_continuousOn_spatialDiv Ω hu hε hR).2
  have hint1 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x) := by
    simpa [smul_eq_mul] using
      φ.integrable_smul (hdivW_cont.locallyIntegrableOn Ω.isOpen.measurableSet)
  have hint2 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x)) := by
    simpa [smul_eq_mul] using
      φ.integrable_smul ((hu₀.sub hu.continuousOn).locallyIntegrableOn Ω.isOpen.measurableSet)
  convert hcomb using 1
  · ext t; exact printedVariationalEnergy_apply Ω η u₀ R _
  · have hsum :
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (2 * spatialDiv W x + η * (u₀ x - u x)) =
          2 * (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x) +
            η * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x) := by
      calc
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (2 * spatialDiv W x + η * (u₀ x - u x))
          = ∫ x, (2 * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x) +
              η * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x))) :=
            integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
        _ = (∫ x, 2 * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * spatialDiv W x)) +
            ∫ x, η * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (u₀ x - u x)) :=
          integral_add (hint1.const_mul 2) (hint2.const_mul η)
        _ = _ := by rw [integral_const_mul, integral_const_mul]
    rw [hsum]; ring

/-- First variation of `printedVariationalEnergy Ω η u₀ R` along any test function `φ : 𝓓(Ω, ℝ)`
when `R` is globally `C²` on `ℝ`. -/
theorem hasDerivAt_printedVariationalEnergy_testFunction {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (η : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hu₀ : ContinuousOn u₀ Ω) {R : ℝ → ℝ} (hR : ContDiff ℝ 2 R)
    (hint_fid : IntegrableOn (fun x ↦ (u₀ x - u x) ^ 2) Ω)
    (hint_reg : IntegrableOn (fun x ↦ R (‖gradient u x‖ ^ 2)) Ω) (φ : 𝓓(Ω, ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦ printedVariationalEnergy Ω η u₀ R (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)))
      (-∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (2 * spatialDiv (fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y) x +
          η * (u₀ x - u x))) 0 :=
  hasDerivAt_printedVariationalEnergy_testFunction_of_contDiffOn Ω η u₀ u hu hu₀ zero_lt_one
    hR.contDiffOn hint_fid hint_reg φ

/-- Classical Euler–Lagrange equivalence on an open set `Ω` for `R` of class `C²` on `(-ε, ∞)`
(`0 < ε`): at `C²` `u` with integrable energy terms, the first variation of `variationalEnergy`
vanishes along every test function `φ : 𝓓(Ω, ℝ)` if and only if `u` satisfies the stationary
Nordström PDE `SatisfiesStationaryNordstrom Ω (fun g ↦ deriv R (g ^ 2)) η u₀ u`. -/
theorem eulerLagrange_variationalEnergy_iff_of_contDiffOn {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (η : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hu₀ : ContinuousOn u₀ Ω)
    {R : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hR : ContDiffOn ℝ 2 R (Ioi (-ε)))
    (hint_fid : IntegrableOn (fun x ↦ (u₀ x - u x) ^ 2) Ω)
    (hint_reg : IntegrableOn (fun x ↦ R (‖gradient u x‖ ^ 2)) Ω) :
    (∀ φ : 𝓓(Ω, ℝ),
      deriv (fun t : ℝ ↦ variationalEnergy Ω η u₀ R (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)))
        0 = 0) ↔
      SatisfiesStationaryNordstrom Ω (fun g ↦ deriv R (g ^ 2)) η u₀ u := by
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ deriv R (‖gradient u y‖ ^ 2) • gradient u y
  have hflux_eq : anisotropicFlux (fun g ↦ deriv R (g ^ 2)) u = W := by
    ext y; simp [anisotropicFlux_apply, W]
  let res : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ spatialDiv W x + η * (u₀ x - u x)
  obtain ⟨hW_c1, hdivW_cont⟩ := contDiffOn_flux_and_continuousOn_spatialDiv Ω hu hε hR
  have hres_cont : ContinuousOn res Ω :=
    hdivW_cont.add (continuousOn_const.mul (hu₀.sub hu.continuousOn))
  constructor
  · intro hstat
    have hzero_int : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω → ∫ x, g x • res x = 0 := by
      intro g hg hgc hgs
      let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
      have hd := (hasDerivAt_variationalEnergy_testFunction_of_contDiffOn
        Ω η u₀ u hu hu₀ hε hR hint_fid hint_reg φ).deriv
      rw [hstat φ] at hd
      have hint_eq : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * res x = 0 := by linarith
      simpa [φ, smul_eq_mul] using hint_eq
    have hae := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hres_cont.locallyIntegrableOn Ω.isOpen.measurableSet) hzero_int
    have heqOn : EqOn res 0 Ω := Measure.eqOn_of_ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr hae) hres_cont continuousOn_const
      (by rw [Ω.isOpen.interior_eq]; exact subset_closure)
    rw [satisfiesStationaryNordstrom_iff]
    intro x hx
    refine ⟨(hu.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hx), ?_, ?_⟩
    · rw [hflux_eq]
      exact (hW_c1.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    · rw [hflux_eq]; exact heqOn hx
  · intro hpde φ
    rw [satisfiesStationaryNordstrom_iff] at hpde
    have hd := (hasDerivAt_variationalEnergy_testFunction_of_contDiffOn
      Ω η u₀ u hu hu₀ hε hR hint_fid hint_reg φ).deriv
    rw [hd]
    have hzero_everywhere :
        (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (spatialDiv W x + η * (u₀ x - u x))) = 0 := by
      ext x
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
      · have h0 := (hpde x hxΩ).2.2
        rw [hflux_eq] at h0
        change (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (spatialDiv W x + η * (u₀ x - u x)) = 0
        rw [h0, mul_zero]
      · have hφ0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (φ.tsupport_subset hmem)
        change (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (spatialDiv W x + η * (u₀ x - u x)) = 0
        rw [hφ0, zero_mul]
    change -(∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (spatialDiv W x + η * (u₀ x - u x))) = 0
    rw [hzero_everywhere, Pi.zero_def, integral_zero, neg_zero]

/-- Classical Euler–Lagrange equivalence on an open set `Ω` for globally `C²` regularizer density
`R : ℝ → ℝ`. -/
theorem eulerLagrange_variationalEnergy_iff {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (η : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hu₀ : ContinuousOn u₀ Ω) {R : ℝ → ℝ} (hR : ContDiff ℝ 2 R)
    (hint_fid : IntegrableOn (fun x ↦ (u₀ x - u x) ^ 2) Ω)
    (hint_reg : IntegrableOn (fun x ↦ R (‖gradient u x‖ ^ 2)) Ω) :
    (∀ φ : 𝓓(Ω, ℝ),
      deriv (fun t : ℝ ↦ variationalEnergy Ω η u₀ R (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ)))
        0 = 0) ↔
      SatisfiesStationaryNordstrom Ω (fun g ↦ deriv R (g ^ 2)) η u₀ u :=
  eulerLagrange_variationalEnergy_iff_of_contDiffOn Ω η u₀ u hu hu₀ zero_lt_one
    hR.contDiffOn hint_fid hint_reg

/-- For `0 < ε`, `elasticNetRegRegularizer dp K ε` is `C^∞`-smooth on `(-ε, ∞)`. -/
theorem contDiffOn_elasticNetRegRegularizer (dp K : ℝ) {ε : ℝ} :
    ContDiffOn ℝ ⊤ (elasticNetRegRegularizer dp K ε) (Ioi (-ε)) := by
  rw [elasticNetRegRegularizer_def]
  have hadd : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ s + ε) (Ioi (-ε)) := contDiffOn_id.add contDiffOn_const
  exact (hadd.rpow_const_of_ne fun s hs ↦ by linarith [mem_Ioi.mp hs]).add
    (contDiffOn_const.mul contDiffOn_id)

/-- Exact coincidence of the Euler–Lagrange stationarity condition for `variationalEnergy` with
`elasticNetRegRegularizer dp K ε` (`0 < ε`) and the stationary Nordström PDE with diffusivity
`elasticNetRegDiffusivity dp K ε`. -/
theorem eulerLagrange_elasticNetReg_iff {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (dp K : ℝ) {ε : ℝ} (hε : 0 < ε) (η : ℝ)
    (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hu₀ : ContinuousOn u₀ Ω)
    (hint_fid : IntegrableOn (fun x ↦ (u₀ x - u x) ^ 2) Ω)
    (hint_reg : IntegrableOn (fun x ↦ elasticNetRegRegularizer dp K ε (‖gradient u x‖ ^ 2)) Ω) :
    (∀ φ : 𝓓(Ω, ℝ),
      deriv (fun t : ℝ ↦
        variationalEnergy Ω η u₀ (elasticNetRegRegularizer dp K ε)
          (u + t • (φ : EuclideanSpace ℝ (Fin d) → ℝ))) 0 = 0) ↔
      SatisfiesStationaryNordstrom Ω (elasticNetRegDiffusivity dp K ε) η u₀ u := by
  have hR : ContDiffOn ℝ 2 (elasticNetRegRegularizer dp K ε) (Ioi (-ε)) :=
    (contDiffOn_elasticNetRegRegularizer dp K).of_le (by simp)
  rw [eulerLagrange_variationalEnergy_iff_of_contDiffOn Ω η u₀ u hu hu₀ hε hR hint_fid hint_reg,
    funext (deriv_elasticNetRegRegularizer_sq dp K hε)]

end VariationalEulerLagrange

/-! ### Section 3.3: Constrained Split Minimization and ADMM Subproblem Theory -/

section SplitADMM

/-- Exact equivalence between the equality-constrained split minimization problem
`min_{v, u : u - v = 0} (h(v) + g(u))` (bundling feasibility `(vStar, uStar) ∈ {p | p.2 - p.1 = 0}`
with `IsMinOn`) and unconstrained minimization of `u ↦ h(u) + g(u)`. -/
theorem splitConstrained_isMinOn_iff {E α : Type*} [AddGroup E] [Add α] [Preorder α]
    (h g : E → α) (vStar uStar : E) :
    ((vStar, uStar) ∈ {p : E × E | p.2 - p.1 = 0} ∧
        IsMinOn (fun p : E × E ↦ h p.1 + g p.2) {p | p.2 - p.1 = 0} (vStar, uStar)) ↔
      uStar = vStar ∧ IsMinOn (fun u ↦ h u + g u) Set.univ uStar := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have heq : uStar = vStar := sub_eq_zero.mp hfeas
    refine ⟨heq, fun u _ ↦ ?_⟩
    have hu : (u, u) ∈ {p : E × E | p.2 - p.1 = 0} := sub_self u
    simpa [heq] using hmin hu
  · rintro ⟨rfl, hmin⟩
    refine ⟨sub_self uStar, fun ⟨v, u⟩ hvu ↦ ?_⟩
    obtain rfl : u = v := sub_eq_zero.mp hvu
    exact hmin (Set.mem_univ u)

/-- Along the feasible diagonal `(uStar, uStar)`, `IsMinOn` on `{p | p.2 - p.1 = 0}` is equivalent
to unconstrained `IsMinOn` of `u ↦ h u + g u` on `Set.univ`. -/
private lemma splitDiagonal_isMinOn_iff {E α : Type*} [AddGroup E] [Add α] [Preorder α]
    (h g : E → α) (uStar : E) :
    IsMinOn (fun p : E × E ↦ h p.1 + g p.2) {p | p.2 - p.1 = 0} (uStar, uStar) ↔
      IsMinOn (fun u ↦ h u + g u) Set.univ uStar := by
  simpa using splitConstrained_isMinOn_iff h g uStar uStar

/-- ADMM Lagrangian `L(v, u, lam) = h(v) + g(u) + ⟪lam, -v + u⟫_ℝ` for the image-processing
splitting constraint `u - v = 0`, instantiated from `ADMM.admmLagrangian` with `A = -id`,
`B = id`, and `c = 0`. -/
noncomputable def splitAdmmLagrangian {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (h g : H → EReal) (v u lam : H) : EReal :=
  ADMM.admmLagrangian h g (-ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 v u lam

/-- Definitional unfolding of `splitAdmmLagrangian` in terms of `ADMM.admmLagrangian`. -/
theorem splitAdmmLagrangian_def {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (h g : H → EReal) (v u lam : H) :
    splitAdmmLagrangian h g v u lam =
      ADMM.admmLagrangian h g (-ContinuousLinearMap.id ℝ H)
        (ContinuousLinearMap.id ℝ H) 0 v u lam := rfl

/-- Explicit `u - v` formula for `splitAdmmLagrangian`. -/
@[simp, grind =]
theorem splitAdmmLagrangian_apply {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (h g : H → EReal) (v u lam : H) :
    splitAdmmLagrangian h g v u lam = h v + g u + (⟪lam, u - v⟫_ℝ : EReal) := by
  rw [splitAdmmLagrangian_def, ADMM.admmLagrangian_def]; simp [sub_eq_add_neg, add_comm]

/-- ADMM augmented Lagrangian `L_ρ(v, u, lam) = L(v, u, lam) + (ρ / 2) ‖u - v‖²` for the splitting
constraint `u - v = 0`, instantiated from `ADMM.admmAugLagrangian`. -/
noncomputable def splitAdmmAugLagrangian {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H → EReal) (ρ : ℝ) (v u lam : H) : EReal :=
  ADMM.admmAugLagrangian h g (-ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 ρ v u lam

/-- Definitional unfolding of `splitAdmmAugLagrangian` in terms of `ADMM.admmAugLagrangian`. -/
theorem splitAdmmAugLagrangian_def {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H → EReal) (ρ : ℝ) (v u lam : H) :
    splitAdmmAugLagrangian h g ρ v u lam =
      ADMM.admmAugLagrangian h g (-ContinuousLinearMap.id ℝ H)
        (ContinuousLinearMap.id ℝ H) 0 ρ v u lam := rfl

/-- Explicit `u - v` formula for `splitAdmmAugLagrangian`. -/
@[simp, grind =]
theorem splitAdmmAugLagrangian_apply {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H → EReal) (ρ : ℝ) (v u lam : H) :
    splitAdmmAugLagrangian h g ρ v u lam =
      h v + g u + ((⟪lam, u - v⟫_ℝ + (ρ / 2) * ‖u - v‖ ^ 2 : ℝ) : EReal) := by
  rw [splitAdmmAugLagrangian_def, ADMM.admmAugLagrangian_eq]
  have hsub : (-ContinuousLinearMap.id ℝ H) v + (ContinuousLinearMap.id ℝ H) u - 0 = u - v := by
    simp [sub_eq_add_neg, add_comm]
  rw [hsub]

/-- Saddle-point predicate for `splitAdmmLagrangian`, instantiated from `ADMM.IsAdmmSaddlePoint`.
-/
def IsSplitAdmmSaddlePoint {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H → EReal) (vStar uStar lamStar : H) : Prop :=
  ADMM.IsAdmmSaddlePoint h g (-ContinuousLinearMap.id ℝ H)
    (ContinuousLinearMap.id ℝ H) 0 vStar uStar lamStar

/-- Definitional unfolding of `IsSplitAdmmSaddlePoint`. -/
theorem isSplitAdmmSaddlePoint_def {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H → EReal) (vStar uStar lamStar : H) :
    IsSplitAdmmSaddlePoint h g vStar uStar lamStar ↔
      ADMM.IsAdmmSaddlePoint h g (-ContinuousLinearMap.id ℝ H)
        (ContinuousLinearMap.id ℝ H) 0 vStar uStar lamStar := Iff.rfl

@[simp, grind =]
theorem isSplitAdmmSaddlePoint_iff {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h g : H → EReal} {vStar uStar lamStar : H} :
    IsSplitAdmmSaddlePoint h g vStar uStar lamStar ↔
      (∀ lam, splitAdmmLagrangian h g vStar uStar lam ≤
          splitAdmmLagrangian h g vStar uStar lamStar) ∧
        (∀ v u, splitAdmmLagrangian h g vStar uStar lamStar ≤
          splitAdmmLagrangian h g v u lamStar) := by
  rw [isSplitAdmmSaddlePoint_def, ADMM.isAdmmSaddlePoint_iff]; rfl

/-- Primal feasibility of any proper saddle point of `splitAdmmLagrangian`: `h(vStar)` and
`g(uStar)` are finite and `uStar = vStar`. -/
theorem IsSplitAdmmSaddlePoint.primal_feasible {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h g : H → EReal} {vStar uStar lamStar : H}
    (hh_bot : ∀ v, h v ≠ ⊥) (hg_bot : ∀ u, g u ≠ ⊥) (hdom : ∃ v u, h v ≠ ⊤ ∧ g u ≠ ⊤)
    (hsad : IsSplitAdmmSaddlePoint h g vStar uStar lamStar) :
    h vStar ≠ ⊥ ∧ h vStar ≠ ⊤ ∧ g uStar ≠ ⊥ ∧ g uStar ≠ ⊤ ∧ uStar = vStar := by
  rw [isSplitAdmmSaddlePoint_def] at hsad
  obtain ⟨hb1, ht1, hb2, ht2, hfeas⟩ := hsad.primal_feasible hh_bot hg_bot hdom
  exact ⟨hb1, ht1, hb2, ht2, sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using hfeas)⟩

/-- Unconstrained primal optimality of any proper saddle point of `splitAdmmLagrangian`:
`h(uStar) + g(uStar) ≤ h(u) + g(u)` for every `u : H`. -/
theorem IsSplitAdmmSaddlePoint.primal_optimal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h g : H → EReal} {vStar uStar lamStar : H}
    (hh_bot : ∀ v, h v ≠ ⊥) (hg_bot : ∀ u, g u ≠ ⊥) (hdom : ∃ v u, h v ≠ ⊤ ∧ g u ≠ ⊤)
    (hsad : IsSplitAdmmSaddlePoint h g vStar uStar lamStar) (u : H) :
    h uStar + g uStar ≤ h u + g u := by
  have heq : uStar = vStar := (hsad.primal_feasible hh_bot hg_bot hdom).2.2.2.2
  rw [isSplitAdmmSaddlePoint_def] at hsad
  have hfeas : (-ContinuousLinearMap.id ℝ H) u + (ContinuousLinearMap.id ℝ H) u = 0 := by simp
  have hopt := ADMM.IsAdmmSaddlePoint.primal_optimal hh_bot hg_bot hdom hsad hfeas
  rwa [← heq] at hopt

/-- ADMM `v`-subproblem minimizer predicate for a real-valued reconstruction objective `h : H → ℝ`
at fixed `(u, lam)`, instantiated from `ADMM.IsAdmmXMin`. -/
def IsSplitAdmmVMin {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H → ℝ) (ρ : ℝ) (u lam v : H) : Prop :=
  ADMM.IsAdmmXMin h (-ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 ρ u lam v

/-- Definitional unfolding of `IsSplitAdmmVMin`. -/
theorem isSplitAdmmVMin_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H → ℝ) (ρ : ℝ) (u lam v : H) :
    IsSplitAdmmVMin h ρ u lam v ↔
      ADMM.IsAdmmXMin h (-ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 ρ u lam v :=
  Iff.rfl

@[simp, grind =]
theorem isSplitAdmmVMin_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : H → ℝ} {ρ : ℝ} {u lam v : H} :
    IsSplitAdmmVMin h ρ u lam v ↔
      ∀ y, h v - ⟪lam, v⟫_ℝ + (ρ / 2) * ‖u - v‖ ^ 2 ≤
        h y - ⟪lam, y⟫_ℝ + (ρ / 2) * ‖u - y‖ ^ 2 := by
  rw [isSplitAdmmVMin_def, ADMM.isAdmmXMin_iff]
  refine forall_congr' fun y ↦ ?_
  have hsub : ∀ w : H,
      (-ContinuousLinearMap.id ℝ H) w + (ContinuousLinearMap.id ℝ H) u - 0 = u - w := fun w ↦ by
    simp [sub_eq_add_neg, add_comm]
  rw [hsub v, hsub y]; simp [sub_eq_add_neg]

/-- Equivalence between `IsSplitAdmmVMin` and minimizing `splitAdmmAugLagrangian` in `v` when
`g(u)` is finite. -/
theorem isSplitAdmmVMin_iff_augLagrangian {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : H → ℝ} {g : H → EReal} {ρ : ℝ} {u lam v : H}
    (hg_bot : g u ≠ ⊥) (hg_top : g u ≠ ⊤) :
    IsSplitAdmmVMin h ρ u lam v ↔
      ∀ y, splitAdmmAugLagrangian (fun w ↦ (h w : EReal)) g ρ v u lam ≤
        splitAdmmAugLagrangian (fun w ↦ (h w : EReal)) g ρ y u lam := by
  rw [isSplitAdmmVMin_def, ADMM.isAdmmXMin_iff_augLagrangian hg_bot hg_top]; rfl

/-- ADMM `u`-subproblem minimizer predicate for an extended-real denoising regularizer
`g : H → EReal` at fixed `(v, lam)`, instantiated from `ADMM.IsAdmmZMin`. -/
def IsSplitAdmmUMin {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (ρ : ℝ) (v lam u : H) : Prop :=
  ADMM.IsAdmmZMin g (-ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 ρ v lam u

/-- Definitional unfolding of `IsSplitAdmmUMin`. -/
theorem isSplitAdmmUMin_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (ρ : ℝ) (v lam u : H) :
    IsSplitAdmmUMin g ρ v lam u ↔
      ADMM.IsAdmmZMin g (-ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 ρ v lam u :=
  Iff.rfl

@[simp, grind =]
theorem isSplitAdmmUMin_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → EReal} {ρ : ℝ} {v lam u : H} :
    IsSplitAdmmUMin g ρ v lam u ↔
      ∀ w, g u + ((⟪lam, u⟫_ℝ + (ρ / 2) * ‖u - v‖ ^ 2 : ℝ) : EReal) ≤
        g w + ((⟪lam, w⟫_ℝ + (ρ / 2) * ‖w - v‖ ^ 2 : ℝ) : EReal) := by
  rw [isSplitAdmmUMin_def, ADMM.isAdmmZMin_iff]
  refine forall_congr' fun w ↦ ?_
  have hsub : ∀ z : H,
      (-ContinuousLinearMap.id ℝ H) v + (ContinuousLinearMap.id ℝ H) z - 0 = z - v := fun z ↦ by
    simp [sub_eq_add_neg, add_comm]
  rw [hsub u, hsub w]; simp

/-- Dual multiplier ascent update `lam + ρ • (u - v)` for the splitting constraint `u - v = 0`,
instantiated from `ADMM.admmDualUpdate`. -/
noncomputable def splitAdmmDualUpdate {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ : ℝ) (v u lam : H) : H :=
  ADMM.admmDualUpdate (-ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 ρ v u lam

/-- Definitional unfolding of `splitAdmmDualUpdate`. -/
theorem splitAdmmDualUpdate_def {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ : ℝ) (v u lam : H) :
    splitAdmmDualUpdate ρ v u lam =
      ADMM.admmDualUpdate (-ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 ρ v u lam :=
  rfl

@[simp, grind =]
theorem splitAdmmDualUpdate_apply {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ : ℝ) (v u lam : H) :
    splitAdmmDualUpdate ρ v u lam = lam + ρ • (u - v) := by
  rw [splitAdmmDualUpdate_def, ADMM.admmDualUpdate_def]; simp [sub_eq_add_neg, add_comm]

/-- Closed-form solution `(1 / (η + ρ)) • (η • 𝒜⁻¹ f + ρ • u + lam)` of the MRI ADMM
`v`-subproblem for fidelity weight `η`, penalty `ρ`, and isometric transform `𝒜 : H ≃ₗᵢ[ℝ] H_freq`.
-/
noncomputable def mriAdmmVUpdate {H H_freq : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup H_freq] [NormedSpace ℝ H_freq]
    (η ρ : ℝ) (𝒜 : H ≃ₗᵢ[ℝ] H_freq) (f : H_freq) (u lam : H) : H :=
  (1 / (η + ρ)) • (η • 𝒜.symm f + ρ • u + lam)

/-- Function-level unfolding of `mriAdmmVUpdate`. -/
theorem mriAdmmVUpdate_def {H H_freq : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup H_freq] [NormedSpace ℝ H_freq]
    (η ρ : ℝ) (𝒜 : H ≃ₗᵢ[ℝ] H_freq) (f : H_freq) (u lam : H) :
    mriAdmmVUpdate η ρ 𝒜 f u lam = (1 / (η + ρ)) • (η • 𝒜.symm f + ρ • u + lam) := rfl

@[simp, grind =]
theorem mriAdmmVUpdate_apply {H H_freq : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup H_freq] [NormedSpace ℝ H_freq]
    (η ρ : ℝ) (𝒜 : H ≃ₗᵢ[ℝ] H_freq) (f : H_freq) (u lam : H) :
    mriAdmmVUpdate η ρ 𝒜 f u lam = (1 / (η + ρ)) • (η • 𝒜.symm f + ρ • u + lam) := rfl

/-- Exact quadratic completion-of-the-square identity for the MRI ADMM `v`-subproblem objective
around `v* = mriAdmmVUpdate η ρ 𝒜 f u lam` when `η + ρ ≠ 0`. -/
theorem mriAdmmVObjective_sub_eq_norm_sq {H H_freq : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup H_freq] [NormedSpace ℝ H_freq]
    {η ρ : ℝ} (hηρ : η + ρ ≠ 0) (𝒜 : H ≃ₗᵢ[ℝ] H_freq) (f : H_freq) (u lam v : H) :
    (mriReconObjective η 𝒜 f v - ⟪lam, v⟫_ℝ + (ρ / 2) * ‖u - v‖ ^ 2) -
      (mriReconObjective η 𝒜 f (mriAdmmVUpdate η ρ 𝒜 f u lam) -
        ⟪lam, mriAdmmVUpdate η ρ 𝒜 f u lam⟫_ℝ +
        (ρ / 2) * ‖u - mriAdmmVUpdate η ρ 𝒜 f u lam‖ ^ 2) =
      ((η + ρ) / 2) * ‖v - mriAdmmVUpdate η ρ 𝒜 f u lam‖ ^ 2 := by
  let u₀ : H := 𝒜.symm f
  let vStar : H := mriAdmmVUpdate η ρ 𝒜 f u lam
  let dVec : H := v - vStar
  have hf : 𝒜 u₀ = f := LinearIsometryEquiv.apply_symm_apply 𝒜 f
  have hv_obj := mriReconObjective_eq_spatial η 𝒜 hf v
  have hvStar_obj := mriReconObjective_eq_spatial η 𝒜 hf vStar
  have hmul_vStar : (η + ρ) • vStar = η • u₀ + ρ • u + lam := by
    change (η + ρ) • ((1 / (η + ρ)) • (η • u₀ + ρ • u + lam)) = _
    rw [smul_smul, mul_one_div_cancel hηρ, one_smul]
  have hv_u₀ : v - u₀ = (vStar - u₀) + dVec := by simp only [dVec]; abel
  have hu_v : ‖u - v‖ ^ 2 = ‖(vStar - u) + dVec‖ ^ 2 := by
    have hneg : u - v = -((vStar - u) + dVec) := by simp only [dVec]; abel
    rw [hneg, norm_neg]
  have hu_vStar : ‖u - vStar‖ ^ 2 = ‖vStar - u‖ ^ 2 := by rw [norm_sub_rev]
  have hlam_diff : ⟪lam, v⟫_ℝ - ⟪lam, vStar⟫_ℝ = ⟪lam, dVec⟫_ℝ := (inner_sub_right _ _ _).symm
  have hlin_zero : η * ⟪vStar - u₀, dVec⟫_ℝ + ρ * ⟪vStar - u, dVec⟫_ℝ - ⟪lam, dVec⟫_ℝ = 0 := by
    have hvec : η • (vStar - u₀) + ρ • (vStar - u) - lam = 0 := by
      have h1 : η • (vStar - u₀) + ρ • (vStar - u) - lam =
          (η + ρ) • vStar - (η • u₀ + ρ • u + lam) := by module
      rw [h1, hmul_vStar, sub_self]
    have hin : ⟪η • (vStar - u₀) + ρ • (vStar - u) - lam, dVec⟫_ℝ = 0 := by
      rw [hvec, inner_zero_left]
    simpa [inner_sub_left, inner_add_left, real_inner_smul_left] using hin
  change (mriReconObjective η 𝒜 f v - ⟪lam, v⟫_ℝ + (ρ / 2) * ‖u - v‖ ^ 2) -
      (mriReconObjective η 𝒜 f vStar - ⟪lam, vStar⟫_ℝ + (ρ / 2) * ‖u - vStar‖ ^ 2) =
      ((η + ρ) / 2) * ‖dVec‖ ^ 2
  rw [hv_obj, hvStar_obj, hv_u₀, hu_v, hu_vStar, norm_add_sq_real, norm_add_sq_real]
  linarith [hlam_diff, hlin_zero]

/-- Closed-form characterization of the MRI ADMM `v`-subproblem: for `0 < η` and `0 < ρ`, `vStar`
solves `IsSplitAdmmVMin (mriReconObjective η 𝒜 f) ρ u lam vStar` if and only if
`vStar = mriAdmmVUpdate η ρ 𝒜 f u lam`. -/
theorem isSplitAdmmVMin_mriReconObjective_iff {H H_freq : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup H_freq] [NormedSpace ℝ H_freq]
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (𝒜 : H ≃ₗᵢ[ℝ] H_freq)
    (f : H_freq) (u lam vStar : H) :
    IsSplitAdmmVMin (mriReconObjective η 𝒜 f) ρ u lam vStar ↔
      vStar = mriAdmmVUpdate η ρ 𝒜 f u lam := by
  have hηρ : 0 < η + ρ := add_pos hη hρ
  rw [isSplitAdmmVMin_iff]
  constructor
  · intro hmin
    have hle := hmin (mriAdmmVUpdate η ρ 𝒜 f u lam)
    have hdiff := mriAdmmVObjective_sub_eq_norm_sq hηρ.ne' 𝒜 f u lam vStar
    have hzero : ((η + ρ) / 2) * ‖vStar - mriAdmmVUpdate η ρ 𝒜 f u lam‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    have hsq : ‖vStar - mriAdmmVUpdate η ρ 𝒜 f u lam‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (half_pos hηρ).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl y
    have hdiff := mriAdmmVObjective_sub_eq_norm_sq hηρ.ne' 𝒜 f u lam y
    have hnonneg : 0 ≤ ((η + ρ) / 2) * ‖y - mriAdmmVUpdate η ρ 𝒜 f u lam‖ ^ 2 := by positivity
    linarith

/-- Augmented-Lagrangian version of the closed-form MRI ADMM `v`-subproblem characterization
whenever `g(u)` is finite (`g u ≠ ⊥` and `g u ≠ ⊤`). -/
theorem splitAdmmAugLagrangian_vMin_iff {H H_freq : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup H_freq] [NormedSpace ℝ H_freq]
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (𝒜 : H ≃ₗᵢ[ℝ] H_freq)
    (f : H_freq) {g : H → EReal} {u : H} (hg_bot : g u ≠ ⊥) (hg_top : g u ≠ ⊤)
    (lam vStar : H) :
    (∀ y, splitAdmmAugLagrangian (fun v ↦ ((mriReconObjective η 𝒜 f v : ℝ) : EReal))
        g ρ vStar u lam ≤
      splitAdmmAugLagrangian (fun v ↦ ((mriReconObjective η 𝒜 f v : ℝ) : EReal))
        g ρ y u lam) ↔
      vStar = mriAdmmVUpdate η ρ 𝒜 f u lam := by
  rw [← isSplitAdmmVMin_iff_augLagrangian hg_bot hg_top,
    isSplitAdmmVMin_mriReconObjective_iff hη hρ 𝒜 f u lam vStar]

/-- Existence and uniqueness of the MRI ADMM `v`-subproblem minimizer for `0 < η` and `0 < ρ`. -/
theorem existsUnique_isSplitAdmmVMin_mriReconObjective {H H_freq : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup H_freq] [NormedSpace ℝ H_freq]
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (𝒜 : H ≃ₗᵢ[ℝ] H_freq)
    (f : H_freq) (u lam : H) :
    ∃! vStar : H, IsSplitAdmmVMin (mriReconObjective η 𝒜 f) ρ u lam vStar :=
  ⟨mriAdmmVUpdate η ρ 𝒜 f u lam,
    (isSplitAdmmVMin_mriReconObjective_iff hη hρ 𝒜 f u lam _).mpr rfl,
    fun vStar hv ↦ (isSplitAdmmVMin_mriReconObjective_iff hη hρ 𝒜 f u lam vStar).mp hv⟩

end SplitADMM

end Papers.arxiv_2509_02342
