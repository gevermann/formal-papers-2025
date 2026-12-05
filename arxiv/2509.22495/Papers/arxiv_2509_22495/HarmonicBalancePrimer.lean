module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Coombes, H G E Meijer, "Synchrony in
   firing rate neural networks with multiple delays: A harmonic balance approach",
   arXiv:2509.22495, https://arxiv.org/abs/2509.22495. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Scalar DDE Primer for Harmonic Balance and Floquet Collocation

This module formalizes the scalar delay differential equation (DDE) primer for the harmonic
balance method and its associated Floquet stability collocation determinant:

1. **Scalar primer DDE (`primerRHS`, `primerDeriv`, `SolvesPrimer`)**:
   Logistic sigmoidal activation `F(y) = (1 + exp(-y))⁻¹`, right-hand side
   `f(x) = F(I + w x)` with explicit derivative `f'(x) = w β f(x) (1 - f(x))`, and the
   single-delay differential equation `x'(t) = -x(t) + f(x(t - τ))`.
2. **Symmetric `(2M + 1)`-point DFT/Vandermonde collocation (`hbVandermonde`,
   `hbVandermondeInv`)**:
   Centered mode indices `m ∈ {-M, ..., M}`, mode reversal `revMode`, angular frequencies
   `ω_m = 2π m / T`, collocation nodes `t_n = n T / (2M + 1)`, symmetric Vandermonde matrix
   `[S]_{nm} = exp(2π i n m / (2M + 1))`, its explicit inverse `S⁻¹ = S* / (2M + 1)`, and the
   conjugate-symmetry characterization of real sampled vectors.
3. **Trigonometric polynomial collocation and harmonic balance (`trigPoly`, `primerHBResidual`,
   `primerPhaseCondition`)**:
   `T`-periodic truncated Fourier series, exact collocation equivalence `X = S A`, nodal
   differentiation `S Ω S⁻¹` and delay `S Γ S⁻¹` operators, phase condition `x₀'(0) = 0`, and
   equivalence between vanishing harmonic balance residual and solving the DDE at the nodes.
4. **Linearized variational DDE and Floquet collocation (`SolvesPrimerVariational`,
   `primerFloquetMatrix`, `primerFloquetDet`)**:
   Floquet ansatz equivalence, time-translation zero mode `x₀'` at `λ = 0`, Floquet collocation
   matrix and determinant `ℰ(λ)`, nullspace characterization of roots, and complex-conjugate
   symmetry `ℰ(conj λ) = conj (ℰ(λ))`.

## Main declarations

- `Papers.arxiv_2509_22495.primerRHS`, `Papers.arxiv_2509_22495.hasDerivAt_primerRHS`,
  `Papers.arxiv_2509_22495.primerDeriv`, `Papers.arxiv_2509_22495.SolvesPrimer`.
- `Papers.arxiv_2509_22495.modeIndex`, `Papers.arxiv_2509_22495.revMode`,
  `Papers.arxiv_2509_22495.modeFreq`, `Papers.arxiv_2509_22495.sampleTime`,
  `Papers.arxiv_2509_22495.hbVandermonde`, `Papers.arxiv_2509_22495.hbVandermondeInv`,
  `Papers.arxiv_2509_22495.hbVandermonde_mul_inv`,
  `Papers.arxiv_2509_22495.hbVandermondeInv_mul`,
  `Papers.arxiv_2509_22495.hbVandermondeInv_mulVec_revMode_iff`.
- `Papers.arxiv_2509_22495.trigPoly`, `Papers.arxiv_2509_22495.trigPoly_periodic`,
  `Papers.arxiv_2509_22495.trigPoly_sample_eq`,
  `Papers.arxiv_2509_22495.one_add_deriv_trigPoly_sample_eq`,
  `Papers.arxiv_2509_22495.trigPoly_delay_sample_eq`,
  `Papers.arxiv_2509_22495.primerPhaseCondition`,
  `Papers.arxiv_2509_22495.primerPhaseCondition_iff`,
  `Papers.arxiv_2509_22495.primerHBResidual`,
  `Papers.arxiv_2509_22495.trigPoly_solvesPrimer_at_nodes_iff`.
- `Papers.arxiv_2509_22495.SolvesPrimerVariational`,
  `Papers.arxiv_2509_22495.floquetAnsatz_solves_linearized_iff`,
  `Papers.arxiv_2509_22495.deriv_solvesPrimerVariational_zero`,
  `Papers.arxiv_2509_22495.hbFloquetL`,
  `Papers.arxiv_2509_22495.primerFloquetMatrix`,
  `Papers.arxiv_2509_22495.primerFloquetDet`,
  `Papers.arxiv_2509_22495.trigPoly_solvesPrimerVariational_at_nodes_iff`,
  `Papers.arxiv_2509_22495.exists_ne_zero_primerFloquetMatrix_mulVec_iff`,
  `Papers.arxiv_2509_22495.primerFloquetDet_conj`.

## Source correspondence

From `mnaHarmonicBalance.tex`, Section 2
and Section 3.1:

- `\label{Activation}` and `\label{xprimer}`: `primerRHS`, `hasDerivAt_primerRHS`, `primerDeriv`,
  `SolvesPrimer`.
- `\label{Fourierx}`, and `S⁻¹ = S* / (2M + 1)`: `modeIndex`,
  `revMode`, `modeFreq`, `sampleTime`, `hbVandermonde`, `hbVandermondeInv`,
  `hbVandermonde_transpose`, `hbVandermonde_mul_inv`, `hbVandermondeInv_mul`,
  `isUnit_hbVandermonde`, `inv_hbVandermonde_eq`, `hbVandermondeInv_mulVec_revMode_iff`,
  `trigPoly`, `trigPoly_periodic`, `trigPoly_sample_eq`.
- `\label{x0}`, and `\label{Xb}`: `hasDerivAt_trigPoly`, `deriv_trigPoly_eq`,
  `hbDiffL`, `hbDiffOmega`, `hbDelayGamma`, `one_add_deriv_trigPoly_sample_eq`,
  `trigPoly_delay_sample_eq`, `primerPhaseCondition`, `primerPhaseCondition_iff`,
  `primerHBResidual`, `trigPoly_solvesPrimer_at_nodes_iff`.
- `\label{zt}`, and `ℰ(λ)`: `SolvesPrimerVariational`,
  `floquetAnsatz_solves_linearized_iff`, `deriv_solvesPrimerVariational_zero`, `hbFloquetL`,
  `primerFloquetMatrix`, `primerFloquetDet`, `trigPoly_solvesPrimerVariational_at_nodes_iff`,
  `exists_ne_zero_primerFloquetMatrix_mulVec_iff`, `primerFloquetDet_conj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_22495

open scoped Matrix

/-! ### Section 1: Scalar Primer Delay Differential Equation -/

/-- Nonlinear feedback function `f(x) = F(I + w x)` for the scalar primer DDE, using the
logistic sigmoid `F(y) = (1 + exp(-y))⁻¹` with gain `β`, background drive `I`, and self-weight
`w`. -/
noncomputable def primerRHS (β w I x : ℝ) : ℝ :=
  Real.sigmoid (β * (I + w * x))

/-- Unfolding lemma for `primerRHS`. -/
theorem primerRHS_def (β w I x : ℝ) :
    primerRHS β w I x = Real.sigmoid (β * (I + w * x)) := rfl

/-- Explicit derivative formula for `primerRHS β w I` at `x`:
`f'(x) = w * β * f(x) * (1 - f(x))`. -/
theorem hasDerivAt_primerRHS (β w I x : ℝ) :
    HasDerivAt (primerRHS β w I)
      (w * β * primerRHS β w I x * (1 - primerRHS β w I x)) x := by
  have hAff : HasDerivAt (fun y : ℝ ↦ β * (I + w * y)) (β * w) x := by
    simpa [mul_add, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id x).const_mul w).const_add I |>.const_mul β
  convert (Real.hasDerivAt_sigmoid (β * (I + w * x))).comp x hAff using 1
  · rfl
  · dsimp only [primerRHS]
    ring

/-- Derivative `f'(x) = w * β * f(x) * (1 - f(x))` of the scalar primer nonlinearity. -/
noncomputable def primerDeriv (β w I x : ℝ) : ℝ :=
  w * β * primerRHS β w I x * (1 - primerRHS β w I x)

/-- Unfolding lemma for `primerDeriv`. -/
theorem primerDeriv_def (β w I x : ℝ) :
    primerDeriv β w I x = w * β * primerRHS β w I x * (1 - primerRHS β w I x) := rfl

/-- The `deriv` of `primerRHS β w I` at `x` equals `primerDeriv β w I x`. -/
@[simp]
theorem deriv_primerRHS (β w I x : ℝ) :
    deriv (primerRHS β w I) x = primerDeriv β w I x :=
  (hasDerivAt_primerRHS β w I x).deriv

/-- Predicate expressing that `x : ℝ → ℝ` solves the scalar primer delay differential equation
`x'(t) = -x(t) + f(x(t - τ))` for all `t ∈ ℝ`. -/
def SolvesPrimer (β w I τ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (-x t + primerRHS β w I (x (t - τ))) t

/-! ### Section 2: Centered Fourier Mode Indexing and Symmetric `(2M + 1)`-Point DFT Matrix -/

/-- Centered integer Fourier mode index `m = (k : ℤ) - M ∈ {-M, ..., M}` corresponding to
`k : Fin (2 * M + 1)`. -/
def modeIndex (M : ℕ) (k : Fin (2 * M + 1)) : ℤ := (k : ℤ) - M

/-- Unfolding lemma for `modeIndex`. -/
theorem modeIndex_def (M : ℕ) (k : Fin (2 * M + 1)) : modeIndex M k = (k : ℤ) - M := rfl

/-- `modeIndex M` is injective on `Fin (2 * M + 1)`. -/
theorem modeIndex_injective (M : ℕ) : Function.Injective (modeIndex M) := by
  intro k₁ k₂ h
  ext
  simp only [modeIndex] at h
  omega

/-- Every centered mode index `modeIndex M k` satisfies `|modeIndex M k| ≤ M`. -/
theorem abs_modeIndex_le (M : ℕ) (k : Fin (2 * M + 1)) : |modeIndex M k| ≤ M := by
  simp only [modeIndex]
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Mode index reversal `k ↦ 2 * M - k` on `Fin (2 * M + 1)`, mapping mode `m` to `-m`. -/
def revMode (M : ℕ) (k : Fin (2 * M + 1)) : Fin (2 * M + 1) := ⟨2 * M - k, by omega⟩

/-- Unfolding lemma for `revMode`. -/
theorem revMode_def (M : ℕ) (k : Fin (2 * M + 1)) :
    revMode M k = ⟨2 * M - k, by omega⟩ := rfl

/-- `revMode M` is an involution on `Fin (2 * M + 1)`. -/
@[simp]
theorem revMode_revMode (M : ℕ) (k : Fin (2 * M + 1)) : revMode M (revMode M k) = k := by
  ext
  simp only [revMode]
  omega

/-- Reversing a mode negates its centered integer index:
`modeIndex M (revMode M k) = -modeIndex M k`. -/
@[simp]
theorem modeIndex_revMode (M : ℕ) (k : Fin (2 * M + 1)) :
    modeIndex M (revMode M k) = -modeIndex M k := by
  simp only [modeIndex, revMode]
  omega

private def revModeEquiv (M : ℕ) : Fin (2 * M + 1) ≃ Fin (2 * M + 1) where
  toFun := revMode M
  invFun := revMode M
  left_inv := revMode_revMode M
  right_inv := revMode_revMode M

/-- Angular frequency `ω_m = 2π m / T` for centered mode `k : Fin (2 * M + 1)` and period `T`. -/
noncomputable def modeFreq (M : ℕ) (T : ℝ) (k : Fin (2 * M + 1)) : ℝ :=
  2 * Real.pi * (modeIndex M k : ℝ) / T

/-- Unfolding lemma for `modeFreq`. -/
theorem modeFreq_def (M : ℕ) (T : ℝ) (k : Fin (2 * M + 1)) :
    modeFreq M T k = 2 * Real.pi * (modeIndex M k : ℝ) / T := rfl

/-- Mode reversal negates the angular frequency: `modeFreq M T (revMode M k) = -modeFreq M T k`. -/
@[simp]
theorem modeFreq_revMode (M : ℕ) (T : ℝ) (k : Fin (2 * M + 1)) :
    modeFreq M T (revMode M k) = -modeFreq M T k := by
  simp only [modeFreq, modeIndex_revMode, Int.cast_neg]
  ring

/-- Equispaced centered collocation time `t_n = n T / (2M + 1)` for `n : Fin (2 * M + 1)`. -/
noncomputable def sampleTime (M : ℕ) (T : ℝ) (n : Fin (2 * M + 1)) : ℝ :=
  (modeIndex M n : ℝ) * T / (2 * M + 1 : ℝ)

/-- Unfolding lemma for `sampleTime`. -/
theorem sampleTime_def (M : ℕ) (T : ℝ) (n : Fin (2 * M + 1)) :
    sampleTime M T n = (modeIndex M n : ℝ) * T / (2 * M + 1 : ℝ) := rfl

/-- Symmetric `(2M + 1) × (2M + 1)` Vandermonde/DFT collocation matrix `S` with entries
`[S]_{nm} = exp(2π i n m / (2M + 1))` for centered indices `n, m ∈ {-M, ..., M}`. -/
noncomputable def hbVandermonde (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.of fun n m ↦
    Complex.exp (2 * Real.pi * Complex.I * (modeIndex M n : ℂ) * (modeIndex M m : ℂ) /
      (2 * M + 1 : ℂ))

/-- Entrywise formula for `hbVandermonde`. -/
theorem hbVandermonde_apply (M : ℕ) (n m : Fin (2 * M + 1)) :
    hbVandermonde M n m =
      Complex.exp (2 * Real.pi * Complex.I * (modeIndex M n : ℂ) * (modeIndex M m : ℂ) /
        (2 * M + 1 : ℂ)) := rfl

/-- The collocation matrix `hbVandermonde M` is symmetric: `Sᵀ = S`. -/
theorem hbVandermonde_transpose (M : ℕ) : (hbVandermonde M)ᵀ = hbVandermonde M := by
  ext n m
  simp only [Matrix.transpose_apply, hbVandermonde_apply]
  ring_nf

/-- Explicit inverse `S⁻¹ = S* / (2M + 1)` of `hbVandermonde M`. -/
noncomputable def hbVandermondeInv (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  ((2 * M + 1 : ℂ)⁻¹) • (hbVandermonde M)ᴴ

/-- Unfolding lemma for `hbVandermondeInv`. -/
theorem hbVandermondeInv_def (M : ℕ) :
    hbVandermondeInv M = ((2 * M + 1 : ℂ)⁻¹) • (hbVandermonde M)ᴴ := rfl

private lemma star_hbVandermonde_apply (M : ℕ) (n m : Fin (2 * M + 1)) :
    starRingEnd ℂ (hbVandermonde M n m) =
      Complex.exp (-2 * Real.pi * Complex.I * (modeIndex M n : ℂ) * (modeIndex M m : ℂ) /
        (2 * M + 1 : ℂ)) := by
  rw [hbVandermonde_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_add, map_ofNat, map_one, ← Complex.ofReal_intCast,
    ← Complex.ofReal_natCast, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Entrywise formula for `hbVandermondeInv M`. -/
theorem hbVandermondeInv_apply (M : ℕ) (m n : Fin (2 * M + 1)) :
    hbVandermondeInv M m n =
      (2 * M + 1 : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (modeIndex M m : ℂ) * (modeIndex M n : ℂ) /
          (2 * M + 1 : ℂ)) := by
  rw [hbVandermondeInv_def, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  change (2 * M + 1 : ℂ)⁻¹ * starRingEnd ℂ (hbVandermonde M n m) = _
  rw [star_hbVandermonde_apply]
  ring_nf

private lemma hbVandermondeInv_transpose (M : ℕ) : (hbVandermondeInv M)ᵀ = hbVandermondeInv M := by
  ext m n
  simp only [Matrix.transpose_apply, hbVandermondeInv_apply]
  ring_nf

private lemma hbVandermonde_mul_inv_entry (M : ℕ) (n k : Fin (2 * M + 1)) :
    (hbVandermonde M * hbVandermondeInv M) n k = if n = k then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hN : (2 * M + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
  have hterm : ∀ m : Fin (2 * M + 1),
      hbVandermonde M n m * hbVandermondeInv M m k =
        (2 * M + 1 : ℂ)⁻¹ *
          (Complex.exp (-2 * Real.pi * Complex.I * ((modeIndex M n - modeIndex M k : ℤ) : ℂ) *
            (M : ℂ) / (2 * M + 1 : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * ((modeIndex M n - modeIndex M k : ℤ) : ℂ) /
            (2 * M + 1 : ℂ))) ^ (m : ℕ)) := fun m ↦ by
    rw [hbVandermonde_apply, hbVandermondeInv_apply, mul_left_comm, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [modeIndex_def, Int.cast_sub, Int.cast_natCast]
    field_simp [hN]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  set d : ℤ := modeIndex M n - modeIndex M k
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (2 * M + 1 : ℂ))
  by_cases hnk : n = k
  · subst hnk; simp [d, ζ, hN]
  · simp only [hnk, ↓reduceIte]
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (fun h ↦ hnk (modeIndex_injective M h))
    have hd_abs : d.natAbs < (2 * M + 1 : ℤ).natAbs := by
      have hn := n.isLt; have hk := k.isLt
      have hd_def : d = (n : ℤ) - (k : ℤ) := by simp [d, modeIndex]
      omega
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨q, hq⟩ := hζ1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (d : ℂ) = (((2 * M + 1 : ℤ) * q : ℤ) : ℂ) := by
        calc
          (d : ℂ) = (2 * Real.pi * Complex.I * (d : ℂ) / (2 * M + 1 : ℂ)) *
              (2 * M + 1 : ℂ) / (2 * Real.pi * Complex.I) := by field_simp [hN, h2piI]
          _ = (q * (2 * Real.pi * Complex.I)) * (2 * M + 1 : ℂ) / (2 * Real.pi * Complex.I) := by
            rw [hq]
          _ = (((2 * M + 1 : ℤ) * q : ℤ) : ℂ) := by push_cast; field_simp [h2piI]
      exact hd_ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨q, by exact_mod_cast hdiv⟩ hd_abs)
    have hpow : ζ ^ (2 * M + 1) = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have hexp : ((2 * M + 1 : ℕ) : ℂ) *
          (2 * Real.pi * Complex.I * (d : ℂ) / (2 * M + 1 : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hN]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hsum : ∑ m : Fin (2 * M + 1), ζ ^ (m : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne, hpow, sub_self, zero_div]
    simp [hsum]

/-- Right inverse identity `S * S⁻¹ = 1` for the symmetric `(2M + 1)`-point DFT matrix `S`. -/
@[simp]
theorem hbVandermonde_mul_inv (M : ℕ) : hbVandermonde M * hbVandermondeInv M = 1 := by
  ext n k; rw [hbVandermonde_mul_inv_entry, Matrix.one_apply]

/-- Left inverse identity `S⁻¹ * S = 1` for the symmetric `(2M + 1)`-point DFT matrix `S`. -/
@[simp]
theorem hbVandermondeInv_mul (M : ℕ) : hbVandermondeInv M * hbVandermonde M = 1 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, hbVandermonde_transpose,
    hbVandermondeInv_transpose, hbVandermonde_mul_inv, Matrix.transpose_one]

/-- `hbVandermonde M` is invertible (a unit in the matrix ring). -/
theorem isUnit_hbVandermonde (M : ℕ) : IsUnit (hbVandermonde M) :=
  ⟨⟨hbVandermonde M, hbVandermondeInv M, hbVandermonde_mul_inv M, hbVandermondeInv_mul M⟩, rfl⟩

/-- Matrix inverse equality `(hbVandermonde M)⁻¹ = hbVandermondeInv M`. -/
@[simp]
theorem inv_hbVandermonde_eq (M : ℕ) : (hbVandermonde M)⁻¹ = hbVandermondeInv M :=
  Matrix.inv_eq_right_inv (hbVandermonde_mul_inv M)

private lemma star_hbVandermonde_eq_rev (M : ℕ) (n m : Fin (2 * M + 1)) :
    starRingEnd ℂ (hbVandermonde M n m) = hbVandermonde M n (revMode M m) := by
  rw [star_hbVandermonde_apply, hbVandermonde_apply, modeIndex_revMode, Int.cast_neg]; ring_nf

private lemma star_hbVandermondeInv_eq_rev (M : ℕ) (m n : Fin (2 * M + 1)) :
    starRingEnd ℂ (hbVandermondeInv M m n) = hbVandermondeInv M (revMode M m) n := by
  rw [hbVandermondeInv_apply, hbVandermondeInv_apply, modeIndex_revMode, Int.cast_neg]
  simp only [map_mul, map_inv₀, map_neg, map_add, map_ofNat, map_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_intCast, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- Reality characterization of sampled vectors via conjugate symmetry of Fourier coefficients:
`X : Fin (2 * M + 1) → ℂ` has purely real entries iff its discrete Fourier transform
`A = S⁻¹ X` satisfies `A_{-m} = A_m*` for all `m`. -/
theorem hbVandermondeInv_mulVec_revMode_iff (M : ℕ) (X : Fin (2 * M + 1) → ℂ) :
    (∀ n, (X n).im = 0) ↔
      (∀ m, (hbVandermondeInv M *ᵥ X) (revMode M m) =
        starRingEnd ℂ ((hbVandermondeInv M *ᵥ X) m)) := by
  constructor
  · intro hX m
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, star_hbVandermondeInv_eq_rev]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.conj_eq_iff_im.mpr (hX n)]
  · intro hA n
    have hXeq : hbVandermonde M *ᵥ (hbVandermondeInv M *ᵥ X) = X := by
      rw [Matrix.mulVec_mulVec, hbVandermonde_mul_inv, Matrix.one_mulVec]
    generalize hbVandermondeInv M *ᵥ X = A at hA hXeq
    rw [← Complex.conj_eq_iff_im]
    conv_lhs => rw [← hXeq]
    conv_rhs => rw [← hXeq]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, star_hbVandermonde_eq_rev, ← hA]
    exact Fintype.sum_equiv (revModeEquiv M) _ _ fun _ ↦ rfl

/-! ### Section 3: Trigonometric Polynomial Collocation and Harmonic Balance -/

/-- Truncated `T`-periodic trigonometric polynomial
`x₀(t) = ∑_{m = -M}^M A_m exp(i ω_m t)` with `ω_m = 2π m / T`. -/
noncomputable def trigPoly (M : ℕ) (T : ℝ) (A : Fin (2 * M + 1) → ℂ) (t : ℝ) : ℂ :=
  ∑ m : Fin (2 * M + 1), A m * Complex.exp (Complex.I * (modeFreq M T m : ℂ) * (t : ℂ))

/-- Unfolding lemma for `trigPoly`. -/
theorem trigPoly_def (M : ℕ) (T : ℝ) (A : Fin (2 * M + 1) → ℂ) (t : ℝ) :
    trigPoly M T A t =
      ∑ m : Fin (2 * M + 1), A m * Complex.exp (Complex.I * (modeFreq M T m : ℂ) * (t : ℂ)) :=
  rfl

/-- For `T ≠ 0`, `trigPoly M T A` is `T`-periodic: `trigPoly M T A (t + T) = trigPoly M T A t`. -/
theorem trigPoly_periodic (M : ℕ) {T : ℝ} (hT : T ≠ 0) (A : Fin (2 * M + 1) → ℂ) :
    Function.Periodic (trigPoly M T A) T := by
  intro t
  simp only [trigPoly]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hexp : Complex.I * (modeFreq M T m : ℂ) * ((t + T : ℝ) : ℂ) =
      Complex.I * (modeFreq M T m : ℂ) * (t : ℂ) +
        (modeIndex M m : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [modeFreq, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    field_simp [hTc]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Collocation identity `X = S A`: evaluating `trigPoly M T A` at the centered sample times
`sampleTime M T n` yields `hbVandermonde M *ᵥ A` whenever `T ≠ 0`. -/
theorem trigPoly_sample_eq (M : ℕ) {T : ℝ} (hT : T ≠ 0) (A : Fin (2 * M + 1) → ℂ) :
    (fun n ↦ trigPoly M T A (sampleTime M T n)) = hbVandermonde M *ᵥ A := by
  ext n
  simp only [trigPoly, Matrix.mulVec, dotProduct, hbVandermonde_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hexp : Complex.I * (modeFreq M T m : ℂ) * (sampleTime M T n : ℂ) =
      2 * Real.pi * Complex.I * (modeIndex M n : ℂ) * (modeIndex M m : ℂ) /
        (2 * M + 1 : ℂ) := by
    simp only [modeFreq, sampleTime, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one]
    field_simp [hTc]
  rw [hexp, mul_comm]

private lemma hasDerivAt_cexp_mul_ofReal (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
      (μ * Complex.exp (μ * (t : ℂ))) t := by
  have h : HasDerivAt (fun w : ℂ ↦ Complex.exp (μ * w))
      (Complex.exp (μ * (t : ℂ)) * μ) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul μ).cexp
  simpa [mul_comm] using h.comp_ofReal

/-- Explicit derivative of `trigPoly M T A` at any `t : ℝ`. -/
theorem hasDerivAt_trigPoly (M : ℕ) (T : ℝ) (A : Fin (2 * M + 1) → ℂ) (t : ℝ) :
    HasDerivAt (trigPoly M T A)
      (∑ m : Fin (2 * M + 1),
        A m * (Complex.I * (modeFreq M T m : ℂ)) *
          Complex.exp (Complex.I * (modeFreq M T m : ℂ) * (t : ℂ))) t := by
  convert HasDerivAt.sum (u := Finset.univ)
    (A := fun m (s : ℝ) ↦ A m * Complex.exp (Complex.I * (modeFreq M T m : ℂ) * (s : ℂ)))
    (fun m _ ↦ (hasDerivAt_cexp_mul_ofReal (Complex.I * (modeFreq M T m : ℂ)) t).const_mul (A m))
    using 1
  · ext s; simp [trigPoly]
  · exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Value of `deriv (trigPoly M T A) t` for any `t : ℝ`. -/
theorem deriv_trigPoly_eq (M : ℕ) (T : ℝ) (A : Fin (2 * M + 1) → ℂ) (t : ℝ) :
    deriv (trigPoly M T A) t =
      ∑ m : Fin (2 * M + 1),
        A m * (Complex.I * (modeFreq M T m : ℂ)) *
          Complex.exp (Complex.I * (modeFreq M T m : ℂ) * (t : ℂ)) :=
  (hasDerivAt_trigPoly M T A t).deriv

/-- Diagonal spectral differentiation matrix `L` with `[L]_{mm} = i ω_m`. -/
noncomputable def hbDiffL (M : ℕ) (T : ℝ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.diagonal fun m ↦ Complex.I * (modeFreq M T m : ℂ)

/-- Entrywise formula for `hbDiffL`. -/
theorem hbDiffL_apply (M : ℕ) (T : ℝ) (n m : Fin (2 * M + 1)) :
    hbDiffL M T n m = if n = m then Complex.I * (modeFreq M T n : ℂ) else 0 :=
  Matrix.diagonal_apply _ n m

/-- Diagonal operator matrix `Ω = I + L` with `[Ω]_{mm} = 1 + i ω_m`. -/
noncomputable def hbDiffOmega (M : ℕ) (T : ℝ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.diagonal fun m ↦ 1 + Complex.I * (modeFreq M T m : ℂ)

/-- Entrywise formula for `hbDiffOmega`. -/
theorem hbDiffOmega_apply (M : ℕ) (T : ℝ) (n m : Fin (2 * M + 1)) :
    hbDiffOmega M T n m = if n = m then 1 + Complex.I * (modeFreq M T n : ℂ) else 0 :=
  Matrix.diagonal_apply _ n m

/-- Diagonal spectral delay-shift matrix `Γ(τ)` with `[Γ(τ)]_{mm} = exp(-i ω_m τ)`. -/
noncomputable def hbDelayGamma (M : ℕ) (T τ : ℝ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.diagonal fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ))

/-- Entrywise formula for `hbDelayGamma`. -/
theorem hbDelayGamma_apply (M : ℕ) (T τ : ℝ) (n m : Fin (2 * M + 1)) :
    hbDelayGamma M T τ n m =
      if n = m then Complex.exp (-Complex.I * (modeFreq M T n : ℂ) * (τ : ℂ)) else 0 :=
  Matrix.diagonal_apply _ n m

private lemma trigPoly_diag_sample_eq (M : ℕ) {T : ℝ} (hT : T ≠ 0)
    (d : Fin (2 * M + 1) → ℂ) (X : Fin (2 * M + 1) → ℂ) (n : Fin (2 * M + 1)) :
    trigPoly M T (fun m ↦ d m * (hbVandermondeInv M *ᵥ X) m) (sampleTime M T n) =
      ((hbVandermonde M * Matrix.diagonal d * hbVandermondeInv M) *ᵥ X) n := by
  have hdiag : Matrix.diagonal d *ᵥ (hbVandermondeInv M *ᵥ X) =
      fun m ↦ d m * (hbVandermondeInv M *ᵥ X) m := funext fun m ↦ Matrix.mulVec_diagonal d _ m
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag]
  exact congrFun (trigPoly_sample_eq M hT (fun m ↦ d m * (hbVandermondeInv M *ᵥ X) m)) n

/-- Spectral differentiation identity at collocation nodes: for `A = S⁻¹ X`,
`deriv (trigPoly M T A) t_n = ((S L S⁻¹) *ᵥ X)_n`. -/
theorem deriv_trigPoly_sample_eq (M : ℕ) {T : ℝ} (hT : T ≠ 0) (X : Fin (2 * M + 1) → ℂ) :
    let A := hbVandermondeInv M *ᵥ X
    ∀ n : Fin (2 * M + 1),
      deriv (trigPoly M T A) (sampleTime M T n) =
        ((hbVandermonde M * hbDiffL M T * hbVandermondeInv M) *ᵥ X) n := by
  intro A n
  have h := trigPoly_diag_sample_eq M hT (fun m ↦ Complex.I * (modeFreq M T m : ℂ)) X n
  rw [hbDiffL, ← h, deriv_trigPoly_eq]
  simp only [trigPoly, A]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Combined `(1 + d/dt)` operator identity at collocation nodes: for `A = S⁻¹ X`,
`x₀(t_n) + x₀'(t_n) = ((S Ω S⁻¹) *ᵥ X)_n`. -/
theorem one_add_deriv_trigPoly_sample_eq (M : ℕ) {T : ℝ} (hT : T ≠ 0)
    (X : Fin (2 * M + 1) → ℂ) :
    let A := hbVandermondeInv M *ᵥ X
    ∀ n : Fin (2 * M + 1),
      trigPoly M T A (sampleTime M T n) + deriv (trigPoly M T A) (sampleTime M T n) =
        ((hbVandermonde M * hbDiffOmega M T * hbVandermondeInv M) *ᵥ X) n := by
  intro A n
  have h := trigPoly_diag_sample_eq M hT (fun m ↦ 1 + Complex.I * (modeFreq M T m : ℂ)) X n
  rw [hbDiffOmega, ← h, deriv_trigPoly_eq]
  simp only [trigPoly, A, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Delayed evaluation identity at collocation nodes: for `A = S⁻¹ X`,
`x₀(t_n - τ) = ((S Γ(τ) S⁻¹) *ᵥ X)_n`. -/
theorem trigPoly_delay_sample_eq (M : ℕ) {T : ℝ} (hT : T ≠ 0) (τ : ℝ)
    (X : Fin (2 * M + 1) → ℂ) :
    let A := hbVandermondeInv M *ᵥ X
    ∀ n : Fin (2 * M + 1),
      trigPoly M T A (sampleTime M T n - τ) =
        ((hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ X) n := by
  intro A n
  have h := trigPoly_diag_sample_eq M hT
    (fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ))) X n
  rw [hbDelayGamma, ← h]
  simp only [trigPoly, A]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hexp : Complex.I * (modeFreq M T m : ℂ) * ((sampleTime M T n - τ : ℝ) : ℂ) =
      -Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ) +
        Complex.I * (modeFreq M T m : ℂ) * (sampleTime M T n : ℂ) := by
    simp only [Complex.ofReal_sub]; ring
  rw [hexp, Complex.exp_add]; ring

/-- When `X : Fin (2 * M + 1) → ℝ` is real-valued, its trigonometric interpolant
`trigPoly M T (S⁻¹ X)` takes real values (`im = 0`) at every `t ∈ ℝ`. -/
theorem trigPoly_real_im_eq_zero (M : ℕ) (T : ℝ) (X : Fin (2 * M + 1) → ℝ) (t : ℝ) :
    (trigPoly M T (hbVandermondeInv M *ᵥ (Complex.ofReal ∘ X)) t).im = 0 := by
  set Xc : Fin (2 * M + 1) → ℂ := Complex.ofReal ∘ X
  set A := hbVandermondeInv M *ᵥ Xc
  have hconj : ∀ m, A (revMode M m) = starRingEnd ℂ (A m) :=
    (hbVandermondeInv_mulVec_revMode_iff M Xc).mp fun n ↦ rfl
  rw [← Complex.conj_eq_iff_im]
  simp only [trigPoly, map_sum, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  have hrev : ∀ m : Fin (2 * M + 1),
      starRingEnd ℂ (A m) * Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (t : ℂ)) =
        A (revMode M m) *
          Complex.exp (Complex.I * (modeFreq M T (revMode M m) : ℂ) * (t : ℂ)) := fun m ↦ by
    rw [hconj m, modeFreq_revMode, Complex.ofReal_neg]; ring_nf
  simp_rw [hrev]
  exact Fintype.sum_equiv (revModeEquiv M) _ _ fun _ ↦ rfl

/-- Phase condition functional `(-M, ..., 0, ..., M)ᵀ S⁻¹ X = ∑_m m (S⁻¹ X)_m` fixing the time
origin of a periodic orbit via `x₀'(0) = 0`. -/
noncomputable def primerPhaseCondition (M : ℕ) (X : Fin (2 * M + 1) → ℂ) : ℂ :=
  ∑ m : Fin (2 * M + 1), (modeIndex M m : ℂ) * (hbVandermondeInv M *ᵥ X) m

/-- Unfolding lemma for `primerPhaseCondition`. -/
theorem primerPhaseCondition_def (M : ℕ) (X : Fin (2 * M + 1) → ℂ) :
    primerPhaseCondition M X =
      ∑ m : Fin (2 * M + 1), (modeIndex M m : ℂ) * (hbVandermondeInv M *ᵥ X) m := rfl

/-- For `T ≠ 0`, the derivative of the trigonometric interpolant vanishes at `t = 0` iff
`primerPhaseCondition M X = 0`. -/
theorem primerPhaseCondition_iff (M : ℕ) {T : ℝ} (hT : T ≠ 0) (X : Fin (2 * M + 1) → ℂ) :
    deriv (trigPoly M T (hbVandermondeInv M *ᵥ X)) 0 = 0 ↔
      primerPhaseCondition M X = 0 := by
  rw [deriv_trigPoly_eq, primerPhaseCondition_def]
  have hfactor :
      (∑ m : Fin (2 * M + 1),
        (hbVandermondeInv M *ᵥ X) m * (Complex.I * (modeFreq M T m : ℂ)) *
          Complex.exp (Complex.I * (modeFreq M T m : ℂ) * ((0 : ℝ) : ℂ))) =
        (Complex.I * 2 * Real.pi / (T : ℂ)) *
          ∑ m : Fin (2 * M + 1), (modeIndex M m : ℂ) * (hbVandermondeInv M *ᵥ X) m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, modeFreq,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    ring
  rw [hfactor]
  have hc : (Complex.I * 2 * Real.pi / (T : ℂ)) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero, hT]
  simp [hc]

/-- Harmonic balance algebraic residual `(S Ω S⁻¹) *ᵥ X - f((S Γ S⁻¹) *ᵥ X)` for the scalar
primer DDE on real sampled vectors `X : Fin (2 * M + 1) → ℝ`. -/
noncomputable def primerHBResidual (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) : Fin (2 * M + 1) → ℂ :=
  let Xc : Fin (2 * M + 1) → ℂ := Complex.ofReal ∘ X
  let lhs := (hbVandermonde M * hbDiffOmega M T * hbVandermondeInv M) *ᵥ Xc
  let delayed := (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ Xc
  fun n ↦ lhs n - (primerRHS β w I (delayed n).re : ℂ)

/-- Unfolding lemma for `primerHBResidual`. -/
theorem primerHBResidual_def (M : ℕ) (β w I τ T : ℝ) (X : Fin (2 * M + 1) → ℝ) :
    primerHBResidual M β w I τ T X =
      let Xc : Fin (2 * M + 1) → ℂ := Complex.ofReal ∘ X
      let lhs := (hbVandermonde M * hbDiffOmega M T * hbVandermondeInv M) *ᵥ Xc
      let delayed := (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ Xc
      fun n ↦ lhs n - (primerRHS β w I (delayed n).re : ℂ) := rfl

/-- Collocation equivalence for the harmonic balance equation: for `T ≠ 0`, `primerHBResidual`
vanishes iff the trigonometric interpolant `x₀ = trigPoly M T (S⁻¹ X)` satisfies the scalar primer
DDE at every collocation node `t_n = sampleTime M T n`. -/
theorem trigPoly_solvesPrimer_at_nodes_iff (M : ℕ) (β w I τ : ℝ) {T : ℝ} (hT : T ≠ 0)
    (X : Fin (2 * M + 1) → ℝ) :
    primerHBResidual M β w I τ T X = 0 ↔
      let x₀ := trigPoly M T (hbVandermondeInv M *ᵥ (Complex.ofReal ∘ X))
      ∀ n : Fin (2 * M + 1),
        x₀ (sampleTime M T n) + deriv x₀ (sampleTime M T n) =
          (primerRHS β w I
            (((hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ
              (Complex.ofReal ∘ X)) n).re : ℂ) := by
  simp only [primerHBResidual_def, funext_iff, Pi.zero_apply, sub_eq_zero]
  refine forall_congr' fun n ↦ ?_
  rw [one_add_deriv_trigPoly_sample_eq M hT (Complex.ofReal ∘ X) n]

/-! ### Section 4: Linearized Variational DDE, Time-Translation Zero Mode, and Floquet Determinant
-/

/-- Linearized variational DDE along `x₀` with Floquet exponent `lam : ℂ`:
`(λ + 1 + d/dt) z(t) = exp(-λ τ) f'(x₀(t - τ)) z(t - τ)`. -/
def SolvesPrimerVariational (β w I τ : ℝ) (x₀ : ℝ → ℝ) (lam : ℂ) (z : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt z
      (-(lam + 1) * z t +
        Complex.exp (-lam * (τ : ℂ)) * (primerDeriv β w I (x₀ (t - τ)) : ℂ) * z (t - τ)) t

/-- Floquet ansatz equivalence: `y(t) = exp(λ t) z(t)` solves the linearized DDE
`y'(t) = -y(t) + f'(x₀(t - τ)) y(t - τ)` for all `t ∈ ℝ` iff `z` satisfies
`SolvesPrimerVariational β w I τ x₀ lam z`. -/
theorem floquetAnsatz_solves_linearized_iff (β w I τ : ℝ) (x₀ : ℝ → ℝ) (lam : ℂ)
    (z : ℝ → ℂ) :
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * z s)
        (-(Complex.exp (lam * (t : ℂ)) * z t) +
          (primerDeriv β w I (x₀ (t - τ)) : ℂ) *
            (Complex.exp (lam * ((t - τ : ℝ) : ℂ)) * z (t - τ))) t) ↔
      SolvesPrimerVariational β w I τ x₀ lam z := by
  have hexp_sub : ∀ (μ : ℂ) (a b : ℝ),
      Complex.exp (μ * (a : ℂ)) * Complex.exp (-μ * (b : ℂ)) =
        Complex.exp (μ * ((a - b : ℝ) : ℂ)) := fun μ a b ↦ by
    rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_sub]; ring
  constructor
  · intro hy t
    have hneg := (hasDerivAt_cexp_mul_ofReal (-lam) t).mul (hy t)
    have hcongr : ((fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ))) *
        fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * z s) = z := by
      ext s; rw [Pi.mul_apply, ← mul_assoc, ← Complex.exp_add]; simp
    rw [hcongr] at hneg
    have h1 : Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * ((t - τ : ℝ) : ℂ)) =
        Complex.exp (-lam * (τ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_sub]; ring
    convert hneg using 1
    calc
      -(lam + 1) * z t +
          Complex.exp (-lam * (τ : ℂ)) * (primerDeriv β w I (x₀ (t - τ)) : ℂ) * z (t - τ)
        = (-lam * (Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * (t : ℂ))) * z t -
            (Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * (t : ℂ))) * z t) +
            (primerDeriv β w I (x₀ (t - τ)) : ℂ) *
              (Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * ((t - τ : ℝ) : ℂ))) *
              z (t - τ) := by rw [h1, h2]; ring
      _ = -lam * Complex.exp (-lam * (t : ℂ)) * (Complex.exp (lam * (t : ℂ)) * z t) +
            Complex.exp (-lam * (t : ℂ)) *
              (-(Complex.exp (lam * (t : ℂ)) * z t) +
                (primerDeriv β w I (x₀ (t - τ)) : ℂ) *
                  (Complex.exp (lam * ((t - τ : ℝ) : ℂ)) * z (t - τ))) := by ring
  · intro hz t
    convert (hasDerivAt_cexp_mul_ofReal lam t).mul (hz t) using 1
    rw [← hexp_sub lam t τ]; ring

/-- Time-translation zero mode: if `x₀` is a `C²` solution of the scalar primer DDE, then its
derivative `t ↦ Complex.ofReal (deriv x₀ t)` solves the linearized variational equation at
`λ = 0`. -/
theorem deriv_solvesPrimerVariational_zero (β w I τ : ℝ) (x₀ : ℝ → ℝ)
    (hx₀ : SolvesPrimer β w I τ x₀) (hC2 : ContDiff ℝ 2 x₀) :
    SolvesPrimerVariational β w I τ x₀ 0 (fun t ↦ Complex.ofReal (deriv x₀ t)) := by
  intro t
  have hdiff : Differentiable ℝ x₀ := hC2.differentiable (by norm_num)
  have hderiv_eq : deriv x₀ = fun s : ℝ ↦ -x₀ s + primerRHS β w I (x₀ (s - τ)) := by
    ext s
    exact (hx₀ s).deriv
  have h1 : HasDerivAt (fun s : ℝ ↦ -x₀ s) (-deriv x₀ t) t := (hdiff t).hasDerivAt.neg
  have hshift : HasDerivAt (fun s : ℝ ↦ x₀ (s - τ)) (deriv x₀ (t - τ)) t := by
    simpa [Function.comp_def] using
      (hdiff (t - τ)).hasDerivAt.comp t ((hasDerivAt_id (t : ℝ)).sub_const τ)
  have h2 : HasDerivAt (fun s : ℝ ↦ primerRHS β w I (x₀ (s - τ)))
      (primerDeriv β w I (x₀ (t - τ)) * deriv x₀ (t - τ)) t := by
    rw [primerDeriv_def]
    simpa [Function.comp_def] using (hasDerivAt_primerRHS β w I (x₀ (t - τ))).comp t hshift
  have hreal : HasDerivAt (deriv x₀)
      (-deriv x₀ t + primerDeriv β w I (x₀ (t - τ)) * deriv x₀ (t - τ)) t :=
    (congrArg (fun f ↦ HasDerivAt f _ t) hderiv_eq).mpr (h1.add h2)
  convert hreal.ofReal_comp using 1
  simp only [neg_zero, zero_mul, Complex.exp_zero, zero_add, one_mul, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- Diagonal Floquet spectral operator `ℒ(λ)` with `[ℒ(λ)]_{mm} = λ + 1 + i ω_m`. -/
noncomputable def hbFloquetL (M : ℕ) (T : ℝ) (lam : ℂ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.diagonal fun m ↦ lam + 1 + Complex.I * (modeFreq M T m : ℂ)

/-- Entrywise formula for `hbFloquetL`. -/
theorem hbFloquetL_apply (M : ℕ) (T : ℝ) (lam : ℂ) (n m : Fin (2 * M + 1)) :
    hbFloquetL M T lam n m =
      if n = m then lam + 1 + Complex.I * (modeFreq M T n : ℂ) else 0 :=
  Matrix.diagonal_apply _ n m

/-- Floquet collocation matrix
`S ℒ(λ) S⁻¹ - exp(-λ τ) Df((S Γ S⁻¹) *ᵥ X) S Γ S⁻¹` for the scalar primer DDE. -/
noncomputable def primerFloquetMatrix (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) (lam : ℂ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  let delayed := (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ
    (Complex.ofReal ∘ X)
  let dfDiag : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
    Matrix.diagonal fun n ↦ (primerDeriv β w I (delayed n).re : ℂ)
  hbVandermonde M * hbFloquetL M T lam * hbVandermondeInv M -
    Complex.exp (-lam * (τ : ℂ)) •
      (dfDiag * (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M))

/-- Floquet collocation determinant `ℰ(λ) = det(primerFloquetMatrix M β w I τ T X lam)`. -/
noncomputable def primerFloquetDet (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) (lam : ℂ) : ℂ :=
  (primerFloquetMatrix M β w I τ T X lam).det

/-- Unfolding lemma for `primerFloquetDet`. -/
theorem primerFloquetDet_def (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) (lam : ℂ) :
    primerFloquetDet M β w I τ T X lam = (primerFloquetMatrix M β w I τ T X lam).det := rfl

private lemma primerFloquetMatrix_apply (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) (lam : ℂ) (n k : Fin (2 * M + 1)) :
    primerFloquetMatrix M β w I τ T X lam n k =
      (hbVandermonde M * hbFloquetL M T lam * hbVandermondeInv M) n k -
        Complex.exp (-lam * (τ : ℂ)) *
          (primerDeriv β w I
            (((hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ
              (Complex.ofReal ∘ X)) n).re : ℂ) *
          (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k := by
  simp only [primerFloquetMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul]
  ring

/-- Collocation equivalence for the linearized Floquet equation: for `T ≠ 0`,
`primerFloquetMatrix M β w I τ T X lam *ᵥ Z = 0` iff the trigonometric interpolant
`z = trigPoly M T (S⁻¹ Z)` satisfies the variational equation at every node
`t_n = sampleTime M T n`. -/
theorem trigPoly_solvesPrimerVariational_at_nodes_iff (M : ℕ) (β w I τ : ℝ)
    {T : ℝ} (hT : T ≠ 0) (X : Fin (2 * M + 1) → ℝ) (lam : ℂ)
    (Z : Fin (2 * M + 1) → ℂ) :
    primerFloquetMatrix M β w I τ T X lam *ᵥ Z = 0 ↔
      let x₀ := trigPoly M T (hbVandermondeInv M *ᵥ (Complex.ofReal ∘ X))
      let z := trigPoly M T (hbVandermondeInv M *ᵥ Z)
      ∀ n : Fin (2 * M + 1),
        HasDerivAt z
          (-(lam + 1) * z (sampleTime M T n) +
            Complex.exp (-lam * (τ : ℂ)) *
              (primerDeriv β w I (x₀ (sampleTime M T n - τ)).re : ℂ) *
              z (sampleTime M T n - τ))
          (sampleTime M T n) := by
  dsimp only
  set x₀ := trigPoly M T (hbVandermondeInv M *ᵥ (Complex.ofReal ∘ X))
  set z := trigPoly M T (hbVandermondeInv M *ᵥ Z)
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (deriv z t) t :=
    fun t ↦ (hasDerivAt_trigPoly M T (hbVandermondeInv M *ᵥ Z) t).differentiableAt.hasDerivAt
  have hx₀_delay := trigPoly_delay_sample_eq M hT τ (Complex.ofReal ∘ X)
  have hz_delay := trigPoly_delay_sample_eq M hT τ Z
  have hz_lhs : ∀ n : Fin (2 * M + 1),
      (lam + 1) * z (sampleTime M T n) + deriv z (sampleTime M T n) =
        ((hbVandermonde M * hbFloquetL M T lam * hbVandermondeInv M) *ᵥ Z) n := by
    intro n
    have hdiag := trigPoly_diag_sample_eq M hT
      (fun m ↦ lam + 1 + Complex.I * (modeFreq M T m : ℂ)) Z n
    rw [hbFloquetL, ← hdiag, deriv_trigPoly_eq]
    simp only [z, trigPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [funext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [Pi.zero_apply]
  have hhas : ∀ rhs : ℂ, HasDerivAt z rhs (sampleTime M T n) ↔ deriv z (sampleTime M T n) = rhs :=
    fun rhs ↦ ⟨fun h ↦ (hz_deriv (sampleTime M T n)).unique h,
      fun h ↦ h ▸ hz_deriv (sampleTime M T n)⟩
  rw [hhas]
  have hrow : (primerFloquetMatrix M β w I τ T X lam *ᵥ Z) n =
      ((hbVandermonde M * hbFloquetL M T lam * hbVandermondeInv M) *ᵥ Z) n -
        Complex.exp (-lam * (τ : ℂ)) *
          (primerDeriv β w I (x₀ (sampleTime M T n - τ)).re : ℂ) *
          z (sampleTime M T n - τ) := by
    have hx₀' := hx₀_delay n
    have hz' := hz_delay n
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_assoc] at hx₀' hz'
    simp only [Matrix.mulVec, dotProduct, primerFloquetMatrix_apply, Matrix.mul_assoc, sub_mul,
      Finset.sum_sub_distrib, ← hx₀']
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← hz']
  rw [hrow, ← hz_lhs n, sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

/-- Nontrivial nullspace characterization: `primerFloquetMatrix` has a nonzero nullvector `Z` iff
`primerFloquetDet M β w I τ T X lam = 0`. -/
theorem exists_ne_zero_primerFloquetMatrix_mulVec_iff (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) (lam : ℂ) :
    (∃ Z ≠ 0, primerFloquetMatrix M β w I τ T X lam *ᵥ Z = 0) ↔
      primerFloquetDet M β w I τ T X lam = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

private lemma hbConj_diag_apply (M : ℕ) (d : Fin (2 * M + 1) → ℂ) (n k : Fin (2 * M + 1)) :
    (hbVandermonde M * Matrix.diagonal d * hbVandermondeInv M) n k =
      ∑ m : Fin (2 * M + 1), hbVandermonde M n m * d m * hbVandermondeInv M m k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_diagonal]

private lemma star_hbConj_diag_entry (M : ℕ) (d₁ d₂ : Fin (2 * M + 1) → ℂ)
    (hrev : ∀ m, starRingEnd ℂ (d₁ m) = d₂ (revMode M m)) (n k : Fin (2 * M + 1)) :
    starRingEnd ℂ ((hbVandermonde M * Matrix.diagonal d₁ * hbVandermondeInv M) n k) =
      (hbVandermonde M * Matrix.diagonal d₂ * hbVandermondeInv M) n k := by
  rw [hbConj_diag_apply, hbConj_diag_apply, map_sum]
  have hterm : ∀ m : Fin (2 * M + 1),
      starRingEnd ℂ (hbVandermonde M n m * d₁ m * hbVandermondeInv M m k) =
        hbVandermonde M n (revMode M m) * d₂ (revMode M m) *
          hbVandermondeInv M (revMode M m) k := fun m ↦ by
    simp only [map_mul, star_hbVandermonde_eq_rev, hrev m, star_hbVandermondeInv_eq_rev]
  simp_rw [hterm]
  exact Fintype.sum_equiv (revModeEquiv M) _ _ fun _ ↦ rfl

private lemma primerFloquetMatrix_conj_eq_map (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) (lam : ℂ) :
    primerFloquetMatrix M β w I τ T X (starRingEnd ℂ lam) =
      (primerFloquetMatrix M β w I τ T X lam).map (starRingEnd ℂ) := by
  ext n k
  have hL :
      (hbVandermonde M * hbFloquetL M T (starRingEnd ℂ lam) * hbVandermondeInv M) n k =
        starRingEnd ℂ ((hbVandermonde M * hbFloquetL M T lam * hbVandermondeInv M) n k) := by
    refine (star_hbConj_diag_entry M _ _ (fun m ↦ ?_) n k).symm
    simp only [map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, modeFreq_revMode,
      Complex.ofReal_neg]
    ring
  have hgamma :
      (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k =
        starRingEnd ℂ ((hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k) := by
    refine (star_hbConj_diag_entry M _ _ (fun m ↦ ?_) n k).symm
    rw [← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, modeFreq_revMode,
      Complex.ofReal_neg]
    ring_nf
  have hexp : Complex.exp (-(starRingEnd ℂ lam) * (τ : ℂ)) =
      starRingEnd ℂ (Complex.exp (-lam * (τ : ℂ))) := by rw [← Complex.exp_conj]; simp
  rw [Matrix.map_apply, primerFloquetMatrix_apply, primerFloquetMatrix_apply, map_sub, map_mul,
    map_mul, Complex.conj_ofReal]
  conv_lhs => rw [hL, hexp, hgamma]

/-- Complex-conjugate symmetry of the Floquet collocation determinant:
`ℰ(conj λ) = conj (ℰ(λ))` for all `λ ∈ ℂ`. -/
theorem primerFloquetDet_conj (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) (lam : ℂ) :
    primerFloquetDet M β w I τ T X (starRingEnd ℂ lam) =
      starRingEnd ℂ (primerFloquetDet M β w I τ T X lam) := by
  simpa [primerFloquetDet, primerFloquetMatrix_conj_eq_map] using
    (RingHom.map_det (starRingEnd ℂ) (primerFloquetMatrix M β w I τ T X lam)).symm

/-! ### Section 5: Steady-State Collocation and Zero-Eigenvalue Sanity Check -/

private lemma hbVandermondeInv_mulVec_const (M : ℕ) (c : ℂ) (m : Fin (2 * M + 1)) :
    (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) m =
      if modeIndex M m = 0 then c else 0 := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin (2 * M + 1), modeIndex M m₀ = 0 :=
    ⟨⟨M, by omega⟩, by simp [modeIndex]⟩
  have hcol : (fun _ : Fin (2 * M + 1) ↦ c) =
      hbVandermonde M *ᵥ fun k ↦ if k = m₀ then c else 0 := by
    ext n
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hbVandermonde_apply, hm₀]
    simp
  have hinv : hbVandermondeInv M *ᵥ (hbVandermonde M *ᵥ fun k ↦ if k = m₀ then c else 0) =
      fun k ↦ if k = m₀ then c else 0 := by
    rw [Matrix.mulVec_mulVec, hbVandermondeInv_mul, Matrix.one_mulVec]
  rw [hcol, hinv]
  by_cases hm : m = m₀
  · subst hm; simp [hm₀]
  · have hne : modeIndex M m ≠ 0 := fun h ↦ hm (modeIndex_injective M (h.trans hm₀.symm))
    simp [hm, hne]

private lemma hbConj_diag_mulVec_const (M : ℕ) (d : Fin (2 * M + 1) → ℂ)
    (hd : ∀ m, modeIndex M m = 0 → d m = 1) (c : ℂ) :
    (hbVandermonde M * Matrix.diagonal d * hbVandermondeInv M) *ᵥ
      (fun _ : Fin (2 * M + 1) ↦ c) = fun _ ↦ c := by
  have hdiag : Matrix.diagonal d *ᵥ (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) =
      fun m ↦ d m * (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) m :=
    funext fun m ↦ Matrix.mulVec_diagonal d _ m
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag]
  have hvec : (fun m ↦ d m * (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) m) =
      hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c := by
    ext m
    rw [hbVandermondeInv_mulVec_const]
    split_ifs with hm
    · rw [hd m hm, one_mul]
    · simp
  rw [hvec, Matrix.mulVec_mulVec, hbVandermonde_mul_inv, Matrix.one_mulVec]

/-- At any steady state `x₀ = f(x₀)`, the constant sample vector `X = (x₀, ..., x₀)` solves
both the harmonic balance equations (`primerHBResidual = 0`) and the phase condition
(`primerPhaseCondition = 0`) for every truncation order `M` and period `T`. -/
theorem primerHBResidual_const_eq_zero (M : ℕ) (β w I τ T : ℝ)
    {x₀ : ℝ} (hx₀ : primerRHS β w I x₀ = x₀) :
    primerHBResidual M β w I τ T (fun _ ↦ x₀) = 0 ∧
      primerPhaseCondition M (Complex.ofReal ∘ fun _ ↦ x₀) = 0 := by
  have hlhs := hbConj_diag_mulVec_const M (fun m ↦ 1 + Complex.I * (modeFreq M T m : ℂ))
    (fun m hm ↦ by simp [modeFreq, hm]) (x₀ : ℂ)
  have hdel := hbConj_diag_mulVec_const M
    (fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ)))
    (fun m hm ↦ by simp [modeFreq, hm]) (x₀ : ℂ)
  refine ⟨?_, ?_⟩
  · ext n
    change ((hbVandermonde M * hbDiffOmega M T * hbVandermondeInv M) *ᵥ
        fun _ : Fin (2 * M + 1) ↦ (x₀ : ℂ)) n -
      (primerRHS β w I (((hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ
        fun _ : Fin (2 * M + 1) ↦ (x₀ : ℂ)) n).re : ℂ) = 0
    rw [hbDiffOmega, hbDelayGamma, hlhs, hdel]; simp [hx₀]
  · simp only [primerPhaseCondition_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    change (modeIndex M m : ℂ) *
      (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ (x₀ : ℂ)) m = 0
    rw [hbVandermondeInv_mulVec_const]; split_ifs with hm <;> simp [hm]

/-- At any steady state `x₀` with `primerDeriv β w I x₀ = 1` (saddle-node / fold threshold),
`λ = 0` is a root of `primerFloquetDet` for every truncation order `M`. -/
theorem primerFloquetDet_zero_const_eq_zero (M : ℕ) (β w I τ T : ℝ)
    {x₀ : ℝ} (hderiv : primerDeriv β w I x₀ = 1) :
    primerFloquetDet M β w I τ T (fun _ ↦ x₀) 0 = 0 := by
  rw [← exists_ne_zero_primerFloquetMatrix_mulVec_iff]
  refine ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h ⟨0, by omega⟩, ?_⟩
  have hdel : ((hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ
      (Complex.ofReal ∘ fun _ : Fin (2 * M + 1) ↦ x₀)) = fun _ ↦ (x₀ : ℂ) :=
    hbConj_diag_mulVec_const M
      (fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ)))
      (fun m hm ↦ by simp [modeFreq, hm]) (x₀ : ℂ)
  have hL := hbConj_diag_mulVec_const M
    (fun m ↦ (0 : ℂ) + 1 + Complex.I * (modeFreq M T m : ℂ))
    (fun m hm ↦ by simp [modeFreq, hm]) (1 : ℂ)
  have hG := hbConj_diag_mulVec_const M
    (fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ)))
    (fun m hm ↦ by simp [modeFreq, hm]) (1 : ℂ)
  ext n
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  have hterm : ∀ k : Fin (2 * M + 1),
      primerFloquetMatrix M β w I τ T (fun _ ↦ x₀) 0 n k =
        (hbVandermonde M * hbFloquetL M T 0 * hbVandermondeInv M) n k -
          (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k := fun k ↦ by
    rw [primerFloquetMatrix_apply, hdel]; simp [hderiv]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hLn : ∑ k : Fin (2 * M + 1),
      (hbVandermonde M * hbFloquetL M T 0 * hbVandermondeInv M) n k = 1 := by
    simpa [hbFloquetL, Matrix.mulVec, dotProduct] using congrFun hL n
  have hGn : ∑ k : Fin (2 * M + 1),
      (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k = 1 := by
    simpa [hbDelayGamma, Matrix.mulVec, dotProduct] using congrFun hG n
  rw [hLn, hGn, sub_self]

end Papers.arxiv_2509_22495

end
