module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09990.BosonicBathModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: Heisenberg-Picture Interaction, Magnus Commutator, and Displacement Coeffs

Formalizes the Heisenberg-picture interaction dynamics, Magnus commutator, displacement
coefficients $\mu_i(t)$, and localized Eq. (12)–(13) notes of Section 4 (`NH_open.tex`,
lines 154–178) of Duttatreya, Mohanty, and Dey (`arXiv:2511.09990v1`), under standard Lean axioms:

* Heisenberg-picture interaction Hamiltonian `interactionHamHeisenberg` (`-i` convention of
  Eq. (11)) and `interactionHamHeisenbergPlus` (`+i` convention), with exact algebraic
  Heisenberg-equation match `heisenbergModeCoeff_deriv_eq_neg_I_ad`.
* Exact Magnus commutator `commutator_interactionHamHeisenberg` (repaired Eq. (13)) and
  c-number reduction `commutator_interactionHamHeisenberg_eq`.
* Magnus displacement coefficient `displacementCoeff` ($\mu_i(t)$, Eq. (15)), integral
  representation `displacementCoeff_eq_integral`, Magnus exponent `magnusExponent` (Eq. (14)),
  and closed-form squared modulus `norm_sq_displacementCoeff`.
* Disproofs of literal Eq. (12) (`interactionHamLiteralEq12_ne_interactionHamHeisenberg`) and
  literal Eq. (13) (`commutatorLiteralEq13_ne_actual`) with concrete witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open Complex
open scoped TensorProduct ComplexConjugate

/-! ### 1. Linear Bosonic Operators and Mode Frequencies -/

/-- Linear combination $\sum_i (u_i a_i^\dagger + v_i a_i)$ in `WeylAlgebra ℂ (Fin M)`. -/
def bathLinear {M : ℕ} (u v : Fin M → ℂ) : WeylAlgebra ℂ (Fin M) :=
  ∑ i : Fin M, (u i • aDagOp i + v i • aOp i)
/-- Definitional equality for `bathLinear`. -/
theorem bathLinear_def {M : ℕ} (u v : Fin M → ℂ) :
    bathLinear u v = ∑ i : Fin M, (u i • aDagOp i + v i • aOp i) := by rfl

/-- Additivity of `bathLinear`. -/
theorem bathLinear_add {M : ℕ} (u₁ v₁ u₂ v₂ : Fin M → ℂ) :
    bathLinear (u₁ + u₂) (v₁ + v₂) = bathLinear u₁ v₁ + bathLinear u₂ v₂ := by
  simp only [bathLinear_def, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by abel

/-- Scalar homogeneity of `bathLinear`. -/
theorem bathLinear_smul {M : ℕ} (z : ℂ) (u v : Fin M → ℂ) :
    bathLinear (z • u) (z • v) = z • bathLinear u v := by
  simp only [bathLinear_def, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← smul_add, Finset.smul_sum]

/-- Interaction operator $E_1 \sigma_x \otimes \sum_i (u_i a_i^\dagger + v_i a_i)$. -/
def interactionLin {M : ℕ} (E1 : ℝ) (u v : Fin M → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] bathLinear u v
/-- Definitional equality for `interactionLin`. -/
theorem interactionLin_def {M : ℕ} (E1 : ℝ) (u v : Fin M → ℂ) :
    interactionLin E1 u v = ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] bathLinear u v := by rfl

/-- Additivity of `interactionLin`. -/
theorem interactionLin_add {M : ℕ} (E1 : ℝ) (u₁ v₁ u₂ v₂ : Fin M → ℂ) :
    interactionLin E1 (u₁ + u₂) (v₁ + v₂) =
      interactionLin E1 u₁ v₁ + interactionLin E1 u₂ v₂ := by
  simp only [interactionLin_def, bathLinear_add, TensorProduct.tmul_add]

/-- Scalar homogeneity of `interactionLin`. -/
theorem interactionLin_smul {M : ℕ} (E1 : ℝ) (z : ℂ) (u v : Fin M → ℂ) :
    interactionLin E1 (z • u) (z • v) = z • interactionLin E1 u v := by
  rw [interactionLin_def, bathLinear_smul, TensorProduct.tmul_smul]; rfl

/-- Coefficient uniqueness for `interactionLin E1` when `E1 ≠ 0`. -/
theorem interactionLin_eq_iff {M : ℕ} {E1 : ℝ} (hE1 : E1 ≠ 0) (u₁ v₁ u₂ v₂ : Fin M → ℂ) :
    interactionLin E1 u₁ v₁ = interactionLin E1 u₂ v₂ ↔
      ∀ i : Fin M, u₁ i = u₂ i ∧ v₁ i = v₂ i := by
  have hE : (E1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE1
  simp only [interactionLin_def, TensorProduct.smul_tmul]
  rw [← bathLinear_smul, ← bathLinear_smul, bathLinear_def, bathLinear_def,
    sigmaX_tmul_ladder_eq_iff]
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_mul_left_iff, hE, or_false]

/-- Bath oscillation frequency $\Gamma_i = \sqrt{\zeta \delta} \omega_i$ (`NH_open.tex:165`). -/
def modeFreq (ζ δ ωi : ℝ) : ℝ := Real.sqrt (ζ * δ) * ωi
/-- Unapplied definitional equality for `modeFreq`. -/
theorem modeFreq_def : modeFreq = fun ζ δ ωi : ℝ ↦ Real.sqrt (ζ * δ) * ωi := by rfl
/-- Pointwise evaluation of `modeFreq`. -/
@[simp] theorem modeFreq_apply (ζ δ ωi : ℝ) : modeFreq ζ δ ωi = Real.sqrt (ζ * δ) * ωi := by rfl

private theorem modeFreq_pos {ζ δ ωi : ℝ} (hω : 0 < ωi) (hζ : 0 < ζ) (hδ : 0 < δ) :
    0 < modeFreq ζ δ ωi := by rw [modeFreq_apply]; positivity

private theorem modeFreq_sq {ζ δ ωi : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) :
    modeFreq ζ δ ωi ^ 2 = ζ * δ * ωi ^ 2 := by
  rw [modeFreq_apply, mul_pow, Real.sq_sqrt (by positivity)]

/-! ### 2. Heisenberg-Picture Interaction Hamiltonian (Eqs. (11)–(12)) -/

/-- Heisenberg-picture bosonic creation coefficient $u_i(t)$ (`NH_open.tex:157`). -/
def heisenbergModeCoeff (ζ δ ωi : ℝ) (ci : ℂ) (t : ℝ) : ℂ :=
  ci * (Real.cos (modeFreq ζ δ ωi * t) : ℂ) -
    Complex.I * ((ωi / (2 * modeFreq ζ δ ωi) * Real.sin (modeFreq ζ δ ωi * t) : ℝ) : ℂ) *
      (((ζ + δ : ℝ) : ℂ) * ci + ((ζ - δ : ℝ) : ℂ) * star ci)
/-- Unapplied definitional equality for `heisenbergModeCoeff`. -/
theorem heisenbergModeCoeff_def : heisenbergModeCoeff = fun ζ δ ωi ci t ↦
    ci * (Real.cos (modeFreq ζ δ ωi * t) : ℂ) -
      Complex.I * ((ωi / (2 * modeFreq ζ δ ωi) * Real.sin (modeFreq ζ δ ωi * t) : ℝ) : ℂ) *
        (((ζ + δ : ℝ) : ℂ) * ci + ((ζ - δ : ℝ) : ℂ) * star ci) := by rfl
/-- Pointwise evaluation of `heisenbergModeCoeff`. -/
@[simp] theorem heisenbergModeCoeff_apply (ζ δ ωi : ℝ) (ci : ℂ) (t : ℝ) :
    heisenbergModeCoeff ζ δ ωi ci t = ci * (Real.cos (modeFreq ζ δ ωi * t) : ℂ) -
      Complex.I * ((ωi / (2 * modeFreq ζ δ ωi) * Real.sin (modeFreq ζ δ ωi * t) : ℝ) : ℂ) *
        (((ζ + δ : ℝ) : ℂ) * ci + ((ζ - δ : ℝ) : ℂ) * star ci) := by rfl

/-- At $t = 0$, `heisenbergModeCoeff` equals `ci`. -/
theorem heisenbergModeCoeff_zero (ζ δ ωi : ℝ) (ci : ℂ) :
    heisenbergModeCoeff ζ δ ωi ci 0 = ci := by simp

private theorem star_heisenbergModeCoeff (ζ δ ωi : ℝ) (ci : ℂ) (t : ℝ) :
    star (heisenbergModeCoeff ζ δ ωi ci t) = star ci * (Real.cos (modeFreq ζ δ ωi * t) : ℂ) +
      Complex.I * ((ωi / (2 * modeFreq ζ δ ωi) * Real.sin (modeFreq ζ δ ωi * t) : ℝ) : ℂ) *
        (((ζ + δ : ℝ) : ℂ) * star ci + ((ζ - δ : ℝ) : ℂ) * ci) := by
  simp only [heisenbergModeCoeff_apply, star_sub, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, star_add, starRingEnd_self_apply]; ring

/-- Heisenberg-picture interaction Hamiltonian $\mathcal{H}_{\mathrm{int}}(t) =
e^{-i \mathcal{H}_0 t} \mathcal{H}_{\mathrm{int}} e^{i \mathcal{H}_0 t}$ (`NH_open.tex:157`). -/
def interactionHamHeisenberg {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  interactionLin E1 (fun i ↦ heisenbergModeCoeff ζ δ (ω i) (c i) t)
    (fun i ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) t))
/-- Definitional equality for `interactionHamHeisenberg`. -/
theorem interactionHamHeisenberg_def {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) : interactionHamHeisenberg E1 ζ δ ω c t =
      interactionLin E1 (fun i ↦ heisenbergModeCoeff ζ δ (ω i) (c i) t)
        (fun i ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) t)) := by rfl

/-- At $t = 0$, `interactionHamHeisenberg` reduces to `interactionHam`. -/
theorem interactionHamHeisenberg_zero {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) :
    interactionHamHeisenberg E1 ζ δ ω c 0 = interactionHam E1 c := by
  simp [interactionHamHeisenberg_def, interactionHam_def, interactionLin_def, bathLinear_def]

/-- Alternative $+i[\mathcal{H}_0, \cdot]$ Heisenberg-picture Hamiltonian ($t \mapsto -t$). -/
def interactionHamHeisenbergPlus {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  interactionHamHeisenberg E1 ζ δ ω c (-t)
/-- Definitional equality for `interactionHamHeisenbergPlus`. -/
theorem interactionHamHeisenbergPlus_def {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) : interactionHamHeisenbergPlus E1 ζ δ ω c t =
      interactionHamHeisenberg E1 ζ δ ω c (-t) := by rfl

/-- Literal Eq. (12) expression of `NH_open.tex:161–163`. -/
def interactionHamLiteralEq12 {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] ∑ i : Fin M,
    ((Real.cos (modeFreq ζ δ (ω i) * t) : ℂ) • (c i • aDagOp i + star (c i) • aOp i) +
      (Complex.I * ((ω i / (2 * modeFreq ζ δ (ω i)) *
        Real.sin (modeFreq ζ δ (ω i) * t) : ℝ) : ℂ)) •
        (((ζ + δ : ℝ) : ℂ) • (c i • aDagOp i - star (c i) • aOp i) +
          ((ζ - δ : ℝ) : ℂ) • (c i • aOp i - star (c i) • aDagOp i)))
/-- Definitional equality for `interactionHamLiteralEq12`. -/
theorem interactionHamLiteralEq12_def {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) : interactionHamLiteralEq12 E1 ζ δ ω c t = ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] ∑ i : Fin M,
      ((Real.cos (modeFreq ζ δ (ω i) * t) : ℂ) • (c i • aDagOp i + star (c i) • aOp i) +
        (Complex.I * ((ω i / (2 * modeFreq ζ δ (ω i)) *
          Real.sin (modeFreq ζ δ (ω i) * t) : ℝ) : ℂ)) •
          (((ζ + δ : ℝ) : ℂ) • (c i • aDagOp i - star (c i) • aOp i) +
            ((ζ - δ : ℝ) : ℂ) • (c i • aOp i - star (c i) • aDagOp i))) := by rfl

private theorem interactionHamLiteralEq12_eq_interactionLin {M : ℕ} (E1 ζ δ : ℝ)
    (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) :
    interactionHamLiteralEq12 E1 ζ δ ω c t = interactionLin E1
      (fun i ↦ c i * (Real.cos (modeFreq ζ δ (ω i) * t) : ℂ) + Complex.I *
        ((ω i / (2 * modeFreq ζ δ (ω i)) * Real.sin (modeFreq ζ δ (ω i) * t) : ℝ) : ℂ) *
          (((ζ + δ : ℝ) : ℂ) * c i - ((ζ - δ : ℝ) : ℂ) * star (c i)))
      (fun i ↦ star (c i) * (Real.cos (modeFreq ζ δ (ω i) * t) : ℂ) + Complex.I *
        ((ω i / (2 * modeFreq ζ δ (ω i)) * Real.sin (modeFreq ζ δ (ω i) * t) : ℝ) : ℂ) *
          (((ζ - δ : ℝ) : ℂ) * c i - ((ζ + δ : ℝ) : ℂ) * star (c i))) := by
  rw [interactionHamLiteralEq12_def, interactionLin_def, bathLinear_def]
  refine congrArg (((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [smul_add, smul_sub, smul_smul]; module

private theorem lieAd_bathMode_ladder {M : ℕ} (ωi ζ δ : ℝ) (i j : Fin M) (uj vj : ℂ) :
    lieAd ((ωi : ℂ) • ((((ζ + δ) / 2 : ℝ) : ℂ) •
        (aDagOp i * aOp i + (1 / 2 : ℂ) • (1 : WeylAlgebra ℂ (Fin M))) +
        (((δ - ζ) / 4 : ℝ) : ℂ) • (aOp i ^ 2 + aDagOp i ^ 2)))
      (uj • aDagOp j + vj • aOp j) =
      if i = j then
        ((ωi : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * uj + (((ζ - δ) / 2 : ℝ) : ℂ) * vj)) •
            aDagOp j +
          (-((ωi : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * vj + (((ζ - δ) / 2 : ℝ) : ℂ) * uj))) •
            aOp j
      else 0 := by
  have h1 : ∀ (a b c : ℂ) (x y : WeylAlgebra ℂ (Fin M)),
      lieAd (a • (b • (aDagOp i * aOp i + (1 / 2 : ℂ) • 1) + c • (aOp i ^ 2 + aDagOp i ^ 2)))
        (uj • x + vj • y) =
      (a * b) • (uj • lieAd (aDagOp i * aOp i) x + vj • lieAd (aDagOp i * aOp i) y) +
      (a * c) • (uj • lieAd (aOp i ^ 2) x + vj • lieAd (aOp i ^ 2) y +
        uj • lieAd (aDagOp i ^ 2) x + vj • lieAd (aDagOp i ^ 2) y) := by
    intro a b c x y; simp only [lieAd_apply, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      one_mul, mul_one, add_mul, mul_add]; module
  rw [h1]; simp only [lieAd_apply]
  rw [numOp_mul_aDagOp_sub, numOp_mul_aOp_sub, aOp_sq_mul_aDagOp_sub, aDagOp_sq_mul_aOp_sub,
    sub_eq_zero.mpr ((commute_aOp i j).pow_left 2).eq,
    sub_eq_zero.mpr ((commute_aDagOp i j).pow_left 2).eq]
  by_cases hij : i = j
  · subst hij
    have hc1 : (ωi : ℂ) * (((ζ + δ) / 2 : ℝ) : ℂ) * uj -
        (ωi : ℂ) * (((δ - ζ) / 4 : ℝ) : ℂ) * 2 * vj =
        (ωi : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * uj + (((ζ - δ) / 2 : ℝ) : ℂ) * vj) := by
      push_cast; ring
    have hc2 : -((ωi : ℂ) * (((ζ + δ) / 2 : ℝ) : ℂ) * vj) +
        (ωi : ℂ) * (((δ - ζ) / 4 : ℝ) : ℂ) * 2 * uj =
        -((ωi : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * vj + (((ζ - δ) / 2 : ℝ) : ℂ) * uj)) := by
      push_cast; ring
    simp only [↓reduceIte, smul_zero, add_zero]
    rw [← hc1, ← hc2]; simp only [smul_add, smul_smul, smul_neg]; module
  · simp [hij]

/-- Commutator `[bathHermitianHam, bathLinear u v]` for `0 < m` and `k i = m * ω i ^ 2`. -/
theorem lieAd_bathHermitianHam_bathLinear {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ} (ζ δ : ℝ)
    (u v : Fin M → ℂ) (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) :
    lieAd (bathHermitianHam m k ω ζ δ) (bathLinear u v) = bathLinear
      (fun i ↦ (ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * u i + (((ζ - δ) / 2 : ℝ) : ℂ) * v i))
      (fun i ↦ -((ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * v i +
        (((ζ - δ) / 2 : ℝ) : ℂ) * u i))) := by
  rw [bathHermitianHam_eq_ladder ζ δ hm hk, bathLinear_def, lieAd_apply, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum := congrArg (Finset.univ.sum ·)
    (funext fun i : Fin M ↦ lieAd_bathMode_ladder (ω i) ζ δ i j (u j) (v j))
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  simpa only [lieAd_apply] using hsum

/-- Commutator `[totalHamFree, interactionLin E1 u v]` for `0 < m`, `k i = m * ω i ^ 2`. -/
theorem lieAd_totalHamFree_interactionLin {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ} (E1 ζ δ : ℝ)
    (u v : Fin M → ℂ) (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) :
    lieAd (totalHamFree E1 m k ω ζ δ) (interactionLin E1 u v) = interactionLin E1
      (fun i ↦ (ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * u i + (((ζ - δ) / 2 : ℝ) : ℂ) * v i))
      (fun i ↦ -((ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * v i +
        (((ζ - δ) / 2 : ℝ) : ℂ) * u i))) := by
  rw [lieAd_apply, totalHamFree_def, interactionLin_def, add_mul, mul_add]
  have h1 : (((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] (1 : WeylAlgebra ℂ (Fin M))) *
      (((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] bathLinear u v) =
      (((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] bathLinear u v) *
        (((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] (1 : WeylAlgebra ℂ (Fin M))) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h1, add_sub_add_left_eq_sub]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← TensorProduct.tmul_sub]
  exact congrArg _
    (by simpa only [lieAd_apply] using lieAd_bathHermitianHam_bathLinear ζ δ u v hm hk)

/-- Derivative of `heisenbergModeCoeff ζ δ ωi ci` for `0 < ωi`, `0 < ζ`, `0 < δ`. -/
theorem hasDerivAt_heisenbergModeCoeff {ζ δ ωi : ℝ} {ci : ℂ} (t : ℝ) (hω : 0 < ωi)
    (hζ : 0 < ζ) (hδ : 0 < δ) :
    HasDerivAt (heisenbergModeCoeff ζ δ ωi ci)
      (-Complex.I * ((ωi : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ ωi ci t +
        (((ζ - δ) / 2 : ℝ) : ℂ) * star (heisenbergModeCoeff ζ δ ωi ci t)))) t := by
  have hlin := ((hasDerivAt_id' t).const_mul (modeFreq ζ δ ωi)).congr_deriv (mul_one _)
  have hcos := ((Real.hasDerivAt_cos (modeFreq ζ δ ωi * t)).comp t hlin).ofReal_comp
  have hsin := (((Real.hasDerivAt_sin (modeFreq ζ δ ωi * t)).comp t hlin).const_mul
    (ωi / (2 * modeFreq ζ δ ωi))).ofReal_comp
  refine ((hcos.const_mul ci).sub ((hsin.const_mul Complex.I).mul_const _)).congr_deriv ?_
  rw [star_heisenbergModeCoeff, heisenbergModeCoeff_apply]
  have hΓne : (modeFreq ζ δ ωi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (modeFreq_pos hω hζ hδ).ne'
  have hΓ2 : (modeFreq ζ δ ωi : ℂ) ^ 2 = (ζ : ℂ) * (δ : ℂ) * (ωi : ℂ) ^ 2 := by
    exact_mod_cast modeFreq_sq hζ hδ
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  field_simp [hΓne]; rw [← sub_eq_zero]; ring_nf; rw [Complex.I_sq, hΓ2]; ring

/-- Derivative of `star ∘ heisenbergModeCoeff` for `0 < ωi`, `0 < ζ`, `0 < δ`. -/
theorem hasDerivAt_star_heisenbergModeCoeff {ζ δ ωi : ℝ} {ci : ℂ} (t : ℝ) (hω : 0 < ωi)
    (hζ : 0 < ζ) (hδ : 0 < δ) :
    HasDerivAt (fun s ↦ star (heisenbergModeCoeff ζ δ ωi ci s))
      (-Complex.I * -((ωi : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) *
        star (heisenbergModeCoeff ζ δ ωi ci t) +
        (((ζ - δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ ωi ci t))) t := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_heisenbergModeCoeff (ci := ci) t hω hζ hδ)
  change HasDerivAt (fun s ↦ star (heisenbergModeCoeff ζ δ ωi ci s))
    (star (-Complex.I * ((ωi : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ ωi ci t +
      (((ζ - δ) / 2 : ℝ) : ℂ) * star (heisenbergModeCoeff ζ δ ωi ci t))))) t at h
  refine h.congr_deriv ?_
  simp only [star_mul, star_neg, star_add, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, starRingEnd_self_apply]; ring

/-- Exact Heisenberg-equation match: time derivatives of `heisenbergModeCoeff` and its conjugate
equal `(-i) • lieAd totalHamFree (interactionHamHeisenberg ...)`. -/
theorem heisenbergModeCoeff_deriv_eq_neg_I_ad {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ} (E1 ζ δ : ℝ)
    (c : Fin M → ℂ) (t : ℝ) (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2)
    (hζ : 0 < ζ) (hδ : 0 < δ) :
    (∀ i, deriv (heisenbergModeCoeff ζ δ (ω i) (c i)) t = -Complex.I * ((ω i : ℂ) *
      ((((ζ + δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t +
        (((ζ - δ) / 2 : ℝ) : ℂ) * star (heisenbergModeCoeff ζ δ (ω i) (c i) t)))) ∧
    interactionLin E1
      (fun i ↦ deriv (heisenbergModeCoeff ζ δ (ω i) (c i)) t)
      (fun i ↦ deriv (fun s ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) s)) t) =
      (-Complex.I) • lieAd (totalHamFree E1 m k ω ζ δ)
        (interactionHamHeisenberg E1 ζ δ ω c t) := by
  have hdu : ∀ i, deriv (heisenbergModeCoeff ζ δ (ω i) (c i)) t = -Complex.I * ((ω i : ℂ) *
      ((((ζ + δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t +
        (((ζ - δ) / 2 : ℝ) : ℂ) * star (heisenbergModeCoeff ζ δ (ω i) (c i) t))) :=
    fun i ↦ (hasDerivAt_heisenbergModeCoeff t (hk i).1 hζ hδ).deriv
  have hdv : ∀ i, deriv (fun s ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) s)) t =
      -Complex.I * -((ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) *
        star (heisenbergModeCoeff ζ δ (ω i) (c i) t) +
        (((ζ - δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t)) :=
    fun i ↦ (hasDerivAt_star_heisenbergModeCoeff t (hk i).1 hζ hδ).deriv
  refine ⟨hdu, ?_⟩
  rw [interactionHamHeisenberg_def, lieAd_totalHamFree_interactionLin E1 ζ δ _ _ hm hk,
    ← interactionLin_smul]
  have hu : (fun i ↦ deriv (heisenbergModeCoeff ζ δ (ω i) (c i)) t) = (-Complex.I) • fun i ↦
      (ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t +
        (((ζ - δ) / 2 : ℝ) : ℂ) * star (heisenbergModeCoeff ζ δ (ω i) (c i) t)) := funext hdu
  have hv : (fun i ↦ deriv (fun s ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) s)) t) =
      (-Complex.I) • fun i ↦ -((ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) *
        star (heisenbergModeCoeff ζ δ (ω i) (c i) t) +
        (((ζ - δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t)) := funext hdv
  rw [hu, hv]

/-- Alternative `+i` Heisenberg-equation match for `interactionHamHeisenbergPlus`. -/
theorem heisenbergModeCoeff_plus_deriv_eq_pos_I_ad {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ}
    (E1 ζ δ : ℝ) (c : Fin M → ℂ) (t : ℝ) (hm : 0 < m)
    (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) (hζ : 0 < ζ) (hδ : 0 < δ) :
    interactionLin E1
      (fun i ↦ deriv (fun s ↦ heisenbergModeCoeff ζ δ (ω i) (c i) (-s)) t)
      (fun i ↦ deriv (fun s ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) (-s))) t) =
      Complex.I • lieAd (totalHamFree E1 m k ω ζ δ)
        (interactionHamHeisenbergPlus E1 ζ δ ω c t) := by
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
  have hdu : ∀ i, deriv (fun s ↦ heisenbergModeCoeff ζ δ (ω i) (c i) (-s)) t =
      Complex.I * ((ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) *
        heisenbergModeCoeff ζ δ (ω i) (c i) (-t) +
        (((ζ - δ) / 2 : ℝ) : ℂ) * star (heisenbergModeCoeff ζ δ (ω i) (c i) (-t)))) := fun i ↦ by
    have h := (hasDerivAt_heisenbergModeCoeff (ζ := ζ) (δ := δ) (ωi := ω i) (ci := c i) (-t)
      (hk i).1 hζ hδ).scomp t hneg
    change HasDerivAt (fun s ↦ heisenbergModeCoeff ζ δ (ω i) (c i) (-s)) _ t at h
    rw [h.deriv]; simp only [neg_smul, one_smul]; ring
  have hdv : ∀ i, deriv (fun s ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) (-s))) t =
      Complex.I * -((ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) *
        star (heisenbergModeCoeff ζ δ (ω i) (c i) (-t)) +
        (((ζ - δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) (-t))) := fun i ↦ by
    have h := (hasDerivAt_star_heisenbergModeCoeff (ζ := ζ) (δ := δ) (ωi := ω i) (ci := c i) (-t)
      (hk i).1 hζ hδ).scomp t hneg
    change HasDerivAt (fun s ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) (-s))) _ t at h
    rw [h.deriv]; simp only [neg_smul, one_smul]; ring
  rw [interactionHamHeisenbergPlus_def, interactionHamHeisenberg_def,
    lieAd_totalHamFree_interactionLin E1 ζ δ _ _ hm hk, ← interactionLin_smul]
  have hu : (fun i ↦ deriv (fun s ↦ heisenbergModeCoeff ζ δ (ω i) (c i) (-s)) t) =
      Complex.I • fun i ↦ (ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) *
        heisenbergModeCoeff ζ δ (ω i) (c i) (-t) +
        (((ζ - δ) / 2 : ℝ) : ℂ) * star (heisenbergModeCoeff ζ δ (ω i) (c i) (-t))) := funext hdu
  have hv : (fun i ↦ deriv (fun s ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) (-s))) t) =
      Complex.I • fun i ↦ -((ω i : ℂ) * ((((ζ + δ) / 2 : ℝ) : ℂ) *
        star (heisenbergModeCoeff ζ δ (ω i) (c i) (-t)) +
        (((ζ - δ) / 2 : ℝ) : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) (-t))) := funext hdv
  rw [hu, hv]

/-- **Source Note 3 (`NH_open.tex:161–163`)**: literal Eq. (12) disagrees with
`interactionHamHeisenberg` whenever `E1 ≠ 0`, `0 < ζ`, `0 < δ`, `0 < ω i`, `c i ≠ 0`, and
`sin (Γ_i t) ≠ 0`. -/
theorem interactionHamLiteralEq12_ne_interactionHamHeisenberg {M : ℕ} {E1 ζ δ : ℝ}
    {ω : Fin M → ℝ} {c : Fin M → ℂ} {t : ℝ} (i : Fin M) (hE1 : E1 ≠ 0) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hω : 0 < ω i) (hc : c i ≠ 0) (hsin : Real.sin (modeFreq ζ δ (ω i) * t) ≠ 0) :
    interactionHamLiteralEq12 E1 ζ δ ω c t ≠ interactionHamHeisenberg E1 ζ δ ω c t := by
  intro heq
  rw [interactionHamLiteralEq12_eq_interactionLin, interactionHamHeisenberg_def,
    interactionLin_eq_iff hE1] at heq
  have hu := (heq i).1; rw [heisenbergModeCoeff_apply] at hu
  have hdiff : Complex.I * ((ω i / (2 * modeFreq ζ δ (ω i)) *
      Real.sin (modeFreq ζ δ (ω i) * t) : ℝ) : ℂ) * (2 * (((ζ + δ : ℝ) : ℂ) * c i)) = 0 := by
    linear_combination hu
  have hΓ : modeFreq ζ δ (ω i) ≠ 0 := (modeFreq_pos hω hζ hδ).ne'
  simp only [mul_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, hΓ, hω.ne', hsin, show ζ + δ ≠ 0 by linarith, hc, or_self] at hdiff

/-- Concrete witness for literal Eq. (12) against the `-i` Heisenberg convention. -/
theorem exists_interactionHamLiteralEq12_ne :
    ∃ (M : ℕ) (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ),
      0 < M ∧ E1 ≠ 0 ∧ 0 < ζ ∧ 0 < δ ∧ (∀ i, 0 < ω i) ∧ (∀ i, c i ≠ 0) ∧
        interactionHamLiteralEq12 E1 ζ δ ω c t ≠ interactionHamHeisenberg E1 ζ δ ω c t := by
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, Real.pi / 2, one_pos, one_ne_zero, one_pos,
    one_pos, fun _ ↦ one_pos, fun _ ↦ one_ne_zero, ?_⟩
  exact interactionHamLiteralEq12_ne_interactionHamHeisenberg 0 one_ne_zero one_pos one_pos
    one_pos one_ne_zero (by simp [modeFreq_apply])

/-- **Source Note 3 (`+i` check)**: literal Eq. (12) also disagrees with the alternative `+i`
convention `interactionHamHeisenbergPlus` whenever `ζ ≠ δ`. -/
theorem interactionHamLiteralEq12_ne_interactionHamHeisenbergPlus {M : ℕ} {E1 ζ δ : ℝ}
    {ω : Fin M → ℝ} {c : Fin M → ℂ} {t : ℝ} (i : Fin M) (hE1 : E1 ≠ 0) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hzd : ζ ≠ δ) (hω : 0 < ω i) (hc : (c i).re ≠ 0 ∨ (c i).im ≠ 0)
    (hsin : Real.sin (modeFreq ζ δ (ω i) * t) ≠ 0) :
    interactionHamLiteralEq12 E1 ζ δ ω c t ≠ interactionHamHeisenbergPlus E1 ζ δ ω c t := by
  intro heq
  rw [interactionHamLiteralEq12_eq_interactionLin, interactionHamHeisenbergPlus_def,
    interactionHamHeisenberg_def, interactionLin_eq_iff hE1] at heq
  have hu := (heq i).1
  simp only [heisenbergModeCoeff_apply, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    neg_mul, sub_neg_eq_add] at hu
  have hdiff : Complex.I * ((ω i / (2 * modeFreq ζ δ (ω i)) *
      Real.sin (modeFreq ζ δ (ω i) * t) : ℝ) : ℂ) *
        (-2 * (((ζ - δ : ℝ) : ℂ) * star (c i))) = 0 := by linear_combination hu
  have hΓ : modeFreq ζ δ (ω i) ≠ 0 := (modeFreq_pos hω hζ hδ).ne'
  have hci : c i ≠ 0 := fun h ↦ by simp [h] at hc
  have hstar : star (c i) ≠ 0 := fun h ↦ hci (by simpa using congrArg star h)
  simp only [mul_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, neg_eq_zero, hΓ, hω.ne', hsin, sub_ne_zero.mpr hzd, hstar,
    or_self] at hdiff

/-- Concrete witness for literal Eq. (12) against the `+i` Heisenberg convention. -/
theorem exists_interactionHamLiteralEq12_ne_plus :
    ∃ (M : ℕ) (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ),
      0 < M ∧ E1 ≠ 0 ∧ 0 < ζ ∧ 0 < δ ∧ ζ ≠ δ ∧ (∀ i, 0 < ω i) ∧ (∀ i, c i ≠ 0) ∧
        interactionHamLiteralEq12 E1 ζ δ ω c t ≠ interactionHamHeisenbergPlus E1 ζ δ ω c t := by
  refine ⟨1, 1, 1, 4, fun _ ↦ 1, fun _ ↦ 1, Real.pi / 4, one_pos, one_ne_zero, one_pos,
    by norm_num, by norm_num, fun _ ↦ one_pos, fun _ ↦ one_ne_zero, ?_⟩
  refine interactionHamLiteralEq12_ne_interactionHamHeisenbergPlus 0 one_ne_zero one_pos
    (by norm_num) (by norm_num) one_pos (Or.inl one_ne_zero) ?_
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [modeFreq_apply, one_mul, mul_one, h4, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two]
  exact one_ne_zero

/-! ### 3. Magnus Commutator (Eq. (13)) -/

private theorem commutator_bathLinear {M : ℕ} (u₁ v₁ u₂ v₂ : Fin M → ℂ) :
    bathLinear u₁ v₁ * bathLinear u₂ v₂ - bathLinear u₂ v₂ * bathLinear u₁ v₁ =
      (∑ i : Fin M, (v₁ i * u₂ i - u₁ i * v₂ i)) • (1 : WeylAlgebra ℂ (Fin M)) := by
  rw [bathLinear_def, bathLinear_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · have hccr := aOp_mul_aDagOp_sub i
    have hlin : (u₁ i • aDagOp i + v₁ i • aOp i) * (u₂ i • aDagOp i + v₂ i • aOp i) -
        (u₂ i • aDagOp i + v₂ i • aOp i) * (u₁ i • aDagOp i + v₁ i • aOp i) =
        (v₁ i * u₂ i - u₁ i * v₂ i) • (aOp i * aDagOp i - aDagOp i * aOp i) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, sub_smul, smul_sub,
        smul_smul]
      rw [mul_comm (u₂ i) (u₁ i), mul_comm (v₂ i) (v₁ i), mul_comm (v₁ i) (u₂ i),
        mul_comm (u₁ i) (v₂ i)]
      module
    rw [hlin, hccr]
  · intro j _ hji
    have h1 : Commute (aDagOp i) (u₂ j • aDagOp j + v₂ j • aOp j) :=
      ((commute_aDagOp i j).smul_right _).add_right
        ((commute_aOp_aDagOp_of_ne hji).symm.smul_right _)
    have h2 : Commute (aOp i) (u₂ j • aDagOp j + v₂ j • aOp j) :=
      ((commute_aOp_aDagOp_of_ne hji.symm).smul_right _).add_right
        ((commute_aOp i j).smul_right _)
    exact sub_eq_zero.mpr (((h1.smul_left _).add_left (h2.smul_left _)).eq)
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Exact Magnus commutator $[\mathcal{H}_{\mathrm{int}}(t), \mathcal{H}_{\mathrm{int}}(t')]$
(`NH_open.tex:167–168`). -/
theorem commutator_interactionHamHeisenberg {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ)
    (c : Fin M → ℂ) (t t' : ℝ) :
    interactionHamHeisenberg E1 ζ δ ω c t * interactionHamHeisenberg E1 ζ δ ω c t' -
      interactionHamHeisenberg E1 ζ δ ω c t' * interactionHamHeisenberg E1 ζ δ ω c t =
        ((E1 ^ 2 : ℂ) • sigmaX ^ 2) ⊗ₜ[ℂ]
          ((-Complex.I * ∑ i : Fin M, ((ω i / (2 * modeFreq ζ δ (ω i)) *
            Real.sin (modeFreq ζ δ (ω i) * (t' - t)) : ℝ) : ℂ) *
              (2 * ((ζ + δ : ℝ) : ℂ) * (Complex.normSq (c i) : ℂ) -
                ((δ - ζ : ℝ) : ℂ) * (c i ^ 2 + star (c i) ^ 2))) •
            (1 : WeylAlgebra ℂ (Fin M))) := by
  rw [interactionHamHeisenberg_def, interactionHamHeisenberg_def, interactionLin_def,
    interactionLin_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    show ((E1 : ℂ) • sigmaX) * ((E1 : ℂ) • sigmaX) = (E1 ^ 2 : ℂ) • sigmaX ^ 2 by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← sq],
    ← TensorProduct.tmul_sub, commutator_bathLinear, Finset.mul_sum]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_heisenbergModeCoeff, star_heisenbergModeCoeff, heisenbergModeCoeff_apply,
    heisenbergModeCoeff_apply,
    show Real.sin (modeFreq ζ δ (ω i) * (t' - t)) =
      Real.sin (modeFreq ζ δ (ω i) * t') * Real.cos (modeFreq ζ δ (ω i) * t) -
        Real.cos (modeFreq ζ δ (ω i) * t') * Real.sin (modeFreq ζ δ (ω i) * t) by
      rw [mul_sub, Real.sin_sub],
    show (Complex.normSq (c i) : ℂ) = c i * star (c i) by rw [← Complex.mul_conj, Complex.star_def]]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  ring

/-- Simplified Magnus commutator using $\sigma_x^2 = 1$. -/
theorem commutator_interactionHamHeisenberg_eq {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ)
    (c : Fin M → ℂ) (t t' : ℝ) :
    interactionHamHeisenberg E1 ζ δ ω c t * interactionHamHeisenberg E1 ζ δ ω c t' -
      interactionHamHeisenberg E1 ζ δ ω c t' * interactionHamHeisenberg E1 ζ δ ω c t =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ]
          ((-(Complex.I * (E1 ^ 2 : ℂ)) * ∑ i : Fin M, ((ω i / (2 * modeFreq ζ δ (ω i)) *
            Real.sin (modeFreq ζ δ (ω i) * (t' - t)) : ℝ) : ℂ) *
              (2 * ((ζ + δ : ℝ) : ℂ) * (Complex.normSq (c i) : ℂ) -
                ((δ - ζ : ℝ) : ℂ) * (c i ^ 2 + star (c i) ^ 2))) •
            (1 : WeylAlgebra ℂ (Fin M))) := by
  rw [commutator_interactionHamHeisenberg, sigmaX_sq, TensorProduct.smul_tmul, smul_smul]
  congr 2; ring

/-- Magnus commutator for the alternative `+i` convention `interactionHamHeisenbergPlus`. -/
theorem commutator_interactionHamHeisenbergPlus {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ)
    (c : Fin M → ℂ) (t t' : ℝ) :
    interactionHamHeisenbergPlus E1 ζ δ ω c t * interactionHamHeisenbergPlus E1 ζ δ ω c t' -
      interactionHamHeisenbergPlus E1 ζ δ ω c t' * interactionHamHeisenbergPlus E1 ζ δ ω c t =
        ((E1 ^ 2 : ℂ) • sigmaX ^ 2) ⊗ₜ[ℂ]
          ((Complex.I * ∑ i : Fin M, ((ω i / (2 * modeFreq ζ δ (ω i)) *
            Real.sin (modeFreq ζ δ (ω i) * (t' - t)) : ℝ) : ℂ) *
              (2 * ((ζ + δ : ℝ) : ℂ) * (Complex.normSq (c i) : ℂ) -
                ((δ - ζ : ℝ) : ℂ) * (c i ^ 2 + star (c i) ^ 2))) •
            (1 : WeylAlgebra ℂ (Fin M))) := by
  rw [interactionHamHeisenbergPlus_def, interactionHamHeisenbergPlus_def,
    commutator_interactionHamHeisenberg]
  congr 2; simp only [show ∀ x : ℝ, x * (-t' - -t) = -(x * (t' - t)) by intro; ring, Real.sin_neg,
    mul_neg, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]

/-- Literal Eq. (13) commutator expression of `NH_open.tex:167–168`. -/
def commutatorLiteralEq13 {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t t' : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  ((E1 ^ 2 : ℂ) • sigmaX ^ 2) ⊗ₜ[ℂ]
    ((∑ i : Fin M, ((ω i / (2 * modeFreq ζ δ (ω i)) *
      Real.sin (modeFreq ζ δ (ω i) * (t' - t)) : ℝ) : ℂ) *
        (((ζ + δ : ℝ) : ℂ) * (Complex.normSq (c i) : ℂ) -
          ((δ - ζ : ℝ) : ℂ) * (c i ^ 2 + star (c i) ^ 2))) •
      (1 : WeylAlgebra ℂ (Fin M)))
/-- Definitional equality for `commutatorLiteralEq13`. -/
theorem commutatorLiteralEq13_def {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t t' : ℝ) : commutatorLiteralEq13 E1 ζ δ ω c t t' = ((E1 ^ 2 : ℂ) • sigmaX ^ 2) ⊗ₜ[ℂ]
      ((∑ i : Fin M, ((ω i / (2 * modeFreq ζ δ (ω i)) *
        Real.sin (modeFreq ζ δ (ω i) * (t' - t)) : ℝ) : ℂ) *
          (((ζ + δ : ℝ) : ℂ) * (Complex.normSq (c i) : ℂ) -
            ((δ - ζ : ℝ) : ℂ) * (c i ^ 2 + star (c i) ^ 2))) •
        (1 : WeylAlgebra ℂ (Fin M))) := by rfl

private theorem real_quad_identity (ζ δ : ℝ) (z : ℂ) :
    2 * ((ζ + δ : ℝ) : ℂ) * (Complex.normSq z : ℂ) -
      ((δ - ζ : ℝ) : ℂ) * (z ^ 2 + star z ^ 2) =
      ((4 * (ζ * z.re ^ 2 + δ * z.im ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    · simp only [Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring

private theorem commutatorLiteralEq13_scalar_im (E1 ζ δ : ℝ) {M : ℕ} (ω : Fin M → ℝ)
    (c : Fin M → ℂ) (t t' : ℝ) :
    ((E1 ^ 2 : ℂ) * ∑ i : Fin M, ((ω i / (2 * modeFreq ζ δ (ω i)) *
      Real.sin (modeFreq ζ δ (ω i) * (t' - t)) : ℝ) : ℂ) *
        (((ζ + δ : ℝ) : ℂ) * (Complex.normSq (c i) : ℂ) -
          ((δ - ζ : ℝ) : ℂ) * (c i ^ 2 + star (c i) ^ 2))).im = 0 := by
  have hreal : ∀ z : ℂ, (((ζ + δ : ℝ) : ℂ) * (Complex.normSq z : ℂ) -
      ((δ - ζ : ℝ) : ℂ) * (z ^ 2 + star z ^ 2)).im = 0 := fun z ↦ by
    simp only [Complex.normSq_apply, sq, Complex.sub_im, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [show (E1 ^ 2 : ℂ) = ((E1 ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hreal, mul_zero])

private theorem im_mul_I_eq_zero {a b : ℝ} (h : (0 : ℝ) = ((a : ℂ) * (Complex.I * (b : ℂ))).im) :
    a * b = 0 := by simpa using h.symm

private theorem im_mul_neg_I_eq_zero {a b : ℝ}
    (h : (0 : ℝ) = ((a : ℂ) * (-Complex.I * (b : ℂ))).im) : a * b = 0 := by simpa using h.symm

/-- **Source Note 4 (`NH_open.tex:167–168`)**: literal Eq. (13) disagrees with both the `-i` and
`+i` Heisenberg commutators whenever `E1 ≠ 0` and the weighted sum is nonzero. -/
theorem commutatorLiteralEq13_ne_actual {M : ℕ} {E1 ζ δ : ℝ} {ω : Fin M → ℝ} {c : Fin M → ℂ}
    {t t' : ℝ} (hE1 : E1 ≠ 0) (hsum : (∑ i : Fin M, (ω i / (2 * modeFreq ζ δ (ω i)) *
      Real.sin (modeFreq ζ δ (ω i) * (t' - t))) * (ζ * (c i).re ^ 2 + δ * (c i).im ^ 2)) ≠ 0) :
    commutatorLiteralEq13 E1 ζ δ ω c t t' ≠
        (interactionHamHeisenberg E1 ζ δ ω c t * interactionHamHeisenberg E1 ζ δ ω c t' -
          interactionHamHeisenberg E1 ζ δ ω c t' * interactionHamHeisenberg E1 ζ δ ω c t) ∧
      commutatorLiteralEq13 E1 ζ δ ω c t t' ≠
        (interactionHamHeisenbergPlus E1 ζ δ ω c t * interactionHamHeisenbergPlus E1 ζ δ ω c t' -
          interactionHamHeisenbergPlus E1 ζ δ ω c t' *
            interactionHamHeisenbergPlus E1 ζ δ ω c t) := by
  have hS : (∑ i : Fin M, ((ω i / (2 * modeFreq ζ δ (ω i)) *
      Real.sin (modeFreq ζ δ (ω i) * (t' - t)) : ℝ) : ℂ) *
      (2 * ((ζ + δ : ℝ) : ℂ) * (Complex.normSq (c i) : ℂ) -
        ((δ - ζ : ℝ) : ℂ) * (c i ^ 2 + star (c i) ^ 2))) =
      ((4 * ∑ i : Fin M, (ω i / (2 * modeFreq ζ δ (ω i)) *
        Real.sin (modeFreq ζ δ (ω i) * (t' - t))) * (ζ * (c i).re ^ 2 + δ * (c i).im ^ 2) : ℝ) :
        ℂ) := by
    simp_rw [real_quad_identity, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Finset.mul_sum]
    push_cast; simp only [mul_assoc, mul_left_comm]
  set S := ∑ i : Fin M, (ω i / (2 * modeFreq ζ δ (ω i)) *
    Real.sin (modeFreq ζ δ (ω i) * (t' - t))) * (ζ * (c i).re ^ 2 + δ * (c i).im ^ 2)
  have hne : E1 ^ 2 * (4 * S) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hE1) (mul_ne_zero (by norm_num) hsum)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [commutatorLiteralEq13_def, commutator_interactionHamHeisenberg] at h
    simp only [TensorProduct.smul_tmul, smul_smul, smul_sigmaX_sq_tmul_one_eq_iff] at h
    have him := congrArg Complex.im h
    rw [commutatorLiteralEq13_scalar_im, hS, ← Complex.ofReal_pow] at him
    exact hne (im_mul_neg_I_eq_zero him)
  · rw [commutatorLiteralEq13_def, commutator_interactionHamHeisenbergPlus] at h
    simp only [TensorProduct.smul_tmul, smul_smul, smul_sigmaX_sq_tmul_one_eq_iff] at h
    have him := congrArg Complex.im h
    rw [commutatorLiteralEq13_scalar_im, hS, ← Complex.ofReal_pow] at him
    exact hne (im_mul_I_eq_zero him)

/-- Concrete witness for literal Eq. (13) against both Heisenberg conventions. -/
theorem exists_commutatorLiteralEq13_ne :
    ∃ (M : ℕ) (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t t' : ℝ),
      0 < M ∧ E1 ≠ 0 ∧ 0 < ζ ∧ 0 < δ ∧ (∀ i, 0 < ω i) ∧ (∀ i, c i ≠ 0) ∧
      commutatorLiteralEq13 E1 ζ δ ω c t t' ≠
        (interactionHamHeisenberg E1 ζ δ ω c t * interactionHamHeisenberg E1 ζ δ ω c t' -
          interactionHamHeisenberg E1 ζ δ ω c t' * interactionHamHeisenberg E1 ζ δ ω c t) ∧
      commutatorLiteralEq13 E1 ζ δ ω c t t' ≠
        (interactionHamHeisenbergPlus E1 ζ δ ω c t * interactionHamHeisenbergPlus E1 ζ δ ω c t' -
          interactionHamHeisenbergPlus E1 ζ δ ω c t' *
            interactionHamHeisenbergPlus E1 ζ δ ω c t) := by
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, 0, Real.pi / 2, one_pos, one_ne_zero, one_pos,
    one_pos, fun _ ↦ one_pos, fun _ ↦ one_ne_zero,
    commutatorLiteralEq13_ne_actual one_ne_zero (by simp [modeFreq_apply])⟩

/-! ### 4. Magnus Displacement Coefficient $\mu_i(t)$ and $|\mu_i(t)|^2$ (Eqs. (14)–(15)) -/

/-- Magnus displacement coefficient $\mu_i(t)$ of Eq. (15) (`NH_open.tex:176–177`). -/
def displacementCoeff (E1 ζ δ ωi : ℝ) (ci : ℂ) (t : ℝ) : ℂ :=
  ((E1 * ωi / modeFreq ζ δ ωi ^ 2 * Real.sin (modeFreq ζ δ ωi * t / 2) ^ 2 : ℝ) : ℂ) *
      (((δ - ζ : ℝ) : ℂ) * star ci - ((ζ + δ : ℝ) : ℂ) * ci) -
    (Complex.I * (E1 * Real.sin (modeFreq ζ δ ωi * t) / modeFreq ζ δ ωi : ℝ) : ℂ) * ci
/-- Unapplied definitional equality for `displacementCoeff`. -/
theorem displacementCoeff_def : displacementCoeff = fun E1 ζ δ ωi ci t ↦
    ((E1 * ωi / modeFreq ζ δ ωi ^ 2 * Real.sin (modeFreq ζ δ ωi * t / 2) ^ 2 : ℝ) : ℂ) *
        (((δ - ζ : ℝ) : ℂ) * star ci - ((ζ + δ : ℝ) : ℂ) * ci) -
      (Complex.I * (E1 * Real.sin (modeFreq ζ δ ωi * t) / modeFreq ζ δ ωi : ℝ) : ℂ) * ci :=
  by rfl
/-- Pointwise evaluation of `displacementCoeff`. -/
@[simp] theorem displacementCoeff_apply (E1 ζ δ ωi : ℝ) (ci : ℂ) (t : ℝ) :
    displacementCoeff E1 ζ δ ωi ci t =
      ((E1 * ωi / modeFreq ζ δ ωi ^ 2 * Real.sin (modeFreq ζ δ ωi * t / 2) ^ 2 : ℝ) : ℂ) *
          (((δ - ζ : ℝ) : ℂ) * star ci - ((ζ + δ : ℝ) : ℂ) * ci) -
        (Complex.I * (E1 * Real.sin (modeFreq ζ δ ωi * t) / modeFreq ζ δ ωi : ℝ) : ℂ) * ci :=
  by rfl

/-- At $t = 0$, `displacementCoeff` vanishes. -/
theorem displacementCoeff_zero (E1 ζ δ ωi : ℝ) (ci : ℂ) :
    displacementCoeff E1 ζ δ ωi ci 0 = 0 := by simp

/-- Derivative of `displacementCoeff` matches `-i E_1 heisenbergModeCoeff`. -/
theorem hasDerivAt_displacementCoeff {E1 ζ δ ωi : ℝ} {ci : ℂ} (t : ℝ) (hω : 0 < ωi)
    (hζ : 0 < ζ) (hδ : 0 < δ) :
    HasDerivAt (displacementCoeff E1 ζ δ ωi ci)
      (-Complex.I * (E1 : ℂ) * heisenbergModeCoeff ζ δ ωi ci t) t := by
  have hΓne : (modeFreq ζ δ ωi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (modeFreq_pos hω hζ hδ).ne'
  have hhalf := ((hasDerivAt_id' t).const_mul (modeFreq ζ δ ωi)).div_const 2
  have hs := (Real.hasDerivAt_sin (modeFreq ζ δ ωi * t / 2)).comp t hhalf
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sin (modeFreq ζ δ ωi * s / 2) ^ 2)
      (Real.sin (modeFreq ζ δ ωi * t) * (modeFreq ζ δ ωi / 2)) t := by
    convert (hs.mul hs).congr_deriv ?_ using 1
    · funext s; simp [sq]
    · change Real.cos (modeFreq ζ δ ωi * t / 2) * (modeFreq ζ δ ωi * 1 / 2) *
          Real.sin (modeFreq ζ δ ωi * t / 2) +
        Real.sin (modeFreq ζ δ ωi * t / 2) *
          (Real.cos (modeFreq ζ δ ωi * t / 2) * (modeFreq ζ δ ωi * 1 / 2)) =
        Real.sin (modeFreq ζ δ ωi * t) * (modeFreq ζ δ ωi / 2)
      rw [← show 2 * Real.sin (modeFreq ζ δ ωi * t / 2) * Real.cos (modeFreq ζ δ ωi * t / 2) =
        Real.sin (modeFreq ζ δ ωi * t) from by
        rw [← Real.sin_two_mul, show 2 * (modeFreq ζ δ ωi * t / 2) = modeFreq ζ δ ωi * t by ring]]
      ring
  have hlin := ((hasDerivAt_id' t).const_mul (modeFreq ζ δ ωi)).congr_deriv (mul_one _)
  have hs1 := (((Real.hasDerivAt_sin (modeFreq ζ δ ωi * t)).comp t hlin).const_mul E1).div_const
    (modeFreq ζ δ ωi)
  have h1 := ((hsq.const_mul (E1 * ωi / modeFreq ζ δ ωi ^ 2)).ofReal_comp).mul_const
    (((δ - ζ : ℝ) : ℂ) * star ci - ((ζ + δ : ℝ) : ℂ) * ci)
  have h2 := ((hs1.ofReal_comp).const_mul Complex.I).mul_const ci
  refine (h1.sub h2).congr_deriv ?_
  rw [heisenbergModeCoeff_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [hΓne]; rw [← sub_eq_zero]; ring_nf; rw [Complex.I_sq]; ring

/-- Exact integral representation $\mu_i(t) = -i E_1 \int_0^t u_i(s)\,ds$. -/
theorem displacementCoeff_eq_integral {E1 ζ δ ωi : ℝ} {ci : ℂ} (t : ℝ) (hω : 0 < ωi)
    (hζ : 0 < ζ) (hδ : 0 < δ) :
    displacementCoeff E1 ζ δ ωi ci t =
      ∫ s in (0 : ℝ)..t, -Complex.I * (E1 : ℂ) * heisenbergModeCoeff ζ δ ωi ci s := by
  have hcont : Continuous fun s ↦ -Complex.I * (E1 : ℂ) * heisenbergModeCoeff ζ δ ωi ci s := by
    simp only [heisenbergModeCoeff_def]
    exact Continuous.mul continuous_const ((Continuous.sub
      (Continuous.mul continuous_const (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      (Continuous.mul (Continuous.mul continuous_const (Complex.continuous_ofReal.comp
        (Continuous.mul continuous_const
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
        continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_displacementCoeff s hω hζ hδ) (hcont.intervalIntegrable 0 t),
    displacementCoeff_zero, sub_zero]

/-- Magnus exponent $\sigma_x \otimes \sum_i (\mu_i(t) a_i^\dagger - \mu_i^*(t) a_i)$ of
Eq. (14) (`NH_open.tex:172`). -/
def magnusExponent {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  sigmaX ⊗ₜ[ℂ] bathLinear (fun i ↦ displacementCoeff E1 ζ δ (ω i) (c i) t)
    (fun i ↦ -star (displacementCoeff E1 ζ δ (ω i) (c i) t))
/-- Definitional equality for `magnusExponent`. -/
theorem magnusExponent_def {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) :
    magnusExponent E1 ζ δ ω c t = sigmaX ⊗ₜ[ℂ] bathLinear
      (fun i ↦ displacementCoeff E1 ζ δ (ω i) (c i) t)
      (fun i ↦ -star (displacementCoeff E1 ζ δ (ω i) (c i) t)) := by rfl

/-- At $t = 0$, `magnusExponent` vanishes. -/
theorem magnusExponent_zero {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) :
    magnusExponent E1 ζ δ ω c 0 = 0 := by
  simp [magnusExponent_def, bathLinear_def]

/-- Derivative of `magnusExponent` coefficients equals `(-i) • interactionHamHeisenberg`. -/
theorem magnusExponent_deriv {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ)
    (hω : ∀ i, 0 < ω i) (hζ : 0 < ζ) (hδ : 0 < δ) :
    sigmaX ⊗ₜ[ℂ] bathLinear
        (fun i ↦ deriv (displacementCoeff E1 ζ δ (ω i) (c i)) t)
        (fun i ↦ deriv (fun s ↦ -star (displacementCoeff E1 ζ δ (ω i) (c i) s)) t) =
      (-Complex.I) • interactionHamHeisenberg E1 ζ δ ω c t := by
  have hdu : (fun i ↦ deriv (displacementCoeff E1 ζ δ (ω i) (c i)) t) =
      (-Complex.I * (E1 : ℂ)) • fun i ↦ heisenbergModeCoeff ζ δ (ω i) (c i) t :=
    funext fun i ↦ (hasDerivAt_displacementCoeff t (hω i) hζ hδ).deriv
  have hdv : (fun i ↦ deriv (fun s ↦ -star (displacementCoeff E1 ζ δ (ω i) (c i) s)) t) =
      (-Complex.I * (E1 : ℂ)) • fun i ↦ star (heisenbergModeCoeff ζ δ (ω i) (c i) t) := by
    funext i
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_displacementCoeff (E1 := E1) (ci := c i) t (hω i) hζ hδ)).neg
    change HasDerivAt (fun s ↦ -star (displacementCoeff E1 ζ δ (ω i) (c i) s))
      (-star (-Complex.I * (E1 : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t)) t at h
    rw [h.deriv]; simp only [Pi.smul_apply, smul_eq_mul, star_mul, star_neg, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hdu, hdv, bathLinear_smul, TensorProduct.tmul_smul, interactionHamHeisenberg_def,
    interactionLin_def, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]

/-- Closed-form squared modulus $|\mu_i(t)|^2$ (`NH_open.tex:176–177`). -/
theorem norm_sq_displacementCoeff (E1 ζ δ ωi : ℝ) (ci : ℂ) (t : ℝ) :
    ‖displacementCoeff E1 ζ δ ωi ci t‖ ^ 2 =
      (E1 ^ 2 / modeFreq ζ δ ωi ^ 4) *
        ((ζ ^ 2 * ci.re ^ 2 + δ ^ 2 * ci.im ^ 2) *
          (4 * ωi ^ 2 * Real.sin (modeFreq ζ δ ωi * t / 2) ^ 4) +
          modeFreq ζ δ ωi ^ 2 * Complex.normSq ci * Real.sin (modeFreq ζ δ ωi * t) ^ 2 +
          4 * modeFreq ζ δ ωi * ωi * (δ - ζ) * ci.re * ci.im *
            Real.sin (modeFreq ζ δ ωi * t / 2) ^ 2 * Real.sin (modeFreq ζ δ ωi * t)) := by
  rw [Complex.sq_norm, Complex.normSq_apply, displacementCoeff_apply]
  by_cases hΓ : modeFreq ζ δ ωi = 0
  · rw [hΓ]; simp
  · simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    field_simp [hΓ]; ring

end Papers.arxiv_2511_09990

end

end
