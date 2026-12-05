module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2510_25948.SpectralTheorem
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# $\mathfrak{su}(1,1)$ Discrete Series and Scalar Meixner Representation

Section 6 (*Meixner type polynomials*, `MVOP_algebrav4.tex`, `lines 1008–1044`) of
Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued orthogonal
polynomials* (`arXiv:2510.25948v2`).

- **Main declarations**: `meixnerLambda`, `meixnerRhoPlus`, `meixnerRhoMinus`, `meixnerH`,
  `meixnerLPlus`, `meixnerLMinus`, `meixnerP`, `meixnerC`, `meixnerWeight`, `meixnerNorm`,
  `meixnerWeight_mul_eq_negativeBinomialWeightReal`,
  `inv_meixnerNorm_eq_negativeBinomialWeightReal`, `scalarMeixnerPoly`,
  `hasSum_scalarMeixnerPoly_gen`, `hasSum_scalarMeixnerPoly_mul`, `meixnerPhiVec`,
  `meixnerKetHilbertBasis`, `meixnerPhiHilbertBasis`, `scalarMeixnerPoly_recurrence`,
  `scalarMeixnerPoly_eq_inner_meixnerPhiVec`, `meixnerP_eigenvalue_inner`,
  `meixnerH_tridiag_meixnerPhiVec_inner`.
- **Source correspondence**: `lines 1010–1022` (`meixnerH`, `meixnerLPlus`, `meixnerLMinus`,
  `meixnerP`), `\label{eq:spectrum-P-meixner}` (`lines 1024–1027`), `lines 1032–1039`
  (`scalarMeixnerPoly`), `\label{eq:weight-norm-scalar-meixner}` (`lines 1041–1044`).
- **Statement notes**: `line 1019` (`a, b ∈ ℝ` with `b` unused, requires `a > 0`); `line 1034`
  defines `M_k(j; β, c)`, whereas `lines 1061, 1066, 1090, 1096–1097` swap the arguments to
  `M_k(j; c, β)`.
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open scoped ComplexConjugate ENNReal InnerProductSpace Nat NNReal

private lemma coe_finiteSupportVec (k : ℕ) : (finiteSupportVec k : lp (fun _ : ℕ ↦ ℂ) 2) =
    lp.single 2 k (E := fun _ : ℕ ↦ ℂ) (1 : ℂ) := rfl

private lemma inner_finiteSupportBasis (i j : ℕ) :
    ⟪finiteSupportBasis i, finiteSupportBasis j⟫_ℂ = if i = j then 1 else 0 := by
  rw [finiteSupportBasis_apply, finiteSupportBasis_apply,
    orthonormal_iff_ite.mp finiteSupportVec_orthonormal]

private lemma inner_eq_of_basis
    (T S : TauCeti.finiteSupportL2 ℂ →ₗ[ℂ] TauCeti.finiteSupportL2 ℂ)
    (h : ∀ k l : ℕ, ⟪T (finiteSupportBasis k), finiteSupportBasis l⟫_ℂ =
      ⟪finiteSupportBasis k, S (finiteSupportBasis l)⟫_ℂ) (x y : TauCeti.finiteSupportL2 ℂ) :
    ⟪T x, y⟫_ℂ = ⟪x, S y⟫_ℂ := by
  rw [← finiteSupportBasis.linearCombination_repr x, ← finiteSupportBasis.linearCombination_repr y,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
  simp_rw [map_sum, LinearMap.map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [h l k]

/-! ### 1. $\mathfrak{su}(1,1)$ Discrete Series Operators on `TauCeti.finiteSupportL2 ℂ` -/

section SU11Operators
/-- Diagonal eigenvalues `λ_k = β / 2 + k` of `meixnerH`. -/
noncomputable def meixnerLambda (β : ℝ) (k : ℕ) : ℝ := β / 2 + k
/-- Definitional formula for `meixnerLambda`. -/
theorem meixnerLambda_def (β : ℝ) (k : ℕ) : meixnerLambda β k = β / 2 + k := rfl
/-- Raising coefficients `ρ^+_k = √((k + 1)(β + k))` of `meixnerLPlus`. -/
noncomputable def meixnerRhoPlus (β : ℝ) (k : ℕ) : ℝ := √((k + 1 : ℝ) * (β + k))
/-- Lowering coefficients `ρ^-_k = √(k(β + k - 1))` of `meixnerLMinus`. -/
noncomputable def meixnerRhoMinus (β : ℝ) (k : ℕ) : ℝ := √((k : ℝ) * (β + k - 1))

@[simp] theorem meixnerRhoMinus_zero (β : ℝ) : meixnerRhoMinus β 0 = 0 := by simp [meixnerRhoMinus]
/-- Symmetry relation `ρ^+_k = ρ^-_{k + 1}` between $\mathfrak{su}(1,1)$ ladder coefficients. -/
theorem meixnerRhoPlus_eq_rhoMinus_succ (β : ℝ) (k : ℕ) :
    meixnerRhoPlus β k = meixnerRhoMinus β (k + 1) := by
  simp only [meixnerRhoPlus, meixnerRhoMinus, Nat.cast_add, Nat.cast_one]; ring_nf
/-- Square formula `(ρ^+_k)^2 = (k + 1)(β + k)` for `0 ≤ β`. -/
theorem meixnerRhoPlus_sq {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    meixnerRhoPlus β k ^ 2 = (k + 1 : ℝ) * (β + k) := Real.sq_sqrt (by positivity)
/-- Square formula `(ρ^-_k)^2 = k(β + k - 1)` for `0 ≤ β`. -/
theorem meixnerRhoMinus_sq {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    meixnerRhoMinus β k ^ 2 = (k : ℝ) * (β + k - 1) := by
  cases k with | zero => simp | succ m =>
    rw [← meixnerRhoPlus_eq_rhoMinus_succ, meixnerRhoPlus_sq hβ m]; push_cast; ring

/-- Diagonal Cartan generator `H` of the $\mathfrak{su}(1,1)$ discrete series representation. -/
noncomputable def meixnerH (β : ℝ) :
    TauCeti.finiteSupportL2 ℂ →ₗ[ℂ] TauCeti.finiteSupportL2 ℂ :=
  finiteSupportBasis.constr ℂ fun k ↦ (meixnerLambda β k : ℂ) • finiteSupportBasis k
/-- Raising ladder generator `L^+` of the $\mathfrak{su}(1,1)$ discrete series representation. -/
noncomputable def meixnerLPlus (β : ℝ) :
    TauCeti.finiteSupportL2 ℂ →ₗ[ℂ] TauCeti.finiteSupportL2 ℂ :=
  finiteSupportBasis.constr ℂ fun k ↦ (meixnerRhoPlus β k : ℂ) • finiteSupportBasis (k + 1)
/-- Lowering ladder generator `L^-` of the $\mathfrak{su}(1,1)$ discrete series representation. -/
noncomputable def meixnerLMinus (β : ℝ) :
    TauCeti.finiteSupportL2 ℂ →ₗ[ℂ] TauCeti.finiteSupportL2 ℂ :=
  finiteSupportBasis.constr ℂ fun k ↦
    if 0 < k then (meixnerRhoMinus β k : ℂ) • finiteSupportBasis (k - 1) else 0

/-- Action of `meixnerH` on the computational basis vector `finiteSupportBasis k`. -/
theorem meixnerH_basis (β : ℝ) (k : ℕ) : meixnerH β (finiteSupportBasis k) =
    (meixnerLambda β k : ℂ) • finiteSupportBasis k := finiteSupportBasis.constr_basis ℂ _ k
/-- Action of `meixnerLPlus` on the computational basis vector `finiteSupportBasis k`. -/
theorem meixnerLPlus_basis (β : ℝ) (k : ℕ) : meixnerLPlus β (finiteSupportBasis k) =
    (meixnerRhoPlus β k : ℂ) • finiteSupportBasis (k + 1) := finiteSupportBasis.constr_basis ℂ _ k
/-- Action of `meixnerLMinus` on the computational basis vector `finiteSupportBasis k`. -/
theorem meixnerLMinus_basis (β : ℝ) (k : ℕ) : meixnerLMinus β (finiteSupportBasis k) =
    if 0 < k then (meixnerRhoMinus β k : ℂ) • finiteSupportBasis (k - 1) else 0 :=
  finiteSupportBasis.constr_basis ℂ _ k

/-- Symmetry of the Cartan operator `meixnerH β` on `TauCeti.finiteSupportL2 ℂ`. -/
theorem meixnerH_isSymmetric (β : ℝ) : (meixnerH β).IsSymmetric :=
  inner_eq_of_basis (meixnerH β) (meixnerH β) fun k l ↦ by
    simp only [meixnerH_basis, inner_smul_left (𝕜 := ℂ) (E := TauCeti.finiteSupportL2 ℂ),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.finiteSupportL2 ℂ), inner_finiteSupportBasis,
      Complex.conj_ofReal]; split_ifs with hkl <;> [subst hkl; simp]; rfl
/-- Mutual adjunction `⟪meixnerLPlus β x, y⟫_ℂ = ⟪x, meixnerLMinus β y⟫_ℂ` on
`TauCeti.finiteSupportL2 ℂ`. -/
theorem meixnerLPlus_adjoint (β : ℝ) (x y : TauCeti.finiteSupportL2 ℂ) :
    ⟪meixnerLPlus β x, y⟫_ℂ = ⟪x, meixnerLMinus β y⟫_ℂ := by
  refine inner_eq_of_basis (meixnerLPlus β) (meixnerLMinus β) (fun k l ↦ ?_) x y
  rw [meixnerLPlus_basis, meixnerLMinus_basis,
    inner_smul_left (𝕜 := ℂ) (E := TauCeti.finiteSupportL2 ℂ),
    Complex.conj_ofReal, inner_finiteSupportBasis]
  cases l with | zero => simp | succ m =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel,
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.finiteSupportL2 ℂ), inner_finiteSupportBasis,
      ← meixnerRhoPlus_eq_rhoMinus_succ, Nat.add_right_cancel_iff]
    split_ifs with hkm <;> [subst hkm; simp]; ring

/-- Commutation relation `[H, L^+] = L^+` in $\mathfrak{su}(1,1)$ on
`TauCeti.finiteSupportL2 ℂ`. -/
theorem su11_bracket_H_LPlus (β : ℝ) :
    meixnerH β ∘ₗ meixnerLPlus β - meixnerLPlus β ∘ₗ meixnerH β = meixnerLPlus β := by
  refine finiteSupportBasis.ext fun k ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, meixnerLPlus_basis, LinearMap.map_smul,
    meixnerH_basis, smul_smul, ← sub_smul]; congr 1; simp only [meixnerLambda]; push_cast; ring
/-- Commutation relation `[H, L^-] = -L^-` in $\mathfrak{su}(1,1)$ on
`TauCeti.finiteSupportL2 ℂ`. -/
theorem su11_bracket_H_LMinus (β : ℝ) :
    meixnerH β ∘ₗ meixnerLMinus β - meixnerLMinus β ∘ₗ meixnerH β = -meixnerLMinus β := by
  refine finiteSupportBasis.ext fun k ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, meixnerLMinus_basis]
  cases k with
  | zero => rw [meixnerH_basis, LinearMap.map_smul, meixnerLMinus_basis]; simp
  | succ m =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, LinearMap.map_smul, meixnerH_basis,
      meixnerLMinus_basis, smul_smul, ← sub_smul]
    rw [show -((meixnerRhoMinus β (m + 1) : ℂ) • finiteSupportBasis m) =
      (-(meixnerRhoMinus β (m + 1) : ℂ)) • finiteSupportBasis m from
      Subtype.ext (neg_smul _ _).symm]
    congr 1; simp only [meixnerLambda]; push_cast; ring
/-- Commutation relation `[L^-, L^+] = 2 • H` in $\mathfrak{su}(1,1)$ on
`TauCeti.finiteSupportL2 ℂ`. -/
theorem su11_bracket_LMinus_LPlus {β : ℝ} (hβ : 0 ≤ β) : meixnerLMinus β ∘ₗ meixnerLPlus β -
    meixnerLPlus β ∘ₗ meixnerLMinus β = (2 : ℂ) • meixnerH β := by
  refine finiteSupportBasis.ext fun k ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, meixnerLPlus_basis,
    meixnerLMinus_basis, meixnerH_basis]
  cases k with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceIte, map_zero, sub_zero, LinearMap.map_smul,
      meixnerLMinus_basis, Nat.succ_pos, Nat.add_sub_cancel, smul_smul,
      ← meixnerRhoPlus_eq_rhoMinus_succ]
    congr 1; rw [← sq, ← Complex.ofReal_pow, meixnerRhoPlus_sq hβ 0, meixnerLambda]; push_cast
    ring
  | succ m =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, LinearMap.map_smul,
      meixnerLMinus_basis, meixnerLPlus_basis, smul_smul, ← sub_smul,
      ← meixnerRhoPlus_eq_rhoMinus_succ]
    congr 1; rw [← sq, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      meixnerRhoPlus_sq hβ (m + 1), meixnerRhoPlus_sq hβ m, meixnerLambda]; push_cast; ring

/-- The tridiagonal operator `P = -(1/2) sinh(a)(L^+ + L^-) + cosh(a) H` (`line 1019`). -/
noncomputable def meixnerP (β a : ℝ) :
    TauCeti.finiteSupportL2 ℂ →ₗ[ℂ] TauCeti.finiteSupportL2 ℂ :=
  (-(Real.sinh a / 2 : ℝ) : ℂ) • (meixnerLPlus β + meixnerLMinus β) +
    (Real.cosh a : ℂ) • meixnerH β
/-- Symmetry of `meixnerP β a` on `TauCeti.finiteSupportL2 ℂ`. -/
theorem meixnerP_isSymmetric (β a : ℝ) : (meixnerP β a).IsSymmetric := by
  intro x y; simp only [meixnerP, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, map_neg, Complex.conj_ofReal]
  rw [meixnerLPlus_adjoint β x y, ← inner_conj_symm (meixnerLMinus β x) y,
    ← meixnerLPlus_adjoint β y x, inner_conj_symm, add_comm ⟪x, meixnerLMinus β y⟫_ℂ,
    meixnerH_isSymmetric β x y]
/-- Explicit tridiagonal action of `meixnerP β a` on `finiteSupportBasis k` (`line 1021`). -/
theorem meixnerP_basis (β a : ℝ) (k : ℕ) : meixnerP β a (finiteSupportBasis k) =
    (-(Real.sinh a / 2 * meixnerRhoPlus β k) : ℂ) • finiteSupportBasis (k + 1) +
      (Real.cosh a * meixnerLambda β k : ℂ) • finiteSupportBasis k -
      (if 0 < k then (Real.sinh a / 2 * meixnerRhoMinus β k : ℂ) • finiteSupportBasis (k - 1)
        else 0) := by
  simp only [meixnerP, LinearMap.add_apply, LinearMap.smul_apply, meixnerLPlus_basis,
    meixnerLMinus_basis, meixnerH_basis]
  split_ifs <;> simp only [smul_add, add_zero, smul_smul, sub_zero] <;> module

end SU11Operators

/-! ### 2. Meixner Parameter `c`, Weights, Norms, and Polynomials -/

section MeixnerPolynomials
/-- Hyperbolic Meixner parameter `c = ((cosh a - 1) / sinh a)^2` (`line 1043`). -/
noncomputable def meixnerC (a : ℝ) : ℝ := ((Real.cosh a - 1) / Real.sinh a) ^ 2

/-- Hyperbolic identity `meixnerC a = (cosh a - 1) / (cosh a + 1)`. -/
theorem meixnerC_eq_div (a : ℝ) : meixnerC a = (Real.cosh a - 1) / (Real.cosh a + 1) := by
  by_cases ha : Real.sinh a = 0
  · have hc : Real.cosh a = 1 := by nlinarith [Real.cosh_pos a, Real.cosh_sq_sub_sinh_sq a]
    simp [meixnerC, ha, hc]
  · have hne : Real.cosh a + 1 ≠ 0 := by linarith [Real.cosh_pos a]
    rw [meixnerC, div_pow, show Real.sinh a ^ 2 = (Real.cosh a - 1) * (Real.cosh a + 1) by
      linarith [Real.cosh_sq_sub_sinh_sq a]]
    by_cases h1 : Real.cosh a - 1 = 0 <;> [simp [h1]; field_simp]

/-- Positivity `0 < meixnerC a` for `0 < a`. -/
theorem meixnerC_pos {a : ℝ} (ha : 0 < a) : 0 < meixnerC a := by
  rw [meixnerC_eq_div]
  exact div_pos (sub_pos.mpr (Real.one_lt_cosh.mpr ha.ne')) (by linarith [Real.cosh_pos a])
/-- Upper bound `meixnerC a < 1` for all `a : ℝ`. -/
theorem meixnerC_lt_one (a : ℝ) : meixnerC a < 1 := by
  rw [meixnerC_eq_div, div_lt_one (by linarith [Real.cosh_pos a])]; linarith
/-- Square-root identity `√(meixnerC a) = (cosh a - 1) / sinh a` for `0 < a`. -/
theorem sqrt_meixnerC {a : ℝ} (ha : 0 < a) : √(meixnerC a) = (Real.cosh a - 1) / Real.sinh a :=
  Real.sqrt_sq (div_nonneg (sub_nonneg.mpr (Real.one_lt_cosh.mpr ha.ne').le)
    (Real.sinh_pos_iff.mpr ha).le)
/-- Hyperbolic cosine identity `(1 + c) / (1 - c) = cosh a`. -/
theorem one_add_meixnerC_div_one_sub (a : ℝ) :
    (1 + meixnerC a) / (1 - meixnerC a) = Real.cosh a := by
  rw [meixnerC_eq_div]; have hne : Real.cosh a + 1 ≠ 0 := by linarith [Real.cosh_pos a]
  field_simp; ring
/-- Hyperbolic sine identity `2 √c / (1 - c) = sinh a` for `0 < a`. -/
theorem two_mul_sqrt_meixnerC_div_one_sub {a : ℝ} (ha : 0 < a) :
    2 * √(meixnerC a) / (1 - meixnerC a) = Real.sinh a := by
  rw [sqrt_meixnerC ha, meixnerC_eq_div]; have hs := (Real.sinh_pos_iff.mpr ha).ne'
  have hne : Real.cosh a + 1 ≠ 0 := by linarith [Real.cosh_pos a]
  field_simp; linarith [Real.cosh_sq_sub_sinh_sq a]

/-- Meixner weight `w_j = ((β)_j / j!) c^j` (`line 1043`). -/
noncomputable def meixnerWeight (β c : ℝ) (j : ℕ) : ℝ :=
  ((ascPochhammer ℝ j).eval β / (j ! : ℝ)) * c ^ j
/-- Definitional formula for `meixnerWeight`. -/
theorem meixnerWeight_def (β c : ℝ) (j : ℕ) :
    meixnerWeight β c j = ((ascPochhammer ℝ j).eval β / (j ! : ℝ)) * c ^ j := rfl
/-- Meixner squared-norm factor `h_k = k! / ((β)_k (1 - c)^β c^k)` (`line 1043`). -/
noncomputable def meixnerNorm (β c : ℝ) (k : ℕ) : ℝ :=
  (k ! : ℝ) / ((ascPochhammer ℝ k).eval β * (1 - c) ^ β * c ^ k)
/-- Definitional formula for `meixnerNorm`. -/
theorem meixnerNorm_def (β c : ℝ) (k : ℕ) :
    meixnerNorm β c k = (k ! : ℝ) / ((ascPochhammer ℝ k).eval β * (1 - c) ^ β * c ^ k) := rfl

/-- Positivity of the Meixner discrete weight `w_j` for `0 < β` and `0 < c`. -/
theorem meixnerWeight_pos {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (j : ℕ) :
    0 < meixnerWeight β c j :=
  mul_pos (div_pos (ascPochhammer_pos j β hβ) (Nat.cast_pos.mpr j.factorial_pos)) (pow_pos hc0 j)
/-- Positivity of the Meixner squared-norm factor `h_k` for `0 < β` and `0 < c < 1`. -/
theorem meixnerNorm_pos {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    0 < meixnerNorm β c k :=
  div_pos (Nat.cast_pos.mpr k.factorial_pos) (mul_pos (mul_pos (ascPochhammer_pos k β hβ)
    (Real.rpow_pos_of_pos (sub_pos.mpr hc1) β)) (pow_pos hc0 k))
/-- Reciprocal norm relation `h_k⁻¹ = w_k (1 - c)^β`. -/
theorem inv_meixnerNorm_eq (β c : ℝ) (k : ℕ) :
    (meixnerNorm β c k)⁻¹ = meixnerWeight β c k * (1 - c) ^ β := by
  simp only [meixnerNorm, meixnerWeight, inv_div]; ring

/-- Connection between the Meixner weight `w_j` and
`TauCeti.Probability.negativeBinomialWeightReal` for `0 < β`. -/
theorem meixnerWeight_mul_eq_negativeBinomialWeightReal {β c : ℝ} (hβ : 0 < β) (j : ℕ) :
    meixnerWeight β c j * (1 - c) ^ β =
      TauCeti.Probability.negativeBinomialWeightReal β (1 - c) j := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hβ.le j, meixnerWeight_def]
  have hmc : Ring.multichoose β j = (ascPochhammer ℝ j).eval β / (j ! : ℝ) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer β j
    rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
    exact (eq_div_iff (Nat.cast_ne_zero.mpr j.factorial_ne_zero)).mpr (by linarith)
  rw [hmc, show (1 : ℝ) - (1 - c) = c by ring]
  change ((ascPochhammer ℝ j).eval β / (j ! : ℝ)) * c ^ j * (1 - c) ^ β =
    ((ascPochhammer ℝ j).eval β / (j ! : ℝ)) * (1 - c) ^ β * c ^ j
  ring

/-- Reciprocal squared-norm formula in terms of
`TauCeti.Probability.negativeBinomialWeightReal` for `0 < β`. -/
theorem inv_meixnerNorm_eq_negativeBinomialWeightReal {β c : ℝ} (hβ : 0 < β) (k : ℕ) :
    (meixnerNorm β c k)⁻¹ =
      TauCeti.Probability.negativeBinomialWeightReal β (1 - c) k := by
  rw [inv_meixnerNorm_eq, meixnerWeight_mul_eq_negativeBinomialWeightReal hβ k]

/-- Scalar Meixner polynomials `M_k(j; β, c) = ₂F₁(-j, -k; β; 1 - 1/c)` (`line 1034`). -/
noncomputable def scalarMeixnerPoly (k j : ℕ) (β c : ℝ) : ℝ :=
  ₂F₁ (-(j : ℝ)) (-(k : ℝ)) β (1 - 1 / c)
/-- Symmetry `M_k(j; β, c) = M_j(k; β, c)` of scalar Meixner polynomials. -/
theorem scalarMeixnerPoly_symm (k j : ℕ) (β c : ℝ) :
    scalarMeixnerPoly k j β c = scalarMeixnerPoly j k β c := by
  simp only [scalarMeixnerPoly, ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]
/-- Finite hypergeometric expansion of `scalarMeixnerPoly k j β c`. -/
theorem scalarMeixnerPoly_eq_sum (k j : ℕ) (β c : ℝ) :
    scalarMeixnerPoly k j β c = ∑ i ∈ Finset.range (j + 1), (i ! : ℝ)⁻¹ *
      (ascPochhammer ℝ i).eval (-(j : ℝ)) * (ascPochhammer ℝ i).eval (-(k : ℝ)) *
      ((ascPochhammer ℝ i).eval β)⁻¹ * (1 - 1 / c) ^ i := by
  rw [scalarMeixnerPoly, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    tsum_eq_sum (s := Finset.range (j + 1))]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    simp [ascPochhammer_eval_neg_natCast_of_lt (k := j) (n := n) (by omega)]

private lemma ascPochhammer_eval_add_nat' (m n : ℕ) (a : ℝ) : (ascPochhammer ℝ (m + n)).eval a =
    (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ n).eval (a + m) := by
  rw [← ascPochhammer_mul, Polynomial.eval_mul, show Polynomial.X + (m : Polynomial ℝ) =
    (Polynomial.X + (m : Polynomial ℕ)).map (algebraMap ℕ ℝ) by simp, ascPochhammer_eval_comp]; simp

private lemma coeff_meixnerGen_eq {β : ℝ} (hβ : 0 < β) (c : ℝ) (j k : ℕ) :
    ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * scalarMeixnerPoly k j β c =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (1 - 1 / c) ^ i *
        (if i ≤ k then (ascPochhammer ℝ (k - i)).eval (β + i) / ((k - i)! : ℝ) else 0) := by
  rw [scalarMeixnerPoly_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i ≤ k; swap
  · simp [hik, ascPochhammer_eval_neg_natCast_of_lt (show k < i by omega)]
  have hj_neg : (i ! : ℝ)⁻¹ * (ascPochhammer ℝ i).eval (-(j : ℝ)) =
      (j.choose i : ℝ) * (-1 : ℝ) ^ i := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (j : ℝ) i, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
  have hk_neg : (ascPochhammer ℝ i).eval (-(k : ℝ)) =
      (-1 : ℝ) ^ i * (k ! : ℝ) / ((k - i)! : ℝ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (k : ℝ) i, descPochhammer_eval_eq_descFactorial,
      ← Nat.choose_mul_factorial_mul_factorial hik, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne']
  have hpoch : (ascPochhammer ℝ k).eval β =
      (ascPochhammer ℝ i).eval β * (ascPochhammer ℝ (k - i)).eval (β + i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hik, ascPochhammer_eval_add_nat']
  simp only [hik, ↓reduceIte]; rw [hpoch, hj_neg, hk_neg]
  field_simp [(ascPochhammer_pos i β hβ).ne']
  linear_combination ((j.choose i : ℝ) * (1 - 1 / c) ^ i * (ascPochhammer ℝ (k - i)).eval
    (β + i)) * (by rw [← mul_pow]; simp : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1)

end MeixnerPolynomials

/-! ### 3. Generating Function, Orthogonality, and Hilbert Basis in `ℓ²` -/

section GeneratingAndOrthogonality
private lemma hasSum_one_sub_rpow_neg {b t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦ ((ascPochhammer ℝ m).eval b / (m ! : ℝ)) * t ^ m) ((1 - t) ^ (-b)) := by
  have hsum := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero b).hasSum
    (by simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using ENNReal.ofReal_lt_one.mpr ht)
  rw [zero_add, one_div, ← Real.rpow_neg (sub_pos.mpr (abs_lt.mp ht).2).le] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hd := Ring.descPochhammer_eq_factorial_smul_choose (b + m - 1) m
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    nsmul_eq_mul, show b + (m : ℝ) - 1 - m + 1 = b by ring] at hd
  have hch : Ring.choose (b + m - 1) m = (ascPochhammer ℝ m).eval b / (m ! : ℝ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)).mpr (by rw [mul_comm]; exact hd.symm)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hch]
private lemma hasSum_shift {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (s : ℕ) :
    HasSum (fun k ↦ if s ≤ k then f (k - s) else 0) S := by
  rw [← hasSum_nat_add_iff' s, Finset.sum_eq_zero fun i hi ↦ by
    simp [not_le.mpr (Finset.mem_range.mp hi)], sub_zero]; exact hf.congr_fun fun m ↦ by simp

/-- Generating function for scalar Meixner polynomials (`|t| < 1`, `0 < β`, `c ≠ 0`). -/
theorem hasSum_scalarMeixnerPoly_gen {β c t : ℝ} (hβ : 0 < β) (hc : c ≠ 0) (ht : |t| < 1) (j : ℕ) :
    HasSum (fun k ↦ ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * scalarMeixnerPoly k j β c *
      t ^ k) ((1 - t / c) ^ j * (1 - t) ^ (-((j : ℝ) + β))) := by
  have hshift : ∀ i ∈ Finset.range (j + 1), HasSum (fun k ↦ (j.choose i : ℝ) * (1 - 1 / c) ^ i *
      (if i ≤ k then (ascPochhammer ℝ (k - i)).eval (β + i) / ((k - i)! : ℝ) else 0) * t ^ k)
      ((j.choose i : ℝ) * (1 - 1 / c) ^ i * t ^ i * (1 - t) ^ (-(β + i))) := fun i _ ↦
    (hasSum_shift ((hasSum_one_sub_rpow_neg (b := β + i) ht).mul_left
      ((j.choose i : ℝ) * (1 - 1 / c) ^ i * t ^ i)) i).congr_fun fun k ↦ by
      split_ifs with hik <;> [(rw [show t ^ k = t ^ i * t ^ (k - i) by
        rw [← pow_add, Nat.add_sub_of_le hik]]; ring); simp]
  have hsum := hasSum_sum hshift; have h1t : 0 < 1 - t := sub_pos.mpr (abs_lt.mp ht).2
  have hs : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (1 - 1 / c) ^ i * t ^ i *
      (1 - t) ^ (-(β + i)) = (1 - t) ^ (-β) * ∑ i ∈ Finset.range (j + 1),
      ((1 - 1 / c) * t * (1 - t)⁻¹) ^ i * (1 : ℝ) ^ (j - i) * (j.choose i : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show -(β + i) = -β + -(i : ℝ) by ring, Real.rpow_add h1t, Real.rpow_neg h1t.le (i : ℝ),
      Real.rpow_natCast, ← inv_pow, mul_pow, mul_pow]; simp only [one_pow, mul_one]; ring
  rw [hs, ← add_pow, show (1 - 1 / c) * t * (1 - t)⁻¹ + 1 = (1 - t / c) * (1 - t)⁻¹ by
      field_simp [hc, h1t.ne']; ring, mul_pow, inv_pow, ← Real.rpow_natCast (1 - t) j,
    ← Real.rpow_neg h1t.le, mul_left_comm ((1 - t) ^ (-β)), ← Real.rpow_add h1t,
    show -β + -(j : ℝ) = -((j : ℝ) + β) by ring] at hsum
  exact hsum.congr_fun fun k ↦ by simp only [coeff_meixnerGen_eq hβ c j k, Finset.sum_mul]

private lemma hasFPowerSeriesOnBall_meixnerGen {β c : ℝ} (hβ : 0 < β) (hc : c ≠ 0) (j : ℕ) :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ (1 - t / c) ^ j * (1 - t) ^ (-((j : ℝ) + β)))
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦
        ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * scalarMeixnerPoly k j β c) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun k ↦
    ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * scalarMeixnerPoly k j β c
  have hrad : 1 ≤ p.radius := ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr ↦ by
    have hrt : |(r : ℝ)| < 1 := by rw [abs_of_nonneg r.coe_nonneg]; exact_mod_cast hr
    exact FormalMultilinearSeries.le_radius_of_tendsto p (l := 0) (by
      simpa [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg r.coe_nonneg] using
        (hasSum_scalarMeixnerPoly_gen hβ hc hrt j).summable.tendsto_atTop_zero.norm)
  refine ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr
    fun t ht ↦ ?_
  simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  exact (hasSum_scalarMeixnerPoly_gen hβ hc
    (by simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using ht) j).tsum_eq

private lemma hasSum_changeOrigin_meixnerGen {β c t : ℝ} (hβ : 0 < β) (hc : c ≠ 0) (ht : |t| < 1)
    (j s : ℕ) : HasSum (fun m ↦ ((s + m).choose m : ℝ) * (((ascPochhammer ℝ (s + m)).eval β /
      ((s + m)! : ℝ)) * scalarMeixnerPoly (s + m) j β c) * t ^ m) ((s ! : ℝ)⁻¹ * iteratedDeriv s
      (fun x : ℝ ↦ (1 - x / c) ^ j * (1 - x) ^ (-((j : ℝ) + β))) t) := by
  let a : ℕ → ℝ := fun k ↦ ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * scalarMeixnerPoly k j β c
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hf := hasFPowerSeriesOnBall_meixnerGen hβ hc j
  have hfac := (hf.changeOrigin (ENNReal.coe_lt_one_iff.mpr
    (by rw [← NNReal.coe_lt_coe]; simpa [Real.norm_eq_abs] using ht))).factorial_smul 1 s
  rw [zero_add, ← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at hfac
  rw [← (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr s.factorial_ne_zero)).mpr hfac]
  refine ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin s ↦ ℝ) ℝ (fun _ ↦ 1)).hasSum
    ((p.changeOriginSeries s).hasSum (Metric.eball_subset_eball
      (hf.r_le.trans (p.le_changeOriginSeries_radius s))
      (by simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using ht)))).congr_fun fun m ↦ ?_
  have hterm (u : { u : Finset (Fin (s + m)) // u.card = m }) :
      p.changeOriginSeriesTerm s m u u.2 (fun _ ↦ t) (fun _ ↦ 1) = a (s + m) * t ^ m := by
    rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn]
    rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const_one,
      mul_one, u.2]
  simp only [ContinuousMultilinearMap.apply_apply, FormalMultilinearSeries.changeOriginSeries,
    sum_apply, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_of_subtype
      (Finset.powersetCard m Finset.univ) (fun _ ↦ Finset.mem_powersetCard.trans
        (and_iff_right (Finset.subset_univ _))), Finset.card_powersetCard, Fintype.card_fin]
  dsimp only [a]; ring
private lemma iteratedDeriv_meixnerGen_at_c {β c : ℝ} (hc0 : c ≠ 0) (hc1 : c < 1) (j s : ℕ)
    (hs : s ≤ j) : iteratedDeriv s (fun t : ℝ ↦ (1 - t / c) ^ j * (1 - t) ^ (-((j : ℝ) + β))) c =
      if s = j then (-c⁻¹) ^ j * (j ! : ℝ) * (1 - c) ^ (-((j : ℝ) + β)) else 0 := by
  conv_lhs => arg 3; rw [← add_zero c]
  rw [← congrFun (iteratedDeriv_comp_const_add s _ c) 0]
  have hfun : (fun z : ℝ ↦ (1 - (c + z) / c) ^ j * (1 - (c + z)) ^ (-((j : ℝ) + β))) =
      fun z : ℝ ↦ (-c⁻¹) ^ j * (z ^ j * (1 - (c + z)) ^ (-((j : ℝ) + β))) := by
    ext z; rw [show 1 - (c + z) / c = -c⁻¹ * z by field_simp [hc0]; ring, mul_pow]; ring
  have hf : ContDiffAt ℝ s (fun z : ℝ ↦ z ^ j) 0 := by fun_prop
  have hg : ContDiffAt ℝ s (fun z : ℝ ↦ (1 - (c + z)) ^ (-((j : ℝ) + β))) 0 :=
    (Real.contDiffAt_rpow_const_of_ne (by linarith)).comp 0
      (contDiffAt_const.sub (contDiffAt_const.add contDiffAt_id))
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hf hg]
  split_ifs with hsj
  · subst hsj; rw [Finset.sum_eq_single s (fun i hi _ ↦ by
      have := Finset.mem_range.mp hi; simp [show s - i ≠ 0 by omega])
      (fun h ↦ absurd (Finset.mem_range.mpr (lt_add_one s)) h)]
    simp [Nat.descFactorial_self]; ring
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi; simp [show j - i ≠ 0 by omega], mul_zero]

/-- Orthogonality relation (`∑'`) for scalar Meixner polynomials (`0 < β`, `0 < c < 1`). -/
theorem hasSum_scalarMeixnerPoly_mul {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1) (j l : ℕ) :
    HasSum (fun k ↦ ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * c ^ k *
      scalarMeixnerPoly k j β c * scalarMeixnerPoly k l β c) (if j = l then
        (1 - c) ^ (-β) * ((j ! : ℝ) / ((ascPochhammer ℝ j).eval β * c ^ j)) else 0) := by
  suffices hle : ∀ j l : ℕ, l ≤ j → HasSum (fun k ↦ ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) *
      c ^ k * scalarMeixnerPoly k j β c * scalarMeixnerPoly k l β c) (if j = l then
        (1 - c) ^ (-β) * ((j ! : ℝ) / ((ascPochhammer ℝ j).eval β * c ^ j)) else 0) from
    (le_or_gt l j).elim (hle j l) fun h ↦ by
      simpa only [h.ne, h.ne', ↓reduceIte] using (hle l j h.le).congr_fun fun k ↦ by ring
  clear j l; intro j l hlj
  let a : ℕ → ℝ := fun k ↦ ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * scalarMeixnerPoly k j β c
  let w : ℕ → ℝ := fun s ↦ (s ! : ℝ)⁻¹ * (ascPochhammer ℝ s).eval (-(l : ℝ)) *
    ((ascPochhammer ℝ s).eval β)⁻¹ * (1 - 1 / c) ^ s * (-1 : ℝ) ^ s
  have hdesc (s : ℕ) : HasSum (fun k ↦ (k.descFactorial s : ℝ) * a k * c ^ k)
      (c ^ s * iteratedDeriv s (fun t : ℝ ↦ (1 - t / c) ^ j * (1 - t) ^ (-((j : ℝ) + β))) c) := by
    have hco := ((hasSum_changeOrigin_meixnerGen hβ hc0.ne' (by rwa [abs_of_pos hc0]) j s).mul_left
      (s ! : ℝ)).mul_left (c ^ s)
    rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr s.factorial_ne_zero)] at hco
    rw [← hasSum_nat_add_iff' s, Finset.sum_eq_zero fun k hk ↦ by
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)], sub_zero]
    exact hco.congr_fun fun m ↦ by
      rw [add_comm m s, Nat.descFactorial_eq_factorial_mul_choose, ← Nat.choose_symm
        (Nat.le_add_left m s), Nat.add_sub_cancel_right, pow_add]; simp only [a]; push_cast; ring
  have hsum := hasSum_sum fun s (_ : s ∈ Finset.range (l + 1)) ↦ (hdesc s).mul_left (w s)
  have hsum_s : ∑ s ∈ Finset.range (l + 1), w s * (c ^ s * iteratedDeriv s
      (fun t : ℝ ↦ (1 - t / c) ^ j * (1 - t) ^ (-((j : ℝ) + β))) c) = if j = l then
        (1 - c) ^ (-β) * ((j ! : ℝ) / ((ascPochhammer ℝ j).eval β * c ^ j)) else 0 := by
    by_cases hjl : j = l
    · subst hjl; simp only [↓reduceIte]
      refine Finset.sum_eq_single j (fun s hs hsj ↦ by
        rw [iteratedDeriv_meixnerGen_at_c hc0.ne' hc1 j s
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; simp [hsj])
        (fun h ↦ absurd (Finset.mem_range.mpr (lt_add_one j)) h) |>.trans ?_
      have hneg : (ascPochhammer ℝ j).eval (-(j : ℝ)) * (-1 : ℝ) ^ j = (j ! : ℝ) := by
        rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_self, mul_right_comm, ← mul_pow]; simp
      have hpow : (1 - 1 / c) ^ j * (-c⁻¹) ^ j * (c ^ j * (1 - c) ^ (-((j : ℝ) + β))) =
          (1 - c) ^ (-β) / c ^ j := by
        have h1 : (1 - c) ^ j * (1 - c) ^ (-((j : ℝ) + β)) = (1 - c) ^ (-β) := by
          rw [← Real.rpow_natCast (1 - c) j, ← Real.rpow_add (sub_pos.mpr hc1)]; congr 1; ring
        rw [← mul_pow, show (1 - 1 / c) * -c⁻¹ = (1 - c) * c⁻¹ * c⁻¹ by
            field_simp [hc0.ne']; ring, mul_pow, mul_pow, inv_pow]; field_simp [hc0.ne']
        linear_combination h1
      rw [iteratedDeriv_meixnerGen_at_c hc0.ne' hc1 j j le_rfl]; simp only [↓reduceIte, w]
      rw [show (j ! : ℝ)⁻¹ * (ascPochhammer ℝ j).eval (-(j : ℝ)) * ((ascPochhammer ℝ j).eval β)⁻¹ *
          (1 - 1 / c) ^ j * (-1 : ℝ) ^ j * (c ^ j * ((-c⁻¹) ^ j * (j ! : ℝ) *
          (1 - c) ^ (-((j : ℝ) + β)))) = (j ! : ℝ)⁻¹ * (j ! : ℝ) * ((ascPochhammer ℝ j).eval β)⁻¹ *
          ((ascPochhammer ℝ j).eval (-(j : ℝ)) * (-1 : ℝ) ^ j) * ((1 - 1 / c) ^ j * (-c⁻¹) ^ j *
          (c ^ j * (1 - c) ^ (-((j : ℝ) + β)))) by ring, inv_mul_cancel₀
          (Nat.cast_ne_zero.mpr j.factorial_ne_zero), one_mul, hneg, hpow]
      field_simp [(ascPochhammer_pos j β hβ).ne', hc0.ne']
    · simp only [hjl, ↓reduceIte]; refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_lt : s < j := by have := Finset.mem_range.mp hs; omega
      rw [iteratedDeriv_meixnerGen_at_c hc0.ne' hc1 j s hs_lt.le]; simp [hs_lt.ne]
  rw [hsum_s] at hsum; refine hsum.congr_fun fun k ↦ ?_
  rw [scalarMeixnerPoly_eq_sum k l β c, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (k : ℝ) s, descPochhammer_eval_eq_descFactorial]
  simp only [a, w]; ring

private lemma meixnerNorm_rpow_neg_half {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1)
    (m : ℕ) : (meixnerNorm β c m) ^ (-(1 / 2 : ℝ)) = √(meixnerWeight β c m) * √((1 - c) ^ β) := by
  have hm := (meixnerNorm_pos hβ hc0 hc1 m).le
  rw [Real.rpow_neg hm, ← Real.inv_rpow hm, inv_meixnerNorm_eq,
    Real.mul_rpow (meixnerWeight_pos hβ hc0 m).le (Real.rpow_pos_of_pos (sub_pos.mpr hc1) β).le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

private lemma meixnerPhiCoeff_sq_hasSum {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (j l : ℕ) :
    HasSum (fun k ↦ (scalarMeixnerPoly k j β (meixnerC a) * (meixnerNorm β (meixnerC a) k) ^
      (-(1 / 2 : ℝ)) * (meixnerWeight β (meixnerC a) j) ^ (1 / 2 : ℝ)) *
      (scalarMeixnerPoly k l β (meixnerC a) * (meixnerNorm β (meixnerC a) k) ^ (-(1 / 2 : ℝ)) *
        (meixnerWeight β (meixnerC a) l) ^ (1 / 2 : ℝ))) (if j = l then 1 else 0) := by
  let c := meixnerC a; have hc0 : 0 < c := meixnerC_pos ha; have hc1 : c < 1 := meixnerC_lt_one a
  have hmul := (hasSum_scalarMeixnerPoly_mul hβ hc0 hc1 j l).mul_left
    ((1 - c) ^ β * (meixnerWeight β c j) ^ (1 / 2 : ℝ) * (meixnerWeight β c l) ^ (1 / 2 : ℝ))
  have hval : (1 - c) ^ β * (meixnerWeight β c j) ^ (1 / 2 : ℝ) *
      (meixnerWeight β c l) ^ (1 / 2 : ℝ) * (if j = l then (1 - c) ^ (-β) *
        ((j ! : ℝ) / ((ascPochhammer ℝ j).eval β * c ^ j)) else 0) = if j = l then 1 else 0 := by
    split_ifs with hjl; swap; · simp
    subst hjl
    rw [mul_assoc ((1 - c) ^ β), ← Real.rpow_add (meixnerWeight_pos hβ hc0 j), add_halves,
      Real.rpow_one, mul_mul_mul_comm, ← Real.rpow_add (sub_pos.mpr hc1), add_neg_cancel,
      Real.rpow_zero, one_mul, meixnerWeight]; field_simp [(ascPochhammer_pos j β hβ).ne', hc0.ne']
  rw [hval] at hmul; refine hmul.congr_fun fun k ↦ ?_
  have hn : meixnerNorm β c k ^ (-(1 / 2 : ℝ)) * meixnerNorm β c k ^ (-(1 / 2 : ℝ)) =
      ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * c ^ k * (1 - c) ^ β := by
    rw [← Real.rpow_add (meixnerNorm_pos hβ hc0 hc1 k), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by
      norm_num, Real.rpow_neg_one, inv_meixnerNorm_eq, meixnerWeight]
  dsimp only [c] at hn ⊢; linear_combination (scalarMeixnerPoly k j β (meixnerC a) *
    scalarMeixnerPoly k l β (meixnerC a) * (meixnerWeight β (meixnerC a) j ^ (1 / 2 : ℝ) *
      meixnerWeight β (meixnerC a) l ^ (1 / 2 : ℝ))) * hn

/-- Orthonormal Meixner eigenvectors `|φ_j⟩` in `lp (fun _ : ℕ ↦ ℂ) 2` (`line 1038`). -/
noncomputable def meixnerPhiVec (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ ((scalarMeixnerPoly k j β (meixnerC a) * (meixnerNorm β (meixnerC a) k) ^
      (-(1 / 2 : ℝ)) * (meixnerWeight β (meixnerC a) j) ^ (1 / 2 : ℝ) : ℝ) : ℂ), by
    refine memℓp_gen ((meixnerPhiCoeff_sq_hasSum hβ ha j j).summable.congr fun k ↦ ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
    ring⟩
@[simp] theorem meixnerPhiVec_apply (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (j k : ℕ) :
    meixnerPhiVec β a hβ ha j k = ((scalarMeixnerPoly k j β (meixnerC a) *
      (meixnerNorm β (meixnerC a) k) ^ (-(1 / 2 : ℝ)) *
      (meixnerWeight β (meixnerC a) j) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := rfl

/-- Coordinate symmetry `φ_j(k) = φ_k(j)` of `meixnerPhiVec`. -/
theorem meixnerPhiVec_symm (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (j k : ℕ) :
    meixnerPhiVec β a hβ ha j k = meixnerPhiVec β a hβ ha k j := by
  simp only [meixnerPhiVec_apply]; refine congrArg Complex.ofReal ?_
  rw [scalarMeixnerPoly_symm, meixnerNorm_rpow_neg_half hβ (meixnerC_pos ha) (meixnerC_lt_one a) k,
    meixnerNorm_rpow_neg_half hβ (meixnerC_pos ha) (meixnerC_lt_one a) j]
  simp only [Real.sqrt_eq_rpow]; ring
/-- Orthonormality `⟪meixnerPhiVec β a hβ ha j, meixnerPhiVec β a hβ ha l⟫_ℂ = δ_{j,l}`. -/
theorem meixnerPhiVec_inner (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (j l : ℕ) :
    ⟪meixnerPhiVec β a hβ ha j, meixnerPhiVec β a hβ ha l⟫_ℂ = if j = l then 1 else 0 := by
  refine (lp.hasSum_inner (meixnerPhiVec β a hβ ha j) (meixnerPhiVec β a hβ ha l)).unique ?_
  have h := Complex.ofRealCLM.hasSum (meixnerPhiCoeff_sq_hasSum hβ ha j l)
  simp only [apply_ite Complex.ofRealCLM, Complex.ofRealCLM_apply, Complex.ofReal_one,
    Complex.ofReal_zero] at h
  exact h.congr_fun fun k ↦ by
    rw [RCLike.inner_apply' (𝕜 := ℂ), meixnerPhiVec_apply, meixnerPhiVec_apply]
    simp [Complex.conj_ofReal, mul_comm]
/-- Orthonormality of the eigenbasis sequence `meixnerPhiVec β a hβ ha` in `lp ℂ 2`. -/
theorem meixnerPhiVec_orthonormal (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) :
    Orthonormal ℂ (meixnerPhiVec β a hβ ha) :=
  orthonormal_iff_ite.mpr (meixnerPhiVec_inner β a hβ ha)
/-- Dual completeness identity `∑'_j star (φ_j(k)) * φ_j(l) = δ_{k,l}`. -/
theorem hasSum_star_meixnerPhiVec_mul (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (k l : ℕ) :
    HasSum (fun j ↦ star (meixnerPhiVec β a hβ ha j k) * meixnerPhiVec β a hβ ha j l)
      (if k = l then 1 else 0) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (meixnerPhiVec β a hβ ha k) (meixnerPhiVec β a hβ ha l)
  rw [meixnerPhiVec_inner β a hβ ha k l] at h; refine h.congr_fun fun j ↦ ?_
  rw [meixnerPhiVec_symm β a hβ ha k j, meixnerPhiVec_symm β a hβ ha l j,
    RCLike.inner_apply' (𝕜 := ℂ)]; rfl

/-- Canonical Hilbert basis `(lp.single 2 k 1)_k` of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def meixnerKetHilbertBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
@[simp] theorem meixnerKetHilbertBasis_apply (k : ℕ) :
    meixnerKetHilbertBasis k = (finiteSupportVec k : lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [coe_finiteSupportVec, ← meixnerKetHilbertBasis.repr_symm_single k]; rfl
/-- Complete orthonormal Hilbert basis `(meixnerPhiVec β a hβ ha j)_j` of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def meixnerPhiHilbertBasis (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) :
    HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.mk (meixnerPhiVec_orthonormal β a hβ ha) (by
    let v := meixnerPhiVec β a hβ ha; let S0 := Submodule.span ℂ (Set.range v)
    have hsingle (k : ℕ) : lp.single 2 k (E := fun _ : ℕ ↦ ℂ) (1 : ℂ) ∈ S0.topologicalClosure := by
      let ek : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 k (1 : ℂ)
      let S : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦ ∑ j ∈ Finset.range N, ⟪v j, ek⟫_ℂ • v j
      have hin (j : ℕ) : ⟪v j, ek⟫_ℂ = star (v j k) := by rw [lp.inner_single_right]; simp
      have hnorm (N : ℕ) : ‖ek - S N‖ ^ 2 = (1 : ℝ) -
          ∑ j ∈ Finset.range N, (star (v j k) * v j k).re := by
        have hek : ‖ek‖ ^ 2 = 1 := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), lp.inner_single_left]; simp [ek]
        have hS_in : ⟪ek, S N⟫_ℂ = ∑ j ∈ Finset.range N, star (v j k) * v j k := by
          simp only [S, inner_sum, inner_smul_right, hin]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← inner_conj_symm, hin]; simp
        have hS_sq : ‖S N‖ ^ 2 = ∑ j ∈ Finset.range N, (star (v j k) * v j k).re := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), (meixnerPhiVec_orthonormal β a hβ ha).inner_sum _ _
            (Finset.range N), RCLike.re_to_complex, Complex.re_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hin j]; simp [mul_comm]
        rw [norm_sub_sq (𝕜 := ℂ), hek, hS_in, hS_sq, RCLike.re_to_complex, Complex.re_sum]; ring
      have hlim : Filter.Tendsto (fun N ↦ ‖ek - S N‖ ^ 2) Filter.atTop (nhds 0) := by
        have ht1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((Complex.reCLM.continuous.tendsto
          _).comp (hasSum_star_meixnerPhiVec_mul β a hβ ha k k).tendsto_sum_nat)
        simp only [↓reduceIte, Complex.reCLM_apply, Complex.one_re, sub_self] at ht1
        exact ht1.congr fun N ↦ by dsimp only [Function.comp_def]; rw [hnorm N]; simp [v]
      refine S0.isClosed_topologicalClosure.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr <|
        by have hsq := (Real.continuous_sqrt.tendsto 0).comp hlim; rw [Real.sqrt_zero] at hsq
           exact hsq.congr fun N ↦ by
             rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), norm_sub_rev])
        (Filter.Eventually.of_forall fun N ↦ Submodule.le_topologicalClosure _ <|
          Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    rw [le_top.antisymm le_top]; intro x _
    refine S0.isClosed_topologicalClosure.mem_of_tendsto
      (lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) ENNReal.ofNat_ne_top x).tendsto_sum_nat
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun k _ ↦ ?_)
    rw [show lp.single 2 k (x k) = x k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) by
      simpa [mul_one] using lp.single_smul (E := fun _ : ℕ ↦ ℂ) 2 k (x k) (1 : ℂ)]
    exact S0.topologicalClosure.smul_mem (x k) (hsingle k))
@[simp] theorem meixnerPhiHilbertBasis_apply (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    meixnerPhiHilbertBasis β a hβ ha j = meixnerPhiVec β a hβ ha j :=
  congrFun (HilbertBasis.coe_mk (meixnerPhiVec_orthonormal β a hβ ha) _) j

end GeneratingAndOrthogonality

/-! ### 4. Spectral and Tridiagonal Equations -/

section SpectralAndTridiagonal

private lemma hasSum_mul_pow_shift {g : ℕ → ℝ} {t S : ℝ} (h : HasSum (fun m ↦ g m * t ^ m) S) :
    HasSum (fun m ↦ (if 0 < m then g (m - 1) else 0) * t ^ m) (t * S) := by
  rw [← hasSum_nat_add_iff' 1, Finset.range_one, Finset.sum_singleton]
  simpa [sub_zero] using (h.mul_left t).congr_fun fun m ↦ by simp [pow_succ]; ring

private lemma hasFPowerSeriesAt_ofScalars_of_hasSum {seq : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, |t| < 1 → HasSum (fun m ↦ seq m * t ^ m) (g t)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ seq) 0 := by
  let r : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have h12 : |(r : ℝ)| < 1 := by change |(1 / 2 : ℝ)| < 1; norm_num
  have hrad : (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ seq).radius :=
    FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) <| by
      simpa [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg r.coe_nonneg] using ((hg r h12).summable.tendsto_atTop_zero).norm
  refine ⟨r, hrad, ENNReal.coe_pos.mpr (by change (0 : ℝ) < 1 / 2; norm_num), fun {t} ht ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
    ← NNReal.coe_lt_coe] at ht; rw [zero_add]
  exact (hg t ((by simpa [Real.norm_eq_abs] using ht : |t| < (r : ℝ)).trans
    (by change (1 / 2 : ℝ) < 1; norm_num))).congr_fun fun m ↦ by simp [smul_eq_mul, mul_comm]

/-- Three-term recurrence relation for scalar Meixner polynomials (`0 < β`, `c ≠ 0`). -/
theorem scalarMeixnerPoly_recurrence {β c : ℝ} (hβ : 0 < β) (hc : c ≠ 0) (k j : ℕ) :
    c * (β + k) * scalarMeixnerPoly (k + 1) j β c -
      (c * (β + k) + k - (1 - c) * j) * scalarMeixnerPoly k j β c +
      (if 0 < k then (k : ℝ) * scalarMeixnerPoly (k - 1) j β c else 0) = 0 := by
  let a : ℕ → ℝ := fun m ↦ ((ascPochhammer ℝ m).eval β / (m ! : ℝ)) * scalarMeixnerPoly m j β c
  let f : ℝ → ℝ := fun t ↦ (1 - t / c) ^ j * (1 - t) ^ (-((j : ℝ) + β))
  have hode : (fun t : ℝ ↦ (c - (1 + c) * t + t ^ 2) * deriv f t) =ᶠ[nhds 0]
      fun t : ℝ ↦ (c * β - (1 - c) * j - β * t) * f t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr (abs_lt.mp (by simpa [Real.dist_eq] using ht)).2
    have hdf : deriv f t = (j : ℝ) * (1 - t / c) ^ (j - 1) * (-c⁻¹) *
        (1 - t) ^ (-((j : ℝ) + β)) + (1 - t / c) ^ j * (((j : ℝ) + β) *
        (1 - t) ^ (-((j : ℝ) + β) - 1)) :=
      (((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const c)).pow j).congr_deriv
        (by ring)).mul ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).rpow_const
        (p := -((j : ℝ) + β)) (Or.inl h1t.ne')).congr_deriv (by ring))).deriv
    have hrpow : (1 - t) * (1 - t) ^ (-((j : ℝ) + β) - 1) = (1 - t) ^ (-((j : ℝ) + β)) := by
      nth_rw 1 [← Real.rpow_one (1 - t)]; rw [← Real.rpow_add h1t]; congr 1; ring
    have hjpow : (c - t) * ((j : ℝ) * (1 - t / c) ^ (j - 1) * (-c⁻¹)) =
        -(j : ℝ) * (1 - t / c) ^ j := by cases j with | zero => simp | succ j' =>
      simp only [Nat.add_sub_cancel, pow_succ']; field_simp [hc]
    rw [show c - (1 + c) * t + t ^ 2 = (c - t) * (1 - t) by ring, hdf]; dsimp only [f]
    linear_combination ((1 - t) * (1 - t) ^ (-((j : ℝ) + β))) * hjpow +
      ((c - t) * ((j : ℝ) + β) * (1 - t / c) ^ j) * hrpow
  let lhsC : ℕ → ℝ := fun m ↦ c * ((m + 1 : ℕ) : ℝ) * a (m + 1) -
    (1 + c) * (m : ℝ) * a m + if 0 < m then ((m - 1 : ℕ) : ℝ) * a (m - 1) else 0
  let rhsC : ℕ → ℝ := fun m ↦ (c * β - (1 - c) * j) * a m - if 0 < m then β * a (m - 1) else 0
  have hlhs : HasFPowerSeriesAt (fun t ↦ (c - (1 + c) * t + t ^ 2) * deriv f t)
      (FormalMultilinearSeries.ofScalars ℝ lhsC) 0 :=
    hasFPowerSeriesAt_ofScalars_of_hasSum fun t ht ↦ by
      have hdf : HasSum (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) * a (m + 1)) * t ^ m) (deriv f t) := by
        have hco := hasSum_changeOrigin_meixnerGen hβ hc ht j 1
        rw [show (1 ! : ℝ)⁻¹ * iteratedDeriv 1 f t = deriv f t by simp [iteratedDeriv_one]] at hco
        exact hco.congr_fun fun m ↦ by rw [add_comm 1 m, Nat.choose_succ_self_right]
      have h2 : HasSum (fun m : ℕ ↦ (m : ℝ) * a m * t ^ m) (t * deriv f t) :=
        (hasSum_mul_pow_shift hdf).congr_fun fun m ↦ by cases m <;> simp
      have hsum := ((hdf.mul_left c).add (h2.mul_left (-(1 + c)))).add (hasSum_mul_pow_shift h2)
      rw [show c * deriv f t + -(1 + c) * (t * deriv f t) + t * (t * deriv f t) =
        (c - (1 + c) * t + t ^ 2) * deriv f t by ring] at hsum
      exact hsum.congr_fun fun m ↦ by simp only [lhsC]; ring
  have hrhs : HasFPowerSeriesAt (fun t ↦ (c * β - (1 - c) * j - β * t) * f t)
      (FormalMultilinearSeries.ofScalars ℝ rhsC) 0 :=
    hasFPowerSeriesAt_ofScalars_of_hasSum fun t ht ↦ by
      have hf_sum := hasSum_scalarMeixnerPoly_gen hβ hc ht j
      have hsum := (hf_sum.mul_left (c * β - (1 - c) * j)).add
        ((hasSum_mul_pow_shift hf_sum).mul_left (-β))
      rw [show (c * β - (1 - c) * j) * f t + -β * (t * f t) =
        (c * β - (1 - c) * j - β * t) * f t by ring] at hsum
      exact hsum.congr_fun fun m ↦ by simp only [rhsC]; split_ifs <;> ring
  have hcoeff := congrArg (fun p ↦ p k fun _ ↦ (1 : ℝ))
    (hlhs.eq_formalMultilinearSeries_of_eventually hrhs hode)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
  have ha1 : ((k + 1 : ℕ) : ℝ) * a (k + 1) =
      ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) * (β + k) * scalarMeixnerPoly (k + 1) j β c := by
    simp only [a, ascPochhammer_succ_eval, Nat.factorial_succ]; push_cast; field_simp
  have hprev : (if 0 < k then ((k - 1 : ℕ) : ℝ) * a (k - 1) + β * a (k - 1) else 0) =
      ((ascPochhammer ℝ k).eval β / (k ! : ℝ)) *
        (if 0 < k then (k : ℝ) * scalarMeixnerPoly (k - 1) j β c else 0) := by
    split_ifs with hk; swap; · simp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [a, ascPochhammer_succ_eval, Nat.factorial_succ]; push_cast; field_simp; ring
  refine (mul_eq_zero.mp (Eq.trans ?_ (sub_eq_zero.mpr hcoeff))).resolve_left
    (div_ne_zero (ascPochhammer_pos k β hβ).ne' (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
  rw [show lhsC k - rhsC k = c * (((k + 1 : ℕ) : ℝ) * a (k + 1)) -
      ((1 + c) * k + (c * β - (1 - c) * j)) * a k +
      (if 0 < k then ((k - 1 : ℕ) : ℝ) * a (k - 1) + β * a (k - 1) else 0) by
    dsimp only [lhsC, rhsC]; split_ifs <;> ring, ha1, hprev]
  dsimp only [a]; ring

private lemma inner_ket_meixnerPhiVec (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (k j : ℕ) :
    ⟪(finiteSupportVec k : lp (fun _ : ℕ ↦ ℂ) 2), meixnerPhiVec β a hβ ha j⟫_ℂ =
      meixnerPhiVec β a hβ ha j k := by rw [coe_finiteSupportVec, lp.inner_single_left]; simp

/-- Transition coefficient identity `M_k(j; β, c) = ⟪|k⟩, |φ_j⟩⟫ h_k^{1/2} w_j^{-1/2}`
(`line 1038`). -/
theorem scalarMeixnerPoly_eq_inner_meixnerPhiVec (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (k j : ℕ) :
    (scalarMeixnerPoly k j β (meixnerC a) : ℂ) =
      ⟪(finiteSupportVec k : lp (fun _ : ℕ ↦ ℂ) 2), meixnerPhiVec β a hβ ha j⟫_ℂ *
        (((meixnerNorm β (meixnerC a) k) ^ (1 / 2 : ℝ) *
          (meixnerWeight β (meixnerC a) j) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  let c := meixnerC a
  rw [inner_ket_meixnerPhiVec, meixnerPhiVec_apply, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  rw [show (scalarMeixnerPoly k j β c * meixnerNorm β c k ^ (-(1 / 2 : ℝ)) *
        meixnerWeight β c j ^ (1 / 2 : ℝ)) * (meixnerNorm β c k ^ (1 / 2 : ℝ) *
        meixnerWeight β c j ^ (-(1 / 2 : ℝ))) = scalarMeixnerPoly k j β c *
        ((meixnerNorm β c k ^ (-(1 / 2 : ℝ)) * meixnerNorm β c k ^ (1 / 2 : ℝ)) *
        (meixnerWeight β c j ^ (1 / 2 : ℝ) * meixnerWeight β c j ^ (-(1 / 2 : ℝ)))) by ring,
    ← Real.rpow_add (meixnerNorm_pos hβ (meixnerC_pos ha) (meixnerC_lt_one a) k),
    ← Real.rpow_add (meixnerWeight_pos hβ (meixnerC_pos ha) j)]; dsimp only [c]; norm_num

/-- Weak eigenvalue relation `⟪P |k⟩, |φ_j⟩⟫ = (β/2 + j) ⟪|k⟩, |φ_j⟩⟫` (`line 1026`). -/
theorem meixnerP_eigenvalue_inner (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (k j : ℕ) :
    ⟪(meixnerP β a (finiteSupportVec k) : lp (fun _ : ℕ ↦ ℂ) 2), meixnerPhiVec β a hβ ha j⟫_ℂ =
      ((β / 2 + j : ℝ) : ℂ) *
        ⟪(finiteSupportVec k : lp (fun _ : ℕ ↦ ℂ) 2), meixnerPhiVec β a hβ ha j⟫_ℂ := by
  let c := meixnerC a; have hc0 : 0 < c := meixnerC_pos ha; have hc1 : c < 1 := meixnerC_lt_one a
  let v : ℕ → ℝ := fun m ↦ scalarMeixnerPoly m j β c * (meixnerNorm β c m) ^ (-(1 / 2 : ℝ)) *
    (meixnerWeight β c j) ^ (1 / 2 : ℝ)
  have hL : ⟪(meixnerP β a (finiteSupportVec k) : lp (fun _ : ℕ ↦ ℂ) 2),
      meixnerPhiVec β a hβ ha j⟫_ℂ = ((-(Real.sinh a / 2 * meixnerRhoPlus β k) * v (k + 1) +
      Real.cosh a * meixnerLambda β k * v k -
      (if 0 < k then Real.sinh a / 2 * meixnerRhoMinus β k * v (k - 1) else 0) : ℝ) : ℂ) := by
    rw [← finiteSupportBasis_apply, meixnerP_basis]; simp only [finiteSupportBasis_apply,
      Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, inner_sub_left, inner_add_left,
      inner_smul_left, inner_ket_meixnerPhiVec, meixnerPhiVec_apply, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.conj_ofReal]
    split_ifs <;> simp only [Submodule.coe_smul, ZeroMemClass.coe_zero, inner_smul_left,
      inner_zero_left, inner_ket_meixnerPhiVec, meixnerPhiVec_apply, ← Complex.ofReal_mul,
      Complex.conj_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_sub, sub_zero] <;> rfl
  rw [hL, inner_ket_meixnerPhiVec, meixnerPhiVec_apply, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  have hscale_succ (m : ℕ) : meixnerRhoPlus β m * (meixnerNorm β c (m + 1)) ^ (-(1 / 2 : ℝ)) =
      (β + m) * √c * (meixnerNorm β c m) ^ (-(1 / 2 : ℝ)) := by
    rw [meixnerNorm_rpow_neg_half hβ hc0 hc1 (m + 1), meixnerNorm_rpow_neg_half hβ hc0 hc1 m,
      show meixnerWeight β c (m + 1) = ((β + m) * c / (m + 1)) * meixnerWeight β c m by
        simp only [meixnerWeight, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
        push_cast; field_simp, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), meixnerRhoPlus, Real.sqrt_mul (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne']
    rw [Real.sq_sqrt (by positivity)]
  have hscale_pred : 0 < k → meixnerRhoMinus β k * (meixnerNorm β c (k - 1)) ^ (-(1 / 2 : ℝ)) =
      (k : ℝ) / √c * (meixnerNorm β c k) ^ (-(1 / 2 : ℝ)) := by
    intro hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    have hs := congrArg (meixnerRhoPlus β m * ·) (hscale_succ m)
    rw [← mul_assoc, ← sq, meixnerRhoPlus_sq hβ.le m] at hs
    rw [Nat.add_sub_cancel, ← meixnerRhoPlus_eq_rhoMinus_succ, div_mul_eq_mul_div]; push_cast
    exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hc0).ne'
      (mul_left_cancel₀ (by positivity : (β + m : ℝ) ≠ 0) (by linarith [hs]))
  have hsinh : Real.sinh a = 2 * √c / (1 - c) := (two_mul_sqrt_meixnerC_div_one_sub ha).symm
  have hcosh : Real.cosh a = (1 + c) / (1 - c) := (one_add_meixnerC_div_one_sub a).symm
  let rf := (meixnerNorm β c k) ^ (-(1 / 2 : ℝ)) * (meixnerWeight β c j) ^ (1 / 2 : ℝ)
  have hp1 : Real.sinh a / 2 * meixnerRhoPlus β k * v (k + 1) =
      (c / (1 - c)) * (β + k) * scalarMeixnerPoly (k + 1) j β c * rf := by
    dsimp only [v, rf]; rw [hsinh]; linear_combination (√c / (1 - c) *
      scalarMeixnerPoly (k + 1) j β c * meixnerWeight β c j ^ (1 / 2 : ℝ)) * hscale_succ k +
      ((β + k) / (1 - c) * scalarMeixnerPoly (k + 1) j β c * rf) * Real.mul_self_sqrt hc0.le
  have hp2 : (if 0 < k then Real.sinh a / 2 * meixnerRhoMinus β k * v (k - 1) else 0) =
      1 / (1 - c) * (if 0 < k then (k : ℝ) * scalarMeixnerPoly (k - 1) j β c else 0) * rf := by
    split_ifs with hk; swap; · simp
    dsimp only [v, rf]; rw [hsinh]; linear_combination (√c / (1 - c) *
      scalarMeixnerPoly (k - 1) j β c * meixnerWeight β c j ^ (1 / 2 : ℝ)) * hscale_pred hk +
      (k / (1 - c) * scalarMeixnerPoly (k - 1) j β c * rf) *
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hc0).ne'
  rw [neg_mul, hp1, hp2, hcosh]; simp only [meixnerLambda]
  rw [← sub_eq_zero, show -((c / (1 - c)) * (β + k) * scalarMeixnerPoly (k + 1) j β c * rf) +
        (1 + c) / (1 - c) * (β / 2 + k) * v k - 1 / (1 - c) * (if 0 < k then (k : ℝ) *
          scalarMeixnerPoly (k - 1) j β c else 0) * rf - (β / 2 + j) * v k =
      -(rf / (1 - c)) * (c * (β + k) * scalarMeixnerPoly (k + 1) j β c - (c * (β + k) + k -
        (1 - c) * j) * scalarMeixnerPoly k j β c + (if 0 < k then (k : ℝ) *
          scalarMeixnerPoly (k - 1) j β c else 0)) by
      dsimp only [v, rf]; field_simp [(sub_pos.mpr hc1).ne']; ring,
    scalarMeixnerPoly_recurrence hβ hc0.ne' k j, mul_zero]

/-- Weak tridiagonal relation for `meixnerH` on `meixnerPhiVec` (`line 1030`). -/
theorem meixnerH_tridiag_meixnerPhiVec_inner (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (k j : ℕ) :
    ⟪(meixnerH β (finiteSupportVec k) : lp (fun _ : ℕ ↦ ℂ) 2), meixnerPhiVec β a hβ ha j⟫_ℂ =
      ⟪(finiteSupportVec k : lp (fun _ : ℕ ↦ ℂ) 2),
        -(Real.sinh a / 2 * meixnerRhoPlus β j : ℂ) • meixnerPhiVec β a hβ ha (j + 1) +
          (Real.cosh a * meixnerLambda β j : ℂ) • meixnerPhiVec β a hβ ha j -
          (if 0 < j then (Real.sinh a / 2 * meixnerRhoMinus β j : ℂ) •
            meixnerPhiVec β a hβ ha (j - 1) else 0)⟫_ℂ := by
  have h1 : ⟪(meixnerH β (finiteSupportVec k) : lp (fun _ : ℕ ↦ ℂ) 2),
      meixnerPhiVec β a hβ ha j⟫_ℂ = ⟪(meixnerP β a (finiteSupportVec j) : lp (fun _ : ℕ ↦ ℂ) 2),
      meixnerPhiVec β a hβ ha k⟫_ℂ := by
    rw [← finiteSupportBasis_apply, meixnerH_basis, Submodule.coe_smul, inner_smul_left,
      finiteSupportBasis_apply, inner_ket_meixnerPhiVec, meixnerPhiVec_symm β a hβ ha j k,
      ← inner_ket_meixnerPhiVec]; simp only [meixnerLambda, Complex.conj_ofReal]
    exact (meixnerP_eigenvalue_inner β a hβ ha j k).symm
  rw [h1, ← finiteSupportBasis_apply j, meixnerP_basis]
  simp only [finiteSupportBasis_apply, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
    inner_sub_right, inner_add_right, inner_smul_right, inner_sub_left, inner_add_left,
    inner_smul_left, inner_ket_meixnerPhiVec, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.conj_ofReal,
    meixnerPhiVec_symm β a hβ ha (j + 1) k, meixnerPhiVec_symm β a hβ ha j k]
  split_ifs <;> simp only [ZeroMemClass.coe_zero, inner_zero_right, inner_zero_left,
    Submodule.coe_smul, inner_smul_right, inner_smul_left, inner_ket_meixnerPhiVec,
    Complex.conj_ofReal, meixnerPhiVec_symm β a hβ ha (j - 1) k, sub_zero]

end SpectralAndTridiagonal

end Papers.arxiv_2510_25948
