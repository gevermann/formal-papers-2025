module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Krawtchouk.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Combinatorics.Krawtchouk.Orthogonality
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Scalar Krawtchouk Polynomials and the $\mathfrak{su}(2)$ Representation

Section 4 (`MVOP_algebrav4.tex`, `lines 658–695`) of Labriet–Morey–Vinet, *Algebraic
interpretation of discrete families of matrix valued orthogonal polynomials* (`arXiv:2510.25948v2`).

- **Main declarations**: `KrawtchoukSpace`, `krawtchoukKet`, `krawtchoukH`, `krawtchoukLPlus`,
  `krawtchoukLMinus`, `krawtchoukP`, `krawtchoukPParam`, `krawtchoukWeight`, `krawtchoukNorm`,
  `scalarKrawtchoukPoly`, `coeff_eq_mul_scalarKrawtchoukPoly`, `scalarKrawtchoukPoly_orthogonality`,
  `scalarKrawtchoukPoly_dual_orthogonality`, `scalarKrawtchoukPoly_threeTerm`, `krawtchoukPhi`,
  `krawtchoukPhiBasis`, `krawtchoukP_phi`, `krawtchoukH_phi`.
- **Source correspondence**: `\label{eq:spectrum-P}` (`lines 674–677`: `krawtchoukP_phi`),
  `line 680` (`krawtchoukH_phi`), `\label{eq:scalar-krawtch-transition-coeff}` (`lines 683–690`:
  `scalarKrawtchoukPoly`, `krawtchoukKet_inner_krawtchoukPhi`), and
  `\label{eq:weight-norm-scalar-krawt}` (`lines 692–695`: `krawtchoukPParam`, `krawtchoukWeight`,
  `krawtchoukNorm`, `krawtchoukNorm_eq_pochhammer`).
- **Source discrepancies**: `lines 674–677` (`m - 2 j` vs `2 j - m`,
  `krawtchoukP_phi_paper_counterexample`) and `line 680` (missing overall minus signs,
  `krawtchoukH_phi_unnegated_counterexample`), both refuted at `m = 1, a = π/2, j = 0`.
-/

@[expose] public section
namespace Papers.arxiv_2510_25948

open Finset Nat
open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### 1. State Space, $\mathfrak{su}(2)$ Generators, and Tridiagonal Operator `P` -/
section Su2Representation

/-- Canonical $(m + 1)$-dimensional complex inner product space for $\mathfrak{su}(2)$. -/
abbrev KrawtchoukSpace (m : ℕ) : Type := EuclideanSpace ℂ (Fin (m + 1))
/-- Canonical orthonormal basis `|k⟩` of `KrawtchoukSpace m`. -/
noncomputable def krawtchoukKet (m : ℕ) :
    OrthonormalBasis (Fin (m + 1)) ℂ (KrawtchoukSpace m) :=
  EuclideanSpace.basisFun (Fin (m + 1)) ℂ
/-- Coordinate form `|k⟩ = EuclideanSpace.single k 1`. -/
theorem krawtchoukKet_apply (m : ℕ) (k : Fin (m + 1)) :
    krawtchoukKet m k = EuclideanSpace.single k 1 := EuclideanSpace.basisFun_apply _ ℂ k
@[simp] theorem krawtchoukKet_inner (m : ℕ) (k : Fin (m + 1)) (v : KrawtchoukSpace m) :
    ⟪krawtchoukKet m k, v⟫_ℂ = v k := EuclideanSpace.basisFun_inner (Fin (m + 1)) ℂ v k
/-- Orthonormality of `krawtchoukKet m`. -/
theorem krawtchoukKet_orthonormal (m : ℕ) : Orthonormal ℂ (krawtchoukKet m) :=
  (krawtchoukKet m).orthonormal
/-- Kronecker-delta inner product `⟪|i⟩, |j⟩⟫ = δ_{i, j}`. -/
theorem krawtchoukKet_inner_ket (m : ℕ) (i j : Fin (m + 1)) :
    ⟪krawtchoukKet m i, krawtchoukKet m j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (krawtchoukKet_orthonormal m) i j
/-- Diagonal eigenvalue `λ_k = 2 k - m` of `H`. -/
def krawtchoukLambda (m k : ℕ) : ℝ := 2 * (k : ℝ) - (m : ℝ)
@[simp] theorem krawtchoukLambda_eq (m k : ℕ) : krawtchoukLambda m k = 2 * (k : ℝ) - m := rfl
/-- Raising coefficient `ρ^+_k = √((k + 1)(m - k))`. -/
noncomputable def krawtchoukRhoPlus (m k : ℕ) : ℝ := Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ)
/-- Lowering coefficient `ρ^-_k = √(k(m + 1 - k))`. -/
noncomputable def krawtchoukRhoMinus (m k : ℕ) : ℝ := Real.sqrt ((k * (m + 1 - k) : ℕ) : ℝ)
/-- Definitional formula for `krawtchoukRhoMinus`. -/
theorem krawtchoukRhoMinus_def (m k : ℕ) :
    krawtchoukRhoMinus m k = Real.sqrt ((k * (m + 1 - k) : ℕ) : ℝ) := rfl
@[simp] theorem krawtchoukRhoMinus_zero (m : ℕ) : krawtchoukRhoMinus m 0 = 0 := by
  simp [krawtchoukRhoMinus]
@[simp] theorem krawtchoukRhoMinus_succ_top (m : ℕ) : krawtchoukRhoMinus m (m + 1) = 0 := by
  simp [krawtchoukRhoMinus]
/-- Symmetry `ρ^+_k = ρ^-_{k+1}`. -/
theorem krawtchoukRhoPlus_eq_rhoMinus_succ (m k : ℕ) :
    krawtchoukRhoPlus m k = krawtchoukRhoMinus m (k + 1) := by
  simp [krawtchoukRhoPlus, krawtchoukRhoMinus, Nat.succ_sub_succ_eq_sub]
/-- Positivity of `krawtchoukRhoPlus` for `k + 1 ≤ m`. -/
theorem krawtchoukRhoPlus_pos {m k : ℕ} (hk : k + 1 ≤ m) : 0 < krawtchoukRhoPlus m k := by
  rw [krawtchoukRhoPlus, Real.sqrt_pos]; exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
/-- Positivity of `krawtchoukRhoMinus` for `1 ≤ k ≤ m`. -/
theorem krawtchoukRhoMinus_pos {m k : ℕ} (hk0 : 0 < k) (hkm : k ≤ m) :
    0 < krawtchoukRhoMinus m k := by
  rw [← Nat.sub_add_cancel hk0, ← krawtchoukRhoPlus_eq_rhoMinus_succ]
  exact krawtchoukRhoPlus_pos (by omega)
/-- Squared value `(ρ^+_k)^2 = (k + 1)(m - k)` for `k ≤ m`. -/
theorem krawtchoukRhoPlus_sq {m k : ℕ} (hk : k ≤ m) :
    krawtchoukRhoPlus m k ^ 2 = ((k : ℝ) + 1) * ((m : ℝ) - k) := by
  rw [krawtchoukRhoPlus, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast [Nat.cast_sub hk]; ring
/-- Squared value `(ρ^-_k)^2 = k(m + 1 - k)` for `k ≤ m + 1`. -/
theorem krawtchoukRhoMinus_sq {m k : ℕ} (hk : k ≤ m + 1) :
    krawtchoukRhoMinus m k ^ 2 = (k : ℝ) * ((m : ℝ) + 1 - k) := by
  rw [krawtchoukRhoMinus, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast [Nat.cast_sub hk]; ring
/-- Diagonal Cartan generator `H |k⟩ = λ_k |k⟩`. -/
noncomputable def krawtchoukH (m : ℕ) : KrawtchoukSpace m →ₗ[ℂ] KrawtchoukSpace m :=
  (krawtchoukKet m).toBasis.constr ℂ fun k ↦ (krawtchoukLambda m k.1 : ℂ) • krawtchoukKet m k
/-- Raising ladder operator `L^+ |k⟩ = ρ^+_k |k + 1⟩`. -/
noncomputable def krawtchoukLPlus (m : ℕ) : KrawtchoukSpace m →ₗ[ℂ] KrawtchoukSpace m :=
  (krawtchoukKet m).toBasis.constr ℂ fun k ↦ if hk : k.1 + 1 ≤ m then
    (krawtchoukRhoPlus m k.1 : ℂ) • krawtchoukKet m ⟨k.1 + 1, by omega⟩ else 0
/-- Lowering ladder operator `L^- |k⟩ = ρ^-_k |k - 1⟩`. -/
noncomputable def krawtchoukLMinus (m : ℕ) : KrawtchoukSpace m →ₗ[ℂ] KrawtchoukSpace m :=
  (krawtchoukKet m).toBasis.constr ℂ fun k ↦ if hk0 : 0 < k.1 then
    (krawtchoukRhoMinus m k.1 : ℂ) • krawtchoukKet m ⟨k.1 - 1, by omega⟩ else 0
@[simp] theorem krawtchoukH_ket (m : ℕ) (k : Fin (m + 1)) :
    krawtchoukH m (krawtchoukKet m k) = (krawtchoukLambda m k.1 : ℂ) • krawtchoukKet m k :=
  (krawtchoukKet m).toBasis.constr_basis ℂ _ k
@[simp] theorem krawtchoukLPlus_ket (m : ℕ) (k : Fin (m + 1)) :
    krawtchoukLPlus m (krawtchoukKet m k) = if hk : k.1 + 1 ≤ m then
      (krawtchoukRhoPlus m k.1 : ℂ) • krawtchoukKet m ⟨k.1 + 1, by omega⟩ else 0 :=
  (krawtchoukKet m).toBasis.constr_basis ℂ _ k
@[simp] theorem krawtchoukLMinus_ket (m : ℕ) (k : Fin (m + 1)) :
    krawtchoukLMinus m (krawtchoukKet m k) = if hk0 : 0 < k.1 then
      (krawtchoukRhoMinus m k.1 : ℂ) • krawtchoukKet m ⟨k.1 - 1, by omega⟩ else 0 :=
  (krawtchoukKet m).toBasis.constr_basis ℂ _ k
/-- `krawtchoukH m` is symmetric on `KrawtchoukSpace m`. -/
theorem krawtchoukH_isSymmetric (m : ℕ) : (krawtchoukH m).IsSymmetric := by
  refine (LinearMap.eq_adjoint_iff _ _).mp ((LinearMap.eq_adjoint_iff_basis
    (krawtchoukKet m).toBasis (krawtchoukKet m).toBasis _ _).mpr fun i j ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, krawtchoukH_ket, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, krawtchoukKet_inner_ket]
  split_ifs with hij; · subst hij; rfl
  · simp
/-- `krawtchoukLMinus m` is the adjoint of `krawtchoukLPlus m`. -/
theorem krawtchoukLPlus_adjoint (m : ℕ) :
    LinearMap.adjoint (krawtchoukLPlus m) = krawtchoukLMinus m := by
  symm; refine (LinearMap.eq_adjoint_iff_basis (krawtchoukKet m).toBasis
    (krawtchoukKet m).toBasis _ _).mpr fun i j ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, krawtchoukLMinus_ket, krawtchoukLPlus_ket]
  split_ifs with hi hj
  · simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, krawtchoukKet_inner_ket,
      Fin.ext_iff]; split_ifs <;> try (exfalso; omega)
    · rw [show j.1 = i.1 - 1 by omega, krawtchoukRhoPlus_eq_rhoMinus_succ,
        Nat.sub_add_cancel hi, mul_comm]
    · simp
  · rw [inner_smul_left, krawtchoukKet_inner_ket]; simp [Fin.ext_iff, show i.1 - 1 ≠ j.1 by omega]
  · rw [inner_smul_right, krawtchoukKet_inner_ket]; simp [Fin.ext_iff, show i.1 ≠ j.1 + 1 by omega]
  · simp
/-- `krawtchoukLPlus m` is the adjoint of `krawtchoukLMinus m`. -/
theorem krawtchoukLMinus_adjoint (m : ℕ) :
    LinearMap.adjoint (krawtchoukLMinus m) = krawtchoukLPlus m := by
  rw [← krawtchoukLPlus_adjoint, LinearMap.adjoint_adjoint]
/-- Lie bracket `[H, L^+] = 2 L^+`. -/
theorem krawtchoukH_comm_LPlus (m : ℕ) :
    krawtchoukH m ∘ₗ krawtchoukLPlus m - krawtchoukLPlus m ∘ₗ krawtchoukH m =
      (2 : ℂ) • krawtchoukLPlus m := by
  refine (krawtchoukKet m).toBasis.ext fun k ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, krawtchoukH_ket, LinearMap.map_smul, krawtchoukLPlus_ket]
  split_ifs with hk
  · rw [LinearMap.map_smul, krawtchoukH_ket, smul_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1; simp only [krawtchoukLambda_eq]; push_cast; ring
  · simp
/-- Lie bracket `[H, L^-] = -2 L^-`. -/
theorem krawtchoukH_comm_LMinus (m : ℕ) :
    krawtchoukH m ∘ₗ krawtchoukLMinus m - krawtchoukLMinus m ∘ₗ krawtchoukH m =
      (-2 : ℂ) • krawtchoukLMinus m := by
  refine (krawtchoukKet m).toBasis.ext fun k ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, krawtchoukH_ket, LinearMap.map_smul, krawtchoukLMinus_ket]
  split_ifs with hk0
  · rw [LinearMap.map_smul, krawtchoukH_ket, smul_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1; simp only [krawtchoukLambda_eq, Nat.cast_sub hk0]; push_cast; ring
  · simp
/-- Lie bracket `[L^+, L^-] = H`. -/
theorem krawtchoukLPlus_comm_LMinus (m : ℕ) :
    krawtchoukLPlus m ∘ₗ krawtchoukLMinus m - krawtchoukLMinus m ∘ₗ krawtchoukLPlus m =
      krawtchoukH m := by
  refine (krawtchoukKet m).toBasis.ext fun k ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.sub_apply, LinearMap.comp_apply,
    krawtchoukH_ket]
  have hpm : krawtchoukLPlus m (krawtchoukLMinus m (krawtchoukKet m k)) =
      (((k.1 : ℝ) * ((m : ℝ) + 1 - k.1) : ℝ) : ℂ) • krawtchoukKet m k := by
    rw [krawtchoukLMinus_ket]; split_ifs with hk0
    · rw [LinearMap.map_smul, krawtchoukLPlus_ket]; split_ifs with hk1
      · rw [smul_smul, show (⟨k.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = k from
          Fin.ext (by dsimp; omega), krawtchoukRhoPlus_eq_rhoMinus_succ, Nat.sub_add_cancel hk0,
          ← Complex.ofReal_mul, ← sq, krawtchoukRhoMinus_sq (by omega : k.1 ≤ m + 1)]
      · exfalso; dsimp at hk1; omega
    · simp [show (k.1 : ℝ) = 0 by exact_mod_cast (by omega : k.1 = 0)]
  have hmp : krawtchoukLMinus m (krawtchoukLPlus m (krawtchoukKet m k)) =
      ((((k.1 : ℝ) + 1) * ((m : ℝ) - k.1) : ℝ) : ℂ) • krawtchoukKet m k := by
    rw [krawtchoukLPlus_ket]; split_ifs with hk
    · rw [LinearMap.map_smul, krawtchoukLMinus_ket]; split_ifs with hk1
      · rw [smul_smul, show (⟨k.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = k from Fin.ext rfl,
          ← krawtchoukRhoPlus_eq_rhoMinus_succ, ← Complex.ofReal_mul, ← sq,
          krawtchoukRhoPlus_sq (by omega : k.1 ≤ m)]
      · exfalso; dsimp at hk1; omega
    · simp [show (m : ℝ) = k.1 by exact_mod_cast (by omega : m = k.1)]
  rw [hpm, hmp, ← sub_smul, ← Complex.ofReal_sub]; congr 2; simp only [krawtchoukLambda_eq]; ring
/-- Tridiagonal symmetric operator `P = cos(a) H + sin(a) (L^+ + L^-)`. -/
noncomputable def krawtchoukP (m : ℕ) (a : ℝ) : KrawtchoukSpace m →ₗ[ℂ] KrawtchoukSpace m :=
  (Real.cos a : ℂ) • krawtchoukH m + (Real.sin a : ℂ) • (krawtchoukLPlus m + krawtchoukLMinus m)
/-- Definitional expansion of `krawtchoukP m a`. -/
theorem krawtchoukP_def (m : ℕ) (a : ℝ) : krawtchoukP m a = (Real.cos a : ℂ) • krawtchoukH m +
    (Real.sin a : ℂ) • (krawtchoukLPlus m + krawtchoukLMinus m) := rfl
/-- `krawtchoukP m a` is symmetric for every `a : ℝ`. -/
theorem krawtchoukP_isSymmetric (m : ℕ) (a : ℝ) : (krawtchoukP m a).IsSymmetric := by
  refine LinearMap.IsSymmetric.add ((krawtchoukH_isSymmetric m).smul (Complex.conj_ofReal _))
    (LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) fun x y ↦ ?_)
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
  rw [← LinearMap.adjoint_inner_right (krawtchoukLPlus m), krawtchoukLPlus_adjoint,
    ← LinearMap.adjoint_inner_right (krawtchoukLMinus m), krawtchoukLMinus_adjoint, add_comm]
/-- Tridiagonal action of `krawtchoukP m a` on `|k⟩`. -/
theorem krawtchoukP_ket (m : ℕ) (a : ℝ) (k : Fin (m + 1)) :
    krawtchoukP m a (krawtchoukKet m k) =
      (if hk : k.1 + 1 ≤ m then
        (Real.sin a * krawtchoukRhoPlus m k.1 : ℂ) • krawtchoukKet m ⟨k.1 + 1, by omega⟩ else 0) +
      (Real.cos a * krawtchoukLambda m k.1 : ℂ) • krawtchoukKet m k +
      (if hk0 : 0 < k.1 then (Real.sin a * krawtchoukRhoMinus m k.1 : ℂ) •
        krawtchoukKet m ⟨k.1 - 1, by omega⟩ else 0) := by
  simp only [krawtchoukP, LinearMap.add_apply, LinearMap.smul_apply, krawtchoukH_ket,
    krawtchoukLPlus_ket, krawtchoukLMinus_ket, smul_add]
  split_ifs <;> simp only [smul_zero, add_zero, zero_add, smul_smul] <;> abel

end Su2Representation

/-! ### 2. Scalar Krawtchouk Polynomials, Weights, Norms, and Orthogonality -/
section ScalarKrawtchouk
open Polynomial (C X derivative)

/-- Krawtchouk weight parameter `p = (1 + cos a) / 2`. -/
noncomputable def krawtchoukPParam (a : ℝ) : ℝ := (1 + Real.cos a) / 2
/-- Definitional formula for `krawtchoukPParam`. -/
theorem krawtchoukPParam_def (a : ℝ) : krawtchoukPParam a = (1 + Real.cos a) / 2 := rfl
/-- Nonnegativity `0 ≤ krawtchoukPParam a`. -/
theorem krawtchoukPParam_nonneg (a : ℝ) : 0 ≤ krawtchoukPParam a := by
  rw [krawtchoukPParam_def]; linarith [Real.neg_one_le_cos a]
/-- Upper bound `krawtchoukPParam a ≤ 1`. -/
theorem krawtchoukPParam_le_one (a : ℝ) : krawtchoukPParam a ≤ 1 := by
  rw [krawtchoukPParam_def]; linarith [Real.cos_le_one a]
/-- Strict positivity `0 < krawtchoukPParam a` for `0 < a < π`. -/
theorem krawtchoukPParam_pos {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi) :
    0 < krawtchoukPParam a := by
  rw [krawtchoukPParam_def]
  linarith [Real.cos_pi ▸ Real.strictAntiOn_cos ⟨ha0.le, haπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ haπ]
/-- Strict upper bound `krawtchoukPParam a < 1` for `0 < a < π`. -/
theorem krawtchoukPParam_lt_one {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi) :
    krawtchoukPParam a < 1 := by
  rw [krawtchoukPParam_def]
  linarith [Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0.le, haπ.le⟩ ha0]
/-- Binomial weight `w_j = C(m, j) p^j (1 - p)^(m - j)`. -/
def krawtchoukWeight (m : ℕ) (p : ℝ) (j : ℕ) : ℝ := (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)
/-- Definitional formula for `krawtchoukWeight`. -/
theorem krawtchoukWeight_def (m : ℕ) (p : ℝ) (j : ℕ) :
    krawtchoukWeight m p j = (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) := rfl
/-- Squared norm `h_k = C(m, k)⁻¹ ((1 - p) / p)^k`. -/
noncomputable def krawtchoukNorm (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (1 / (m.choose k : ℝ)) * ((1 - p) / p) ^ k
/-- Definitional formula for `krawtchoukNorm`. -/
theorem krawtchoukNorm_def (m : ℕ) (p : ℝ) (k : ℕ) :
    krawtchoukNorm m p k = (1 / (m.choose k : ℝ)) * ((1 - p) / p) ^ k := rfl
/-- Positivity of `krawtchoukWeight` for `0 < p < 1` and `j ≤ m`. -/
theorem krawtchoukWeight_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m j : ℕ} (hj : j ≤ m) :
    0 < krawtchoukWeight m p j :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (pow_pos hp0 j))
    (pow_pos (sub_pos.mpr hp1) _)
/-- Nonnegativity of `krawtchoukNorm` for `0 ≤ p ≤ 1`. -/
theorem krawtchoukNorm_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m k : ℕ) :
    0 ≤ krawtchoukNorm m p k :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (pow_nonneg (div_nonneg (sub_nonneg.mpr hp1) hp0) k)
/-- Positivity of `krawtchoukNorm` for `0 < p < 1` and `k ≤ m`. -/
theorem krawtchoukNorm_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m k : ℕ} (hk : k ≤ m) :
    0 < krawtchoukNorm m p k :=
  mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk)))
    (pow_pos (div_pos (sub_pos.mpr hp1) hp0) k)
private lemma ascPochhammer_eval_neg_natCast (n i : ℕ) :
    (ascPochhammer ℝ i).eval (-(n : ℝ)) = (-1 : ℝ) ^ i * (i ! : ℝ) * (n.choose i : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
/-- Equivalence of `krawtchoukNorm` with `(-1)^k k! / (-m)_k ((1-p)/p)^k`. -/
theorem krawtchoukNorm_eq_pochhammer {m k : ℕ} (p : ℝ) (hk : k ≤ m) :
    krawtchoukNorm m p k =
      ((-1 : ℝ) ^ k * (k ! : ℝ) / (ascPochhammer ℝ k).eval (-(m : ℝ))) * ((1 - p) / p) ^ k := by
  rw [krawtchoukNorm_def, ascPochhammer_eval_neg_natCast]; congr 1
  field_simp [pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne']
private lemma krawtchoukWeight_mul_krawtchoukNorm {m k : ℕ} (hk : k ≤ m) {p : ℝ} (hp : p ≠ 0) :
    krawtchoukWeight m p k * krawtchoukNorm m p k = (1 - p) ^ m := by
  rw [krawtchoukWeight_def, krawtchoukNorm_def, div_pow]
  have : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  field_simp; rw [← pow_add, Nat.sub_add_cancel hk]
private lemma choose_succ_mul_real {m k : ℕ} (hk : k ≤ m) :
    (m.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (m.choose k : ℝ) * ((m : ℝ) - k) := by
  have h := congrArg ((↑) : ℕ → ℝ) (Nat.choose_succ_right_eq m k)
  push_cast [Nat.cast_sub hk] at h; exact h
private lemma krawtchoukNorm_succ {m r : ℕ} (hr : r + 1 ≤ m) {p : ℝ} (hp : p ≠ 0) :
    krawtchoukNorm m p (r + 1) * ((m : ℝ) - r) * p =
      krawtchoukNorm m p r * ((r : ℝ) + 1) * (1 - p) := by
  rw [krawtchoukNorm_def, krawtchoukNorm_def, _root_.pow_succ' ((1 - p) / p) r, div_pow]
  have : (m.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have : (m.choose (r + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  field_simp; linear_combination -((1 - p) * (1 - p) ^ r) *
    (choose_succ_mul_real (by omega : r ≤ m))
/-- Scalar Krawtchouk polynomial `K_k(j; p, m) = ₂F₁ (-j, -k; -m; 1/p)`. -/
noncomputable def scalarKrawtchoukPoly (k j : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ₂F₁ (-(j : ℝ)) (-(k : ℝ)) (-(m : ℝ)) (1 / p)
/-- Symmetry `K_k(j; p, m) = K_j(k; p, m)`. -/
theorem scalarKrawtchoukPoly_symm (k j : ℕ) (p : ℝ) (m : ℕ) :
    scalarKrawtchoukPoly k j p m = scalarKrawtchoukPoly j k p m := by
  simp only [scalarKrawtchoukPoly, ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]
/-- Terminating binomial expansion of `scalarKrawtchoukPoly k j p m` for `k ≤ m`. -/
theorem scalarKrawtchoukPoly_eq_sum {k j m : ℕ} (p : ℝ) (hk : k ≤ m) :
    scalarKrawtchoukPoly k j p m = ∑ i ∈ range (k + 1),
      (-1 : ℝ) ^ i * (j.choose i : ℝ) * (k.choose i : ℝ) / ((m.choose i : ℝ) * p ^ i) := by
  rw [scalarKrawtchoukPoly, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    tsum_eq_sum (s := range (k + 1))]
  · refine sum_congr rfl fun i hi ↦ ?_; have hik := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [ascPochhammer_eval_neg_natCast, smul_eq_mul, one_div_pow]
    rw [show (i !⁻¹ : ℝ) * ((-1 : ℝ) ^ i * (i ! : ℝ) * (j.choose i : ℝ)) *
        ((-1 : ℝ) ^ i * (i ! : ℝ) * (k.choose i : ℝ)) *
        ((-1 : ℝ) ^ i * (i ! : ℝ) * (m.choose i : ℝ))⁻¹ =
        (-1 : ℝ) ^ i * (j.choose i : ℝ) * (k.choose i : ℝ) / (m.choose i : ℝ) by
        field_simp [pow_ne_zero i (by norm_num : (-1 : ℝ) ≠ 0), Nat.cast_ne_zero.mpr
          (Nat.factorial_ne_zero i), Nat.cast_ne_zero.mpr (Nat.choose_pos (hik.trans hk)).ne'],
      _root_.div_mul_div_comm, mul_one]
  · intro i hi; rw [ascPochhammer_eval_neg_natCast_of_lt
      (not_le.mp fun h ↦ hi (mem_range.mpr (Nat.lt_succ_of_le h)))]; simp
@[simp] theorem scalarKrawtchoukPoly_zero (j : ℕ) (p : ℝ) (m : ℕ) :
    scalarKrawtchoukPoly 0 j p m = 1 := by simp [scalarKrawtchoukPoly_eq_sum p (Nat.zero_le m)]
/-- Explicit degree-1 evaluation `K_1(j; p, m) = 1 - j / (m * p)` for `1 ≤ m`. -/
theorem scalarKrawtchoukPoly_one {j m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    scalarKrawtchoukPoly 1 j p m = 1 - (j : ℝ) / ((m : ℝ) * p) := by
  rw [scalarKrawtchoukPoly_eq_sum p hm, sum_range_succ, sum_range_one]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, div_one, pow_one,
    Nat.choose_one_right]; ring
private lemma genFun_poly_coeff {j m : ℕ} (hj : j ≤ m) (p : ℝ) (r : ℕ) :
    (Krawtchouk.genFun (1 : Polynomial ℝ) (C (1 - p)) (C p) X j m).coeff r =
      Krawtchouk.coeff (1 : ℝ) (1 - p) p r j m := by
  rw [Krawtchouk.genFun_eq_sum (1 : Polynomial ℝ) (C (1 - p)) (C p) X hj,
    Polynomial.finsetSum_coeff]
  have ht (n : ℕ) : (X ^ n * Krawtchouk.coeff (1 : Polynomial ℝ) (C (1 - p)) (C p) n j m).coeff
      r = if n = r then Krawtchouk.coeff (1 : ℝ) (1 - p) p n j m else 0 := by
    have hm := Krawtchouk.map_coeff (C : ℝ →+* Polynomial ℝ) (1 : ℝ) (1 - p) p n j m
    rw [map_one] at hm; rw [← hm, mul_comm, Polynomial.coeff_C_mul_X_pow]; simp [eq_comm]
  simp_rw [ht, Finset.sum_ite_eq', mem_range]; split_ifs with hr
  exacts [rfl, (Krawtchouk.coeff_eq_zero_of_gt (1 : ℝ) (1 - p) p hj (by omega)).symm]
private lemma coeff_one_add_C_mul_X_pow (p : ℝ) (n r : ℕ) :
    ((1 + C p * X) ^ n).coeff r = (n.choose r : ℝ) * p ^ r := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp_rw [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast, mul_assoc,
    Polynomial.coeff_C_mul, mul_comm (X ^ _), Polynomial.coeff_C_mul_X_pow, mul_ite, mul_zero,
    eq_comm (a := r), Finset.sum_ite_eq', mem_range]
  split_ifs with hr; · ring
  · rw [Nat.choose_eq_zero_of_lt (by simpa [mem_range] using hr), Nat.cast_zero, zero_mul]
/-- Bridge between `PaperLib`'s `Krawtchouk.coeff` and `scalarKrawtchoukPoly`. -/
theorem coeff_eq_mul_scalarKrawtchoukPoly {k j m : ℕ} {p : ℝ}
    (hk : k ≤ m) (hj : j ≤ m) (hp : p ≠ 0) :
    Krawtchouk.coeff (1 : ℝ) (1 - p) p k j m =
      p ^ k * (m.choose k : ℝ) * scalarKrawtchoukPoly k j p m := by
  let f (i : ℕ) : ℝ := (-1 : ℝ) ^ i * (j.choose i : ℝ) * ((m - i).choose (k - i) : ℝ) * p ^ (k - i)
  have hG : Krawtchouk.genFun (1 : Polynomial ℝ) (C (1 - p)) (C p) X j m =
      ∑ i ∈ range (j + 1), C ((-1 : ℝ) ^ i * (j.choose i : ℝ)) * X ^ i *
        (1 + C p * X) ^ (m - i) := by
    rw [Krawtchouk.genFun_def, one_mul, one_mul, show 1 - C (1 - p) * X = -X + (1 + C p * X) by
      rw [map_sub, map_one]; ring, add_pow (-X), mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
    have hij := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show (-X) ^ i = C ((-1 : ℝ) ^ i) * X ^ i by rw [neg_pow, map_pow, map_neg, map_one],
      ← Polynomial.C_eq_natCast, show m - i = (m - j) + (j - i) by omega, pow_add, map_mul]; ring
  have hc := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff k) hG
  rw [genFun_poly_coeff hj p k, Polynomial.finsetSum_coeff] at hc
  have ht (i : ℕ) : (C ((-1 : ℝ) ^ i * (j.choose i : ℝ)) * X ^ i *
      (1 + C p * X) ^ (m - i)).coeff k = if i ≤ k then f i else 0 := by
    rw [mul_comm (C _), mul_assoc, Polynomial.coeff_X_pow_mul']
    split_ifs <;> [rw [Polynomial.coeff_C_mul, coeff_one_add_C_mul_X_pow]; rfl]; dsimp [f]; ring
  have hsub : (∑ i ∈ range (j + 1), if i ≤ k then f i else 0) = ∑ i ∈ range (k + 1), f i := by
    rw [← Finset.sum_filter, show (range (j + 1)).filter (· ≤ k) = range (min j k + 1) from by
      ext; simp only [mem_filter, mem_range]; omega]
    exact Finset.sum_subset (range_mono (Nat.add_le_add_right (min_le_right j k) 1))
      fun i h1 h2 ↦ by simp only [mem_range, not_lt] at h1 h2; simp [f, Nat.choose_eq_zero_of_lt
        (by omega : j < i)]
  simp_rw [ht] at hc; rw [hc, hsub, scalarKrawtchoukPoly_eq_sum p hk, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_; have hik := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have : (m.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hik.trans hk)).ne'
  have : p ^ i ≠ 0 := pow_ne_zero i hp
  have hch : (m.choose k : ℝ) * k.choose i = m.choose i * (m - i).choose (k - i) := by
    exact_mod_cast Nat.choose_mul hik
  rw [show p ^ k = p ^ (k - i) * p ^ i by rw [← pow_add, Nat.sub_add_cancel hik]]
  dsimp [f]; field_simp; linear_combination -(j.choose i : ℝ) * hch
/-- Orthogonality of `scalarKrawtchoukPoly` via `Krawtchouk.binomialInner_coeff`. -/
theorem scalarKrawtchoukPoly_orthogonality {m : ℕ} {p : ℝ} (hp : p ≠ 0) (k l : Fin (m + 1)) :
    (∑ j : Fin (m + 1), krawtchoukWeight m p j.1 *
        scalarKrawtchoukPoly k.1 j.1 p m * scalarKrawtchoukPoly l.1 j.1 p m) =
      if k = l then krawtchoukNorm m p k.1 else 0 := by
  have hch (r : Fin (m + 1)) : (m.choose r.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp r.isLt)).ne'
  have hc (r : Fin (m + 1)) : p ^ r.1 * (m.choose r.1 : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero r.1 hp) (hch r)
  have hinner : Krawtchouk.binomialInner (1 - p) p m
        (fun j ↦ Krawtchouk.coeff (1 : ℝ) (1 - p) p k.1 j.1 m)
        (fun j ↦ Krawtchouk.coeff (1 : ℝ) (1 - p) p l.1 j.1 m) =
      (p ^ k.1 * (m.choose k.1 : ℝ)) * (p ^ l.1 * (m.choose l.1 : ℝ)) *
        ∑ j : Fin (m + 1), krawtchoukWeight m p j.1 *
          scalarKrawtchoukPoly k.1 j.1 p m * scalarKrawtchoukPoly l.1 j.1 p m := by
    rw [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [coeff_eq_mul_scalarKrawtchoukPoly (Nat.lt_succ_iff.mp k.isLt) (Nat.lt_succ_iff.mp j.isLt)
      hp, coeff_eq_mul_scalarKrawtchoukPoly (Nat.lt_succ_iff.mp l.isLt)
      (Nat.lt_succ_iff.mp j.isLt) hp, krawtchoukWeight_def]; ring
  by_cases hkl : k = l
  · subst hkl; have hs := Krawtchouk.binomialInner_coeff_self (1 : ℝ) k (p := 1 - p) (q := p)
      (by ring)
    rw [hinner, Krawtchouk.bernoulliVar_eq] at hs; simp only [↓reduceIte, krawtchoukNorm_def]
    apply mul_left_cancel₀ (mul_ne_zero (hc k) (hc k))
    have := hch k; rw [hs, div_pow, one_pow, one_mul, mul_pow]; field_simp
  · have hne := Krawtchouk.binomialInner_coeff_of_ne (1 : ℝ) hkl (p := 1 - p) (q := p) (by ring)
    rw [hinner] at hne; simp only [hkl, ↓reduceIte]
    exact (_root_.mul_eq_zero.mp hne).resolve_left (mul_ne_zero (hc k) (hc l))
/-- Dual orthogonality of `scalarKrawtchoukPoly` for `0 < p < 1` via `Krawtchouk.orthogInv`. -/
theorem scalarKrawtchoukPoly_dual_orthogonality {m : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (i j : Fin (m + 1)) :
    (∑ k : Fin (m + 1), (krawtchoukNorm m p k.1)⁻¹ *
        scalarKrawtchoukPoly k.1 i.1 p m * scalarKrawtchoukPoly k.1 j.1 p m) =
      if i = j then (krawtchoukWeight m p i.1)⁻¹ else 0 := by
  have h := congr_fun (congr_fun (Krawtchouk.orthogInv_mul_matrix (K := ℝ) (lam := 1)
    (p := 1 - p) (q := p) m (by ring) one_ne_zero (sub_ne_zero.mpr hp1.ne') hp0.ne') i) j
  rw [Krawtchouk.orthogInv_def, Matrix.mul_assoc, Matrix.mul_assoc, Krawtchouk.binomialDiag_def,
    Matrix.diagonal_mul, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply] at h
  have hwi := krawtchoukWeight_pos hp0 hp1 (Nat.lt_succ_iff.mp i.isLt)
  have hmul : (m.choose i.1 : ℝ) * (1 - p) ^ (m - i.1) * p ^ i.1 *
        (∑ k : Fin (m + 1), ((Krawtchouk.matrix 1 (1 - p) p m)ᵀ *
          Krawtchouk.normDiagInv 1 (1 - p) p m) i k * Krawtchouk.matrix 1 (1 - p) p m k j) =
      krawtchoukWeight m p i.1 * ∑ k : Fin (m + 1), (krawtchoukNorm m p k.1)⁻¹ *
        scalarKrawtchoukPoly k.1 i.1 p m * scalarKrawtchoukPoly k.1 j.1 p m := by
    rw [krawtchoukWeight_def, mul_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    have hk := Nat.lt_succ_iff.mp k.isLt
    have : (m.choose k.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    rw [Krawtchouk.normDiagInv_def, Matrix.mul_diagonal, Matrix.transpose_apply,
      Krawtchouk.matrix_apply, Krawtchouk.matrix_apply, Krawtchouk.bernoulliVar_eq,
      coeff_eq_mul_scalarKrawtchoukPoly hk (Nat.lt_succ_iff.mp i.isLt) hp0.ne',
      coeff_eq_mul_scalarKrawtchoukPoly hk (Nat.lt_succ_iff.mp j.isLt) hp0.ne',
      krawtchoukNorm_def, div_pow, one_div, mul_pow]; field_simp
  rw [hmul] at h; split_ifs at h ⊢
  exacts [eq_inv_of_mul_eq_one_right h, (_root_.mul_eq_zero.mp h).resolve_left hwi.ne']

end ScalarKrawtchouk

/-! ### 3. Three-Term Recurrence, Normalized Eigenbasis, Spectrum, and Errata -/
section EigenbasisAndSpectrum
open Polynomial (C X derivative)

private lemma mul_derivative_pow (u : Polynomial ℝ) (n : ℕ) :
    u * derivative (u ^ n) = (n : Polynomial ℝ) * derivative u * u ^ n := by
  cases n with | zero => simp | succ n =>
    rw [Polynomial.derivative_pow]; simp only [Nat.add_sub_cancel, map_add, map_one,
      map_natCast, Nat.cast_add, Nat.cast_one]; ring
private lemma coeff_threeTerm_recurrence {j m : ℕ} (hj : j ≤ m) (p : ℝ) (k : ℕ) :
    ((k + 1 : ℝ) * Krawtchouk.coeff (1 : ℝ) (1 - p) p (k + 1) j m) +
        ((2 * p - 1) * (k : ℝ) - ((m : ℝ) * p - (j : ℝ))) *
          Krawtchouk.coeff (1 : ℝ) (1 - p) p k j m +
        (if 0 < k then p * (1 - p) * ((m : ℝ) - ((k - 1 : ℕ) : ℝ)) *
            Krawtchouk.coeff (1 : ℝ) (1 - p) p (k - 1) j m else 0) = 0 := by
  let u : Polynomial ℝ := 1 + C p * X; let v : Polynomial ℝ := 1 - C (1 - p) * X
  let G := Krawtchouk.genFun (1 : Polynomial ℝ) (C (1 - p)) (C p) X j m
  have hode : (1 + C (2 * p - 1) * X - C (p * (1 - p)) * X ^ 2) * derivative G =
      (C ((m : ℝ) * p - (j : ℝ)) - C ((m : ℝ) * p * (1 - p)) * X) * G := by
    rw [show 1 + C (2 * p - 1) * X - C (p * (1 - p)) * X ^ 2 = u * v by
        simp only [u, v, map_sub, map_mul, map_ofNat, map_one]; ring,
      show C ((m : ℝ) * p - (j : ℝ)) - C ((m : ℝ) * p * (1 - p)) * X = ((m - j : ℕ) :
        Polynomial ℝ) * C p * v - ((j : ℕ) : Polynomial ℝ) * C (1 - p) * u by
        rw [Nat.cast_sub hj]; simp only [u, v, map_sub, map_mul, map_natCast, map_one]; ring,
      show G = u ^ (m - j) * v ^ j by simp only [G, Krawtchouk.genFun_def, one_mul, u, v],
      Polynomial.derivative_mul, show (u * v) * (derivative (u ^ (m - j)) * v ^ j +
        u ^ (m - j) * derivative (v ^ j)) = (u * derivative (u ^ (m - j))) * (v * v ^ j) +
        (v * derivative (v ^ j)) * (u * u ^ (m - j)) by ring,
      mul_derivative_pow, mul_derivative_pow, show derivative u = C p by simp [u],
      show derivative v = -C (1 - p) by simp [v]]; ring
  have hG (r : ℕ) : G.coeff r = Krawtchouk.coeff (1 : ℝ) (1 - p) p r j m := genFun_poly_coeff hj p r
  have hcoef := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff k) hode
  simp only [add_mul, sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_derivative, hG] at hcoef
  rcases k with _ | _ | r
  · simp only [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, Polynomial.coeff_X_pow_mul',
      show ¬ (2 ≤ 0) by omega, ↓reduceIte, sub_zero, Nat.cast_zero, zero_add,
      lt_self_iff_false] at hcoef ⊢; linarith
  · simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hG,
      Polynomial.coeff_X_pow_mul', show ¬ (2 ≤ 1) by omega, ↓reduceIte, mul_zero, sub_zero,
      Nat.zero_lt_succ, Nat.sub_self, Nat.cast_zero] at hcoef ⊢; push_cast at hcoef ⊢; linarith
  · rw [show r + 2 = (r + 1) + 1 from rfl] at hcoef; simp only [Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative, hG, show (r + 1) + 1 = r + 2 from rfl,
      Polynomial.coeff_X_pow_mul, Nat.succ_pos, ↓reduceIte] at hcoef ⊢
    push_cast at hcoef ⊢; linarith
/-- Three-term recurrence for `scalarKrawtchoukPoly` (`k ≤ m, j ≤ m, p ≠ 0`). -/
theorem scalarKrawtchoukPoly_threeTerm {m k j : ℕ} (hk : k ≤ m) (hj : j ≤ m) {p : ℝ}
    (hp : p ≠ 0) :
    p * ((m : ℝ) - k) * scalarKrawtchoukPoly (k + 1) j p m +
        ((2 * p - 1) * (k : ℝ) - ((m : ℝ) * p - (j : ℝ))) * scalarKrawtchoukPoly k j p m +
        (if 0 < k then (1 - p) * (k : ℝ) * scalarKrawtchoukPoly (k - 1) j p m else 0) = 0 := by
  let c := p ^ k * (m.choose k : ℝ)
  have h1 : (k + 1 : ℝ) * Krawtchouk.coeff (1 : ℝ) (1 - p) p (k + 1) j m =
      c * (p * ((m : ℝ) - k) * scalarKrawtchoukPoly (k + 1) j p m) := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [Krawtchouk.coeff_eq_zero_of_gt (1 : ℝ) (1 - p) p hj (Nat.lt_succ_self k)]
    · rw [coeff_eq_mul_scalarKrawtchoukPoly hlt hj hp, _root_.pow_succ' p k]; dsimp [c]
      linear_combination (p ^ k * p * scalarKrawtchoukPoly (k + 1) j p m) * choose_succ_mul_real hk
  have h3 : (if 0 < k then p * (1 - p) * ((m : ℝ) - ((k - 1 : ℕ) : ℝ)) *
        Krawtchouk.coeff (1 : ℝ) (1 - p) p (k - 1) j m else 0) = c *
      (if 0 < k then (1 - p) * (k : ℝ) * scalarKrawtchoukPoly (k - 1) j p m else 0) := by
    split_ifs with hk0
    · have hch := choose_succ_mul_real (by omega : k - 1 ≤ m)
      rw [Nat.sub_add_cancel hk0, Nat.cast_sub hk0, Nat.cast_one, sub_add_cancel] at hch
      dsimp [c]; rw [coeff_eq_mul_scalarKrawtchoukPoly (by omega) hj hp, show p ^ k =
        p * p ^ (k - 1) by conv_lhs => rw [← Nat.sub_add_cancel hk0, _root_.pow_succ' p (k - 1)],
        Nat.cast_sub hk0, Nat.cast_one]
      linear_combination -(p * p ^ (k - 1) * (1 - p) * scalarKrawtchoukPoly (k - 1) j p m) * hch
    · simp
  have hscale := coeff_threeTerm_recurrence hj p k
  rw [h1, coeff_eq_mul_scalarKrawtchoukPoly hk hj hp, h3] at hscale
  exact (_root_.mul_eq_zero.mp (by linear_combination hscale)).resolve_left
    (mul_ne_zero (pow_ne_zero k hp) (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'))
/-- Normalized eigenstate `|φ_j⟩` with components `K_k(j; p, m) h_k^{-1/2} w_j^{1/2}`. -/
noncomputable def krawtchoukPhi (m : ℕ) (a : ℝ) (j : Fin (m + 1)) : KrawtchoukSpace m :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm fun k ↦
    ((scalarKrawtchoukPoly k.1 j.1 (krawtchoukPParam a) m *
      (krawtchoukNorm m (krawtchoukPParam a) k.1) ^ (-(1 / 2 : ℝ)) *
      (krawtchoukWeight m (krawtchoukPParam a) j.1) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
@[simp] theorem krawtchoukPhi_apply (m : ℕ) (a : ℝ) (j k : Fin (m + 1)) :
    krawtchoukPhi m a j k =
      ((scalarKrawtchoukPoly k.1 j.1 (krawtchoukPParam a) m *
        (krawtchoukNorm m (krawtchoukPParam a) k.1) ^ (-(1 / 2 : ℝ)) *
        (krawtchoukWeight m (krawtchoukPParam a) j.1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := rfl
/-- Exact transition overlap `⟪|k⟩, |φ_j⟩⟫ = K_k(j; p, m) h_k^{-1/2} w_j^{1/2}`. -/
theorem krawtchoukKet_inner_krawtchoukPhi (m : ℕ) (a : ℝ) (k j : Fin (m + 1)) :
    ⟪krawtchoukKet m k, krawtchoukPhi m a j⟫_ℂ =
      ((scalarKrawtchoukPoly k.1 j.1 (krawtchoukPParam a) m *
        (krawtchoukNorm m (krawtchoukPParam a) k.1) ^ (-(1 / 2 : ℝ)) *
        (krawtchoukWeight m (krawtchoukPParam a) j.1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [krawtchoukKet_inner, krawtchoukPhi_apply]
/-- Square-root form `⟪|k⟩, |φ_j⟩⟫ = K_k(j; p, m) (√h_k)⁻¹ √w_j`. -/
theorem krawtchoukKet_inner_krawtchoukPhi_sqrt (m : ℕ) (a : ℝ) (k j : Fin (m + 1)) :
    ⟪krawtchoukKet m k, krawtchoukPhi m a j⟫_ℂ =
      ((scalarKrawtchoukPoly k.1 j.1 (krawtchoukPParam a) m *
        (Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) k.1))⁻¹ *
        Real.sqrt (krawtchoukWeight m (krawtchoukPParam a) j.1) : ℝ) : ℂ) := by
  have hn := krawtchoukNorm_nonneg (krawtchoukPParam_nonneg a) (krawtchoukPParam_le_one a) m k.1
  rw [krawtchoukKet_inner_krawtchoukPhi, Real.rpow_neg hn (1 / 2 : ℝ), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
/-- Symmetry `⟪|k⟩, |φ_j⟩⟫ = ⟪|j⟩, |φ_k⟩⟫` for `0 < a < π`. -/
theorem krawtchoukKet_inner_krawtchoukPhi_symm (m : ℕ) (a : ℝ)
    (ha0 : 0 < a) (haπ : a < Real.pi) (k j : Fin (m + 1)) :
    ⟪krawtchoukKet m k, krawtchoukPhi m a j⟫_ℂ = ⟪krawtchoukKet m j, krawtchoukPhi m a k⟫_ℂ := by
  have hp0 := krawtchoukPParam_pos ha0 haπ; have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have h1p : 0 < (1 - krawtchoukPParam a) ^ m := pow_pos (sub_pos.mpr hp1) m
  have hprod (r : Fin (m + 1)) : (krawtchoukNorm m (krawtchoukPParam a) r.1) ^ (-(1 / 2 : ℝ)) =
      (krawtchoukWeight m (krawtchoukPParam a) r.1) ^ (1 / 2 : ℝ) *
        ((1 - krawtchoukPParam a) ^ m) ^ (-(1 / 2 : ℝ)) := by
    have hr := Nat.lt_succ_iff.mp r.isLt
    have hrn := krawtchoukNorm_pos hp0 hp1 hr; have hrw := krawtchoukWeight_pos hp0 hp1 hr
    have hinv : (krawtchoukNorm m (krawtchoukPParam a) r.1)⁻¹ =
        krawtchoukWeight m (krawtchoukPParam a) r.1 * ((1 - krawtchoukPParam a) ^ m)⁻¹ := by
      rw [inv_eq_iff_eq_inv]; field_simp [hrn.ne', h1p.ne']
      linear_combination krawtchoukWeight_mul_krawtchoukNorm hr hp0.ne'
    rw [Real.rpow_neg hrn.le, ← Real.inv_rpow hrn.le, hinv,
      Real.mul_rpow hrw.le (inv_nonneg.mpr h1p.le), Real.inv_rpow h1p.le, ← Real.rpow_neg h1p.le]
  rw [krawtchoukKet_inner_krawtchoukPhi, krawtchoukKet_inner_krawtchoukPhi, hprod k, hprod j,
    scalarKrawtchoukPoly_symm]; congr 1; ring
private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [sq, ← Real.rpow_add hx, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
/-- Orthonormality of `{|φ_j⟩}` for `0 < a < π`. -/
theorem krawtchoukPhi_orthonormal (m : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    Orthonormal ℂ (krawtchoukPhi m a) := by
  rw [orthonormal_iff_ite]; intro i j; let p := krawtchoukPParam a
  have hp0 := krawtchoukPParam_pos ha0 haπ; have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hwi := krawtchoukWeight_pos hp0 hp1 (Nat.lt_succ_iff.mp i.isLt)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hsum : (∑ k : Fin (m + 1), krawtchoukPhi m a j k * star (krawtchoukPhi m a i k)) =
      (((krawtchoukWeight m p i.1) ^ (1 / 2 : ℝ) * (krawtchoukWeight m p j.1) ^ (1 / 2 : ℝ) *
        ∑ k : Fin (m + 1), (krawtchoukNorm m p k.1)⁻¹ *
          scalarKrawtchoukPoly k.1 i.1 p m * scalarKrawtchoukPoly k.1 j.1 p m : ℝ) : ℂ) := by
    rw [mul_sum, Complex.ofReal_sum]; refine sum_congr rfl fun k _ ↦ ?_
    have hn := krawtchoukNorm_pos hp0 hp1 (Nat.lt_succ_iff.mp k.isLt)
    simp only [krawtchoukPhi_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; dsimp [p]; linear_combination (scalarKrawtchoukPoly k.1 i.1 p m *
      scalarKrawtchoukPoly k.1 j.1 p m * (krawtchoukWeight m p i.1) ^ (1 / 2 : ℝ) *
      (krawtchoukWeight m p j.1) ^ (1 / 2 : ℝ)) * rpow_neg_half_sq hn
  change (∑ k : Fin (m + 1), krawtchoukPhi m a j k * star (krawtchoukPhi m a i k)) = _
  rw [hsum, scalarKrawtchoukPoly_dual_orthogonality hp0 hp1 i j]; split_ifs with hij
  · subst hij; rw [← Real.rpow_add hwi, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by ring,
      Real.rpow_one, mul_inv_cancel₀ hwi.ne', Complex.ofReal_one]
  · simp
/-- Normalized eigenbasis `|φ_j⟩` of `KrawtchoukSpace m` for `0 < a < π`. -/
noncomputable def krawtchoukPhiBasis (m : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    Module.Basis (Fin (m + 1)) ℂ (KrawtchoukSpace m) :=
  basisOfOrthonormalOfCardEqFinrank (krawtchoukPhi_orthonormal m a ha0 haπ) (by simp)
@[simp] theorem krawtchoukPhiBasis_apply (m : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (m + 1)) : krawtchoukPhiBasis m a ha0 haπ j = krawtchoukPhi m a j :=
  congr_fun (coe_basisOfOrthonormalOfCardEqFinrank
    (krawtchoukPhi_orthonormal m a ha0 haπ) (by simp)) j
private lemma sin_sq_eq (a : ℝ) :
    Real.sin a ^ 2 = 4 * krawtchoukPParam a * (1 - krawtchoukPParam a) := by
  rw [krawtchoukPParam_def]; linarith [Real.sin_sq_add_cos_sq a]
private lemma rhoPlus_norm_ratio {m k : ℕ} (hk : k + 1 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (haπ : a < Real.pi) :
    Real.sin a * krawtchoukRhoPlus m k *
        (krawtchoukNorm m (krawtchoukPParam a) (k + 1)) ^ (-(1 / 2 : ℝ)) =
      2 * krawtchoukPParam a * ((m : ℝ) - k) *
        (krawtchoukNorm m (krawtchoukPParam a) k) ^ (-(1 / 2 : ℝ)) := by
  have hp0 := krawtchoukPParam_pos ha0 haπ; have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha0 haπ
  have hn0 := krawtchoukNorm_pos hp0 hp1 (by omega : k ≤ m)
  have hn1 := krawtchoukNorm_pos hp0 hp1 hk
  have hrp : 0 ≤ krawtchoukRhoPlus m k := by rw [krawtchoukRhoPlus]; positivity
  have : (0 : ℝ) ≤ (m : ℝ) - k := by have : (k : ℝ) ≤ m := Nat.cast_le.mpr (by omega); linarith
  refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg hsin.le hrp) (Real.rpow_nonneg hn1.le _))
    (by positivity)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, rpow_neg_half_sq hn1, rpow_neg_half_sq hn0,
    sin_sq_eq a, krawtchoukRhoPlus_sq (by omega : k ≤ m)]; field_simp [hn1.ne', hn0.ne']
  linear_combination -(4 * ((m : ℝ) - k)) * krawtchoukNorm_succ hk hp0.ne'
private lemma rhoMinus_norm_ratio {m k : ℕ} (hk0 : 0 < k) (hkm : k ≤ m) {a : ℝ}
    (ha0 : 0 < a) (haπ : a < Real.pi) :
    Real.sin a * krawtchoukRhoMinus m k *
        (krawtchoukNorm m (krawtchoukPParam a) (k - 1)) ^ (-(1 / 2 : ℝ)) =
      2 * (1 - krawtchoukPParam a) * (k : ℝ) *
        (krawtchoukNorm m (krawtchoukPParam a) k) ^ (-(1 / 2 : ℝ)) := by
  have hp0 := krawtchoukPParam_pos ha0 haπ; have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha0 haπ
  have hnk := krawtchoukNorm_pos hp0 hp1 hkm
  have hnk1 := krawtchoukNorm_pos hp0 hp1 (by omega : k - 1 ≤ m)
  have hrm : 0 ≤ krawtchoukRhoMinus m k := by rw [krawtchoukRhoMinus]; positivity
  refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg hsin.le hrm) (Real.rpow_nonneg hnk1.le _))
    (by positivity)).mp ?_
  have hnorm := krawtchoukNorm_succ (by omega : (k - 1) + 1 ≤ m) hp0.ne'
  rw [Nat.sub_add_cancel hk0, Nat.cast_sub hk0, Nat.cast_one] at hnorm
  rw [mul_pow, mul_pow, mul_pow, mul_pow, rpow_neg_half_sq hnk1, rpow_neg_half_sq hnk,
    sin_sq_eq a, krawtchoukRhoMinus_sq (by omega : k ≤ m + 1)]
  field_simp [hnk1.ne', hnk.ne']; linear_combination 4 * hnorm
/-- Repaired spectrum (`lines 674–677`): `P |φ_j⟩ = (m - 2 j) |φ_j⟩` for `0 < a < π`. -/
theorem krawtchoukP_phi (m : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) (j : Fin (m + 1)) :
    krawtchoukP m a (krawtchoukPhi m a j) = ((m : ℂ) - 2 * (j.1 : ℂ)) • krawtchoukPhi m a j := by
  have hp0 := krawtchoukPParam_pos ha0 haπ; ext k; let p := krawtchoukPParam a
  let nk := (krawtchoukNorm m p k.1) ^ (-(1 / 2 : ℝ))
  let wj := (krawtchoukWeight m p j.1) ^ (1 / 2 : ℝ)
  rw [← krawtchoukKet_inner m k, ← krawtchoukKet_inner m k,
    (krawtchoukP_isSymmetric m a (krawtchoukKet m k) (krawtchoukPhi m a j)).symm,
    krawtchoukP_ket m a k, inner_add_left, inner_add_left, inner_smul_right,
    krawtchoukKet_inner_krawtchoukPhi]
  have hs (r : Fin (m + 1)) (x : ℝ) : ⟪(x : ℂ) • krawtchoukKet m r, krawtchoukPhi m a j⟫_ℂ =
      ((x * scalarKrawtchoukPoly r.1 j.1 p m * (krawtchoukNorm m p r.1) ^ (-(1 / 2 : ℝ)) * wj :
        ℝ) : ℂ) := by
    rw [inner_smul_left, Complex.conj_ofReal, krawtchoukKet_inner_krawtchoukPhi,
      ← Complex.ofReal_mul]; congr 1; dsimp [p, wj]; ring
  have hterm (P : Prop) [Decidable P] (x : ℝ) (r : P → Fin (m + 1)) :
      ⟪if h : P then (x : ℂ) • krawtchoukKet m (r h) else 0, krawtchoukPhi m a j⟫_ℂ =
        ((if h : P then x * scalarKrawtchoukPoly (r h).1 j.1 p m *
          (krawtchoukNorm m p (r h).1) ^ (-(1 / 2 : ℝ)) * wj else 0 : ℝ) : ℂ) := by
    split_ifs with h <;> [exact hs (r h) x; simp]
  simp_rw [← Complex.ofReal_mul, hterm, hs]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, ← Complex.ofReal_add]
  refine sub_eq_zero.mp ?_; rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero]
  have h1 : (if hk : k.1 + 1 ≤ m then Real.sin a * krawtchoukRhoPlus m k.1 *
      scalarKrawtchoukPoly (k.1 + 1) j.1 p m *
      (krawtchoukNorm m p (k.1 + 1)) ^ (-(1 / 2 : ℝ)) * wj else 0) =
      2 * p * ((m : ℝ) - k.1) * scalarKrawtchoukPoly (k.1 + 1) j.1 p m * nk * wj := by
    split_ifs with hk
    · linear_combination (scalarKrawtchoukPoly _ j.1 p m * wj) * rhoPlus_norm_ratio hk ha0 haπ
    · simp [show (m : ℝ) = k.1 by exact_mod_cast (by omega : m = k.1)]
  have h3 : (if hk0 : 0 < k.1 then Real.sin a * krawtchoukRhoMinus m k.1 *
      scalarKrawtchoukPoly (k.1 - 1) j.1 p m *
      (krawtchoukNorm m p (k.1 - 1)) ^ (-(1 / 2 : ℝ)) * wj else 0) =
      (if 0 < k.1 then 2 * (1 - p) * (k.1 : ℝ) * scalarKrawtchoukPoly (k.1 - 1) j.1 p m else 0) *
        nk * wj := by
    split_ifs with hk0
    · linear_combination (scalarKrawtchoukPoly _ j.1 p m * wj) *
        rhoMinus_norm_ratio hk0 (Nat.lt_succ_iff.mp k.isLt) ha0 haπ
    · simp
  have hrec := scalarKrawtchoukPoly_threeTerm (Nat.lt_succ_iff.mp k.isLt)
    (Nat.lt_succ_iff.mp j.isLt) hp0.ne'
  rw [h1, h3, show Real.cos a = 2 * p - 1 by simp [p, krawtchoukPParam_def]; ring,
    krawtchoukLambda_eq]; dsimp [p, nk, wj] at hrec ⊢
  split_ifs at hrec ⊢ <;> linear_combination (2 * nk * wj) * hrec
/-- Repaired dual tridiagonal action (`line 680`):
`H |φ_j⟩ = -sin(a) ρ^+_j |φ_{j+1}⟩ - cos(a) λ_j |φ_j⟩ - sin(a) ρ^-_j |φ_{j-1}⟩`. -/
theorem krawtchoukH_phi (m : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) (j : Fin (m + 1)) :
    krawtchoukH m (krawtchoukPhi m a j) =
      -(if hj : j.1 + 1 ≤ m then
        (Real.sin a * krawtchoukRhoPlus m j.1 : ℂ) • krawtchoukPhi m a ⟨j.1 + 1, by omega⟩ else 0) -
      (Real.cos a * krawtchoukLambda m j.1 : ℂ) • krawtchoukPhi m a j -
      (if hj0 : 0 < j.1 then
        (Real.sin a * krawtchoukRhoMinus m j.1 : ℂ) • krawtchoukPhi m a ⟨j.1 - 1, by omega⟩
      else 0) := by
  ext k; rw [← krawtchoukKet_inner m k, ← krawtchoukKet_inner m k]
  have hL : ⟪krawtchoukKet m k, krawtchoukH m (krawtchoukPhi m a j)⟫_ℂ =
      -⟪krawtchoukP m a (krawtchoukKet m j), krawtchoukPhi m a k⟫_ℂ := by
    rw [(krawtchoukH_isSymmetric m _ _).symm, krawtchoukH_ket, inner_smul_left, Complex.conj_ofReal,
      krawtchoukKet_inner_krawtchoukPhi_symm m a ha0 haπ k j,
      show (krawtchoukLambda m k.1 : ℂ) * ⟪krawtchoukKet m j, krawtchoukPhi m a k⟫_ℂ =
        -(((m : ℂ) - 2 * (k.1 : ℂ)) * ⟪krawtchoukKet m j, krawtchoukPhi m a k⟫_ℂ) by
          rw [krawtchoukLambda]; push_cast; ring,
      ← inner_smul_right, ← krawtchoukP_phi m a ha0 haπ k, (krawtchoukP_isSymmetric m a _ _).symm]
  have hs (r : Fin (m + 1)) (c : ℝ) : ⟪(c : ℂ) • krawtchoukKet m r, krawtchoukPhi m a k⟫_ℂ =
      ⟪krawtchoukKet m k, (c : ℂ) • krawtchoukPhi m a r⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_ofReal, inner_smul_right,
      krawtchoukKet_inner_krawtchoukPhi_symm m a ha0 haπ r k]
  have hterm (P : Prop) [Decidable P] (c : ℝ) (r : P → Fin (m + 1)) :
      ⟪if h : P then (c : ℂ) • krawtchoukKet m (r h) else 0, krawtchoukPhi m a k⟫_ℂ =
        ⟪krawtchoukKet m k, if h : P then (c : ℂ) • krawtchoukPhi m a (r h) else 0⟫_ℂ := by
    split_ifs with h <;> [exact hs (r h) c; simp]
  rw [hL, krawtchoukP_ket m a j, inner_add_left, inner_add_left, inner_sub_right, inner_sub_right,
    inner_neg_right]; simp_rw [← Complex.ofReal_mul, hterm, hs]; ring
/-- Counterexample refuting `P |φ_j⟩ = (2 j - m) |φ_j⟩` (`lines 674–677`) at `m = 1, a = π/2,
j = 0`. -/
theorem krawtchoukP_phi_paper_counterexample :
    krawtchoukP 1 (Real.pi / 2) (krawtchoukPhi 1 (Real.pi / 2) 0) ≠
      ((2 * (0 : ℂ) - 1 : ℂ)) • krawtchoukPhi 1 (Real.pi / 2) 0 := by
  have ha0 : (0 : ℝ) < Real.pi / 2 := by positivity
  have haπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  intro heq; have hsub := sub_eq_zero.mpr (heq.symm.trans (krawtchoukP_phi 1 _ ha0 haπ 0))
  rw [← sub_smul] at hsub
  exact (krawtchoukPhi_orthonormal 1 _ ha0 haπ).ne_zero 0 ((smul_eq_zero.mp hsub).resolve_left
    (by norm_num))
/-- Counterexample refuting the unnegated `H |φ_j⟩` formula (`line 680`) at `m = 1, a = π/2,
j = 0`. -/
theorem krawtchoukH_phi_unnegated_counterexample :
    krawtchoukH 1 (krawtchoukPhi 1 (Real.pi / 2) 0) ≠
      (if (0 : Fin 2).1 + 1 ≤ 1 then (Real.sin (Real.pi / 2) * krawtchoukRhoPlus 1 0 : ℂ) •
          krawtchoukPhi 1 (Real.pi / 2) ⟨(0 : Fin 2).1 + 1, by omega⟩ else 0) +
      (Real.cos (Real.pi / 2) * krawtchoukLambda 1 0 : ℂ) • krawtchoukPhi 1 (Real.pi / 2) 0 +
      (if 0 < (0 : Fin 2).1 then (Real.sin (Real.pi / 2) * krawtchoukRhoMinus 1 0 : ℂ) •
          krawtchoukPhi 1 (Real.pi / 2) ⟨(0 : Fin 2).1 - 1, by omega⟩ else 0) := by
  have ha0 : (0 : ℝ) < Real.pi / 2 := by positivity
  have haπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hH := krawtchoukH_phi 1 (Real.pi / 2) ha0 haπ 0
  intro heq; rw [heq] at hH
  simp only [Fin.val_zero, zero_add, le_refl, ↓reduceDIte, ↓reduceIte, lt_self_iff_false,
    Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, Complex.ofReal_zero, zero_smul,
    sub_zero, add_zero, show krawtchoukRhoPlus 1 0 = 1 by simp [krawtchoukRhoPlus],
    Complex.ofReal_one, one_smul] at hH
  have hadd : (2 : ℂ) • krawtchoukPhi 1 (Real.pi / 2) 1 = 0 := by
    rw [two_smul, ← sub_neg_eq_add]; exact sub_eq_zero.mpr hH
  exact (krawtchoukPhi_orthonormal 1 _ ha0 haπ).ne_zero 1 ((smul_eq_zero.mp hadd).resolve_left
    (by norm_num))

end EigenbasisAndSpectrum
end Papers.arxiv_2510_25948
