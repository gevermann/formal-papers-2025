module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, "Stark
   Energy Shifts due to Quantum Gravity in RGUP Algebra", arXiv:2505.12985 (v1),
   https://arxiv.org/abs/2505.12985. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Minkowski RGUP Algebra, Eq. (136) Erratum, Dispersion Branch, and Limits

Section 2.2 (`GS_St.tex:119-172`, `arXiv:2505.12985v1`) under standard Lean axioms: Minkowski
metric `(- + + +)`, canonical 4-vectors in `WeylAlgebra ℂ (Fin 4)`, RGUP commutators with
$O(\gamma^4)$ remainders, `polyRep4` disproof of `-2 * α + α'` in Eq. (136) and `(2 * α + α')`
repair, Stetsko–Tkachuk and Heisenberg/KMM limits, and the mass-shell dispersion branch
(`dispersion_alg_expansion`, `dispersionRoot`).
-/

public section
namespace Papers.arxiv_2505_12985

open Filter Laplacian Topology
open scoped InnerProductSpace Matrix
noncomputable section

section RingCommutators
variable {A : Type*} [Ring A]
private lemma lie_self' (a : A) : ⁅a, a⁆ = 0 := by rw [Ring.lie_def, sub_self]
private lemma lie_skew' (a b : A) : ⁅a, b⁆ = -⁅b, a⁆ := by simp only [Ring.lie_def, neg_sub]
private lemma lie_add_l (a b c : A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel
private lemma lie_add_r (a b c : A) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel
private lemma lie_smul_l [Algebra ℂ A] (r : ℂ) (a b : A) : ⁅r • a, b⁆ = r • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma lie_smul_r [Algebra ℂ A] (r : ℂ) (a b : A) : ⁅a, r • b⁆ = r • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma lie_mul_r (a b c : A) : ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]
private lemma lie_mul_l (a b c : A) : ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel
private lemma lie_sum_r {ι : Type*} (s : Finset ι) (a : A) (f : ι → A) : ⁅a, ∑ k ∈ s, f k⁆ =
    ∑ k ∈ s, ⁅a, f k⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
private lemma lie_sum_l {ι : Type*} (s : Finset ι) (f : ι → A) (a : A) : ⁅∑ k ∈ s, f k, a⁆ =
    ∑ k ∈ s, ⁅f k, a⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
end RingCommutators

/-! ### 1. Minkowski Metric Signature `(- + + +)` -/
/-- Minkowski metric diagonal sign in signature `(- + + +)` (`GS_St.tex:119`). -/
def minkowskiSign (μ : Fin 4) : ℝ := if μ = 0 then -1 else 1
theorem minkowskiSign_def : minkowskiSign = fun μ : Fin 4 ↦ if μ = 0 then (-1 : ℝ) else 1 := by
  funext μ; rw [minkowskiSign]
@[simp] theorem minkowskiSign_apply (μ : Fin 4) :
    minkowskiSign μ = if μ = 0 then -1 else 1 := by rw [minkowskiSign]
/-- Spatial components of `minkowskiSign` equal `1`. -/
theorem minkowskiSign_succ (i : Fin 3) : minkowskiSign i.succ = 1 := by simp [Fin.succ_ne_zero]
/-- Minkowski bilinear form of signature `(- + + +)` on `Fin 4 → R`. -/
def minkowskiMetric (R : Type*) [CommRing R] : LinearMap.BilinForm R (Fin 4 → R) :=
  Matrix.toBilin' (Matrix.diagonal fun μ : Fin 4 ↦ if μ = 0 then (-1 : R) else 1)
theorem minkowskiMetric_def (R : Type*) [CommRing R] : minkowskiMetric R = Matrix.toBilin'
    (Matrix.diagonal fun μ : Fin 4 ↦ if μ = 0 then (-1 : R) else 1) := by rw [minkowskiMetric]
@[simp] theorem minkowskiMetric_apply (R : Type*) [CommRing R] (u v : Fin 4 → R) :
    minkowskiMetric R u v = ∑ μ : Fin 4, (if μ = 0 then (-1 : R) else 1) * (u μ * v μ) := by
  rw [minkowskiMetric_def, Matrix.toBilin'_apply]
  exact Finset.sum_congr rfl fun μ _ ↦ by simp [Matrix.diagonal_apply, mul_left_comm]
/-- Matrix representation of `minkowskiMetric R`. -/
theorem minkowskiMetric_toMatrix' (R : Type*) [CommRing R] : LinearMap.BilinForm.toMatrix'
    (minkowskiMetric R) = Matrix.diagonal (fun μ : Fin 4 ↦ if μ = 0 then (-1 : R) else 1) := by
  rw [minkowskiMetric_def, LinearMap.BilinForm.toMatrix'_toBilin']
/-- Explicit `R`-linear equivalence separating temporal from spatial coordinates. -/
def fin4EquivPair (R : Type*) [CommRing R] : (Fin 4 → R) ≃ₗ[R] R × (Fin 3 → R) where
  toFun v := (v 0, fun i ↦ v i.succ); invFun p := Fin.cons p.1 p.2
  left_inv v := by ext μ; fin_cases μ <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
theorem fin4EquivPair_def (R : Type*) [CommRing R] : (fin4EquivPair R : (Fin 4 → R) →
    R × (Fin 3 → R)) = fun v ↦ (v 0, fun i ↦ v i.succ) := by funext v; rw [fin4EquivPair]; rfl
@[simp] theorem fin4EquivPair_apply (R : Type*) [CommRing R] (v : Fin 4 → R) :
    fin4EquivPair R v = (v 0, fun i ↦ v i.succ) := by rw [fin4EquivPair]; rfl
@[simp] theorem fin4EquivPair_symm_apply (R : Type*) [CommRing R] (p : R × (Fin 3 → R)) :
    (fin4EquivPair R).symm p = Fin.cons p.1 p.2 := by rw [fin4EquivPair]; rfl
/-- Pullback identification of `minkowskiMetric ℝ` with `TauCeti.lorentzForm` (`(- + + +)`). -/
theorem minkowskiMetric_apply_eq_tauCeti_lorentzForm (u v : Fin 4 → ℝ) :
    minkowskiMetric ℝ u v =
      TauCeti.lorentzForm (u 0, WithLp.toLp 2 fun i : Fin 3 ↦ u i.succ)
        (v 0, WithLp.toLp 2 fun i : Fin 3 ↦ v i.succ) := by
  rw [minkowskiMetric_apply, TauCeti.lorentzForm_apply, PiLp.inner_apply,
    Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Fin.isValue, ↓reduceIte, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl, RCLike.inner_apply, conj_trivial]; norm_num; ring
/-- Symmetry of `minkowskiMetric R`. -/
theorem isSymm_minkowskiMetric (R : Type*) [CommRing R] : (minkowskiMetric R).IsSymm :=
  ⟨fun u v ↦ by simp only [minkowskiMetric_apply, mul_comm (u _) (v _)]⟩
/-- Left separation of `minkowskiMetric R`. -/
theorem separatingLeft_minkowskiMetric (R : Type*) [CommRing R] :
    (minkowskiMetric R).SeparatingLeft := fun u hu ↦ funext fun μ ↦ by
  have h := hu (Pi.single μ 1)
  rw [minkowskiMetric_apply, Finset.sum_eq_single μ
    (fun ν _ hν ↦ by simp [Pi.single_eq_of_ne hν]) (fun hmem ↦ absurd (Finset.mem_univ μ) hmem),
    Pi.single_eq_same, mul_one] at h
  split_ifs at h with h0 <;> simpa using h
/-- Nondegeneracy of `minkowskiMetric R`. -/
theorem nondegenerate_minkowskiMetric (R : Type*) [CommRing R] :
    (minkowskiMetric R).Nondegenerate := ⟨separatingLeft_minkowskiMetric R, fun u hu ↦
  separatingLeft_minkowskiMetric R u fun v ↦ (isSymm_minkowskiMetric R).eq v u ▸ hu v⟩

/-! ### 2. Canonical Relativistic 4-Vector Operators -/
/-- Standard contravariant 4-position operator $x_0^\mu$ (`GS_St.tex:127`). -/
def stdFourPosOp (μ : Fin 4) : WeylAlgebra ℂ (Fin 4) := WeylAlgebra.X ℂ μ
theorem stdFourPosOp_def : stdFourPosOp = fun μ ↦ WeylAlgebra.X ℂ μ := by
  funext μ; rw [stdFourPosOp]
@[simp] theorem stdFourPosOp_apply (μ : Fin 4) :
    stdFourPosOp μ = WeylAlgebra.X ℂ μ := by rw [stdFourPosOp]
/-- Standard contravariant 4-momentum operator $p_0^\mu$ (`GS_St.tex:127`). -/
def stdFourMomOp (ħ : ℂ) (μ : Fin 4) : WeylAlgebra ℂ (Fin 4) :=
  (-Complex.I * ħ * (minkowskiSign μ : ℂ)) • WeylAlgebra.D ℂ μ
theorem stdFourMomOp_def (ħ : ℂ) : stdFourMomOp ħ = fun μ ↦
    (-Complex.I * ħ * (minkowskiSign μ : ℂ)) • WeylAlgebra.D ℂ μ := by funext μ; rw [stdFourMomOp]
@[simp] theorem stdFourMomOp_apply (ħ : ℂ) (μ : Fin 4) : stdFourMomOp ħ μ =
    (-Complex.I * ħ * (minkowskiSign μ : ℂ)) • WeylAlgebra.D ℂ μ := by rw [stdFourMomOp]
/-- Standard Minkowski squared momentum $p_0^\rho p_{0\rho}$. -/
def stdFourMomSq (ħ : ℂ) : WeylAlgebra ℂ (Fin 4) :=
  ∑ ρ : Fin 4, (minkowskiSign ρ : ℂ) • (stdFourMomOp ħ ρ ^ 2)
theorem stdFourMomSq_def : stdFourMomSq = fun ħ : ℂ ↦
    ∑ ρ : Fin 4, (minkowskiSign ρ : ℂ) • (stdFourMomOp ħ ρ ^ 2) := by funext ħ; rw [stdFourMomSq]
@[simp] theorem stdFourMomSq_apply (ħ : ℂ) : stdFourMomSq ħ =
    ∑ ρ : Fin 4, (minkowskiSign ρ : ℂ) • (stdFourMomOp ħ ρ ^ 2) := by rw [stdFourMomSq]
/-- Standard covariant 4-position operator $x_{0\mu} = \eta_{\mu\nu} x_0^\nu$. -/
def stdFourPosOpCov (μ : Fin 4) : WeylAlgebra ℂ (Fin 4) := (minkowskiSign μ : ℂ) • stdFourPosOp μ
theorem stdFourPosOpCov_def : stdFourPosOpCov =
    fun μ ↦ (minkowskiSign μ : ℂ) • stdFourPosOp μ := by funext μ; rw [stdFourPosOpCov]
@[simp] theorem stdFourPosOpCov_apply (μ : Fin 4) :
    stdFourPosOpCov μ = (minkowskiSign μ : ℂ) • stdFourPosOp μ := by rw [stdFourPosOpCov]
/-- Standard contravariant 4-position operators pairwise commute. -/
theorem stdFourPosOp_comm (μ ν : Fin 4) : ⁅stdFourPosOp μ, stdFourPosOp ν⁆ = 0 := by
  rw [Ring.lie_def, stdFourPosOp_apply, stdFourPosOp_apply, WeylAlgebra.X_mul_X, sub_self]
/-- Standard contravariant 4-momentum operators pairwise commute. -/
theorem stdFourMomOp_comm (ħ : ℂ) (μ ν : Fin 4) : ⁅stdFourMomOp ħ μ, stdFourMomOp ħ ν⁆ = 0 := by
  rw [Ring.lie_def, stdFourMomOp_apply, stdFourMomOp_apply, smul_mul_smul_comm,
    smul_mul_smul_comm, WeylAlgebra.D_mul_D ν μ, mul_comm (-Complex.I * ħ * _), sub_self]
private lemma stdFourMomOp_mul_comm (ħ : ℂ) (μ ν : Fin 4) : stdFourMomOp ħ μ * stdFourMomOp ħ ν =
    stdFourMomOp ħ ν * stdFourMomOp ħ μ := by
  have h := stdFourMomOp_comm ħ μ ν; rwa [Ring.lie_def, sub_eq_zero] at h
/-- Standard 4-momentum components commute with `stdFourMomSq ħ`. -/
theorem stdFourMomOp_stdFourMomSq_comm (ħ : ℂ) (μ : Fin 4) :
    ⁅stdFourMomOp ħ μ, stdFourMomSq ħ⁆ = 0 := by
  rw [stdFourMomSq_apply, lie_sum_r]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [lie_smul_r, sq, lie_mul_r, stdFourMomOp_comm ħ μ ρ, zero_mul, mul_zero, add_zero, smul_zero]
private lemma stdFourMomOp_mul_stdFourMomSq (ħ : ℂ) (μ : Fin 4) :
    stdFourMomOp ħ μ * stdFourMomSq ħ = stdFourMomSq ħ * stdFourMomOp ħ μ := by
  have h := stdFourMomOp_stdFourMomSq_comm ħ μ; rwa [Ring.lie_def, sub_eq_zero] at h
/-- Relativistic canonical commutation relation $[x_0^\mu, p_0^\nu] = i\hbar \eta^{\mu\nu}$
(`GS_St.tex:127`). -/
theorem stdFourPosOp_stdFourMomOp_comm (ħ : ℂ) (μ ν : Fin 4) :
    ⁅stdFourPosOp μ, stdFourMomOp ħ ν⁆ = if μ = ν then
      (Complex.I * ħ * (minkowskiSign μ : ℂ)) • (1 : WeylAlgebra ℂ (Fin 4)) else 0 := by
  rw [Ring.lie_def, stdFourPosOp_apply, stdFourMomOp_apply, mul_smul_comm, smul_mul_assoc,
    ← smul_sub]
  rcases eq_or_ne μ ν with rfl | hμν
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), WeylAlgebra.D_mul_X_self, sub_add_cancel_left,
      smul_neg, ← neg_smul]; congr 1; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hμν),
      WeylAlgebra.D_mul_X_of_ne (k := ℂ) hμν.symm, sub_self, smul_zero]
/-- Metric-form canonical commutation relation via `minkowskiMetric`. -/
theorem stdFourPosOp_stdFourMomOp_comm_metric (ħ : ℂ) (μ ν : Fin 4) :
    ⁅stdFourPosOp μ, stdFourMomOp ħ ν⁆ = (Complex.I * ħ *
      minkowskiMetric ℂ (Pi.single μ 1) (Pi.single ν 1)) • (1 : WeylAlgebra ℂ (Fin 4)) := by
  rw [stdFourPosOp_stdFourMomOp_comm, minkowskiMetric_def, Matrix.toBilin'_single,
    Matrix.diagonal_apply]
  rcases eq_or_ne μ ν with rfl | hμν <;> [fin_cases μ <;> simp [minkowskiSign_apply]; simp [hμν]]
/-- Covariant canonical commutator $[x_{0\rho}, p_0^\nu] = i\hbar \delta_\rho^\nu$. -/
theorem stdFourPosOpCov_stdFourMomOp_comm (ħ : ℂ) (ρ ν : Fin 4) : ⁅stdFourPosOpCov ρ,
    stdFourMomOp ħ ν⁆ = if ρ = ν then (Complex.I * ħ) • (1 : WeylAlgebra ℂ (Fin 4)) else 0 := by
  rw [stdFourPosOpCov_apply, lie_smul_l, stdFourPosOp_stdFourMomOp_comm]
  rcases eq_or_ne ρ ν with rfl | hρν
  · simp only [↓reduceIte, smul_smul]; congr 1; fin_cases ρ <;> simp [minkowskiSign_apply]
  · simp [hρν]
/-- Standard 4-position commutator with squared 4-momentum: $[x_0^\mu, p_0^2] = 2i\hbar p_0^\mu$. -/
theorem stdFourPosOp_stdFourMomSq_comm (ħ : ℂ) (μ : Fin 4) :
    ⁅stdFourPosOp μ, stdFourMomSq ħ⁆ = (2 * Complex.I * ħ) • stdFourMomOp ħ μ := by
  rw [stdFourMomSq_apply, lie_sum_r, Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ)]
  · rw [lie_smul_r, sq, lie_mul_r, stdFourPosOp_stdFourMomOp_comm, ite_eq_left_iff.mpr
      (fun h ↦ absurd rfl h), smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← smul_add,
      smul_smul, show (minkowskiSign μ : ℂ) * (Complex.I * ħ * (minkowskiSign μ : ℂ)) =
        Complex.I * ħ by fin_cases μ <;> simp [minkowskiSign_apply]]; module
  · intro ρ _ hρμ; rw [lie_smul_r, sq, lie_mul_r, stdFourPosOp_stdFourMomOp_comm,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hρμ.symm), zero_mul, mul_zero, add_zero, smul_zero]

/-! ### 3. General 4-Parameter RGUP Representation and Eq. (136) Erratum -/
private def lorentzVirialSum (ħ : ℂ) : WeylAlgebra ℂ (Fin 4) :=
  ∑ ρ : Fin 4, stdFourMomOp ħ ρ * stdFourPosOpCov ρ
private lemma lorentzVirialSum_comm_stdFourMomOp (ħ : ℂ) (ν : Fin 4) :
    ⁅lorentzVirialSum ħ, stdFourMomOp ħ ν⁆ = (Complex.I * ħ) • stdFourMomOp ħ ν := by
  rw [lorentzVirialSum, lie_sum_l, Finset.sum_eq_single_of_mem ν (Finset.mem_univ ν)]
  · rw [lie_mul_l, stdFourMomOp_comm, zero_mul, add_zero, stdFourPosOpCov_stdFourMomOp_comm,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_smul_comm, mul_one]
  · intro ρ _ hρν; rw [lie_mul_l, stdFourMomOp_comm, zero_mul, add_zero,
      stdFourPosOpCov_stdFourMomOp_comm, ite_eq_right_iff.mpr (fun h ↦ absurd h hρν), mul_zero]
private lemma lorentzVirialSum_comm_stdFourPosOp (ħ : ℂ) (ν : Fin 4) :
    ⁅lorentzVirialSum ħ, stdFourPosOp ν⁆ = -(Complex.I * ħ) • stdFourPosOp ν := by
  rw [lorentzVirialSum, lie_sum_l, Finset.sum_eq_single_of_mem ν (Finset.mem_univ ν)]
  · rw [lie_mul_l, stdFourPosOpCov_apply, lie_smul_l, stdFourPosOp_comm, smul_zero, mul_zero,
      zero_add, lie_skew', stdFourPosOp_stdFourMomOp_comm, ite_eq_left_iff.mpr
        (fun h ↦ absurd rfl h), neg_mul, smul_mul_assoc, one_mul, smul_smul, neg_smul]
    congr 1; fin_cases ν <;> simp [minkowskiSign_apply]
  · intro ρ _ hρν; rw [lie_mul_l, stdFourPosOpCov_apply, lie_smul_l, stdFourPosOp_comm,
      smul_zero, mul_zero, zero_add, lie_skew', stdFourPosOp_stdFourMomOp_comm]; simp [hρν.symm]
private lemma lorentzVirialSum_comm_stdFourMomSq (ħ : ℂ) :
    ⁅lorentzVirialSum ħ, stdFourMomSq ħ⁆ = (2 * Complex.I * ħ) • stdFourMomSq ħ := by
  rw [stdFourMomSq_apply, lie_sum_r, Finset.smul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [lie_smul_r, sq, lie_mul_r, lorentzVirialSum_comm_stdFourMomOp, smul_mul_assoc,
    mul_smul_comm, ← sq]; module
/-- General 4-parameter RGUP position operator (`GS_St.tex:131`). -/
def rgupFourPosOp (ħ γ α α' ξ : ℂ) (μ : Fin 4) : WeylAlgebra ℂ (Fin 4) :=
  stdFourPosOp μ - (α * γ ^ 2) • (stdFourMomSq ħ * stdFourPosOp μ) +
    (α' * γ ^ 2) • (stdFourMomOp ħ μ * ∑ ρ : Fin 4, stdFourMomOp ħ ρ * stdFourPosOpCov ρ) +
    (ξ * ħ * γ ^ 2) • stdFourMomOp ħ μ
theorem rgupFourPosOp_def (ħ γ α α' ξ : ℂ) : rgupFourPosOp ħ γ α α' ξ = fun μ ↦ stdFourPosOp μ -
    (α * γ ^ 2) • (stdFourMomSq ħ * stdFourPosOp μ) + (α' * γ ^ 2) • (stdFourMomOp ħ μ *
      ∑ ρ : Fin 4, stdFourMomOp ħ ρ * stdFourPosOpCov ρ) + (ξ * ħ * γ ^ 2) • stdFourMomOp ħ μ :=
  by funext μ; rw [rgupFourPosOp]
@[simp] theorem rgupFourPosOp_apply (ħ γ α α' ξ : ℂ) (μ : Fin 4) : rgupFourPosOp ħ γ α α' ξ μ =
    stdFourPosOp μ - (α * γ ^ 2) • (stdFourMomSq ħ * stdFourPosOp μ) + (α' * γ ^ 2) •
      (stdFourMomOp ħ μ * ∑ ρ : Fin 4, stdFourMomOp ħ ρ * stdFourPosOpCov ρ) +
    (ξ * ħ * γ ^ 2) • stdFourMomOp ħ μ := by rw [rgupFourPosOp]
/-- General RGUP momentum operator (`GS_St.tex:132`). -/
def rgupFourMomOp (ħ γ ε : ℂ) (μ : Fin 4) : WeylAlgebra ℂ (Fin 4) :=
  stdFourMomOp ħ μ * (1 + (ε * γ ^ 2) • stdFourMomSq ħ)
theorem rgupFourMomOp_def (ħ γ ε : ℂ) : rgupFourMomOp ħ γ ε = fun μ ↦
    stdFourMomOp ħ μ * (1 + (ε * γ ^ 2) • stdFourMomSq ħ) := by funext μ; rw [rgupFourMomOp]
@[simp] theorem rgupFourMomOp_apply (ħ γ ε : ℂ) (μ : Fin 4) : rgupFourMomOp ħ γ ε μ =
    stdFourMomOp ħ μ * (1 + (ε * γ ^ 2) • stdFourMomSq ħ) := by rw [rgupFourMomOp]
/-- Squared RGUP physical 4-momentum operator $p^\rho p_\rho$. -/
def rgupFourMomSq (ħ γ ε : ℂ) : WeylAlgebra ℂ (Fin 4) :=
  ∑ ρ : Fin 4, (minkowskiSign ρ : ℂ) • (rgupFourMomOp ħ γ ε ρ ^ 2)
theorem rgupFourMomSq_def : rgupFourMomSq = fun ħ γ ε : ℂ ↦ ∑ ρ : Fin 4,
    (minkowskiSign ρ : ℂ) • (rgupFourMomOp ħ γ ε ρ ^ 2) := by funext ħ γ ε; rw [rgupFourMomSq]
@[simp] theorem rgupFourMomSq_apply (ħ γ ε : ℂ) : rgupFourMomSq ħ γ ε =
    ∑ ρ : Fin 4, (minkowskiSign ρ : ℂ) • (rgupFourMomOp ħ γ ε ρ ^ 2) := by rw [rgupFourMomSq]
private def rgupPosShift (ħ α α' ξ : ℂ) (μ : Fin 4) : WeylAlgebra ℂ (Fin 4) :=
  -α • (stdFourMomSq ħ * stdFourPosOp μ) + α' • (stdFourMomOp ħ μ * lorentzVirialSum ħ) +
    (ξ * ħ) • stdFourMomOp ħ μ
private lemma rgupFourPosOp_eq_shift (ħ γ α α' ξ : ℂ) (μ : Fin 4) :
    rgupFourPosOp ħ γ α α' ξ μ = stdFourPosOp μ + γ ^ 2 • rgupPosShift ħ α α' ξ μ := by
  rw [rgupFourPosOp_apply, rgupPosShift, lorentzVirialSum]; module
private lemma rgupFourMomOp_mul (ħ γ ε : ℂ) (μ ν : Fin 4) :
    rgupFourMomOp ħ γ ε μ * rgupFourMomOp ħ γ ε ν =
      stdFourMomOp ħ μ * stdFourMomOp ħ ν * (1 + (ε * γ ^ 2) • stdFourMomSq ħ) ^ 2 := by
  have h1 : (1 + (ε * γ ^ 2) • stdFourMomSq ħ) * stdFourMomOp ħ ν = stdFourMomOp ħ ν *
      (1 + (ε * γ ^ 2) • stdFourMomSq ħ) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      stdFourMomOp_mul_stdFourMomSq]
  rw [rgupFourMomOp_apply, rgupFourMomOp_apply, mul_assoc, ← mul_assoc (1 + _), h1, mul_assoc,
    ← mul_assoc (stdFourMomOp ħ μ), ← sq]
/-- Factorization of `rgupFourMomSq` in terms of `stdFourMomSq`. -/
theorem rgupFourMomSq_eq (ħ γ ε : ℂ) :
    rgupFourMomSq ħ γ ε = stdFourMomSq ħ * (1 + (ε * γ ^ 2) • stdFourMomSq ħ) ^ 2 := by
  rw [rgupFourMomSq_apply, show (∑ ρ : Fin 4, (minkowskiSign ρ : ℂ) • (rgupFourMomOp ħ γ ε ρ ^ 2))
    = ∑ ρ : Fin 4, ((minkowskiSign ρ : ℂ) • (stdFourMomOp ħ ρ ^ 2)) *
      (1 + (ε * γ ^ 2) • stdFourMomSq ħ) ^ 2 from Finset.sum_congr rfl fun ρ _ ↦ by
        rw [sq, sq, rgupFourMomOp_mul, smul_mul_assoc], ← Finset.sum_mul, ← stdFourMomSq_apply]
/-- Deformed RGUP 4-momentum operators pairwise commute. -/
theorem rgupFourMomOp_comm (ħ γ ε : ℂ) (μ ν : Fin 4) :
    ⁅rgupFourMomOp ħ γ ε μ, rgupFourMomOp ħ γ ε ν⁆ = 0 := by
  rw [Ring.lie_def, rgupFourMomOp_mul, rgupFourMomOp_mul, stdFourMomOp_mul_comm ħ μ ν, sub_self]
private lemma lie_stdPos_momSqMul (ħ : ℂ) (μ ν : Fin 4) :
    ⁅stdFourPosOp μ, stdFourMomOp ħ ν * stdFourMomSq ħ⁆ =
      (if μ = ν then (Complex.I * ħ * (minkowskiSign μ : ℂ)) • stdFourMomSq ħ else 0) +
        (2 * Complex.I * ħ) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν) := by
  rw [lie_mul_r, stdFourPosOp_stdFourMomOp_comm, stdFourPosOp_stdFourMomSq_comm,
    mul_smul_comm, stdFourMomOp_mul_comm ħ ν μ]; rcases eq_or_ne μ ν with rfl | hμν <;> simp
private lemma lie_rgupShift_stdMom (ħ α α' ξ : ℂ) (μ ν : Fin 4) :
    ⁅rgupPosShift ħ α α' ξ μ, stdFourMomOp ħ ν⁆ = (Complex.I * ħ) •
      ((if μ = ν then (-α * (minkowskiSign μ : ℂ)) • stdFourMomSq ħ else 0) +
        α' • (stdFourMomOp ħ μ * stdFourMomOp ħ ν)) := by
  rw [rgupPosShift]; simp only [lie_add_l, lie_smul_l, lie_mul_l, lie_skew' (stdFourMomSq ħ),
    stdFourMomOp_stdFourMomSq_comm, stdFourMomOp_comm ħ μ ν, stdFourPosOp_stdFourMomOp_comm,
    lorentzVirialSum_comm_stdFourMomOp]
  rcases eq_or_ne μ ν with rfl | hμν <;> [simp; simp [hμν]] <;> module
private lemma lie_rgupShift_momSqMul (ħ α α' ξ : ℂ) (μ ν : Fin 4) :
    ⁅rgupPosShift ħ α α' ξ μ, stdFourMomOp ħ ν * stdFourMomSq ħ⁆ = (Complex.I * ħ) •
      ((if μ = ν then (-α * (minkowskiSign μ : ℂ)) • stdFourMomSq ħ ^ 2 else 0) +
        (3 * α' - 2 * α) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν * stdFourMomSq ħ)) := by
  have hP : ⁅rgupPosShift ħ α α' ξ μ, stdFourMomSq ħ⁆ =
      (2 * (α' - α) * Complex.I * ħ) • (stdFourMomOp ħ μ * stdFourMomSq ħ) := by
    simp only [rgupPosShift, lie_add_l, lie_smul_l, lie_mul_l, lie_self',
      stdFourPosOp_stdFourMomSq_comm, stdFourMomOp_stdFourMomSq_comm,
      lorentzVirialSum_comm_stdFourMomSq, zero_mul, add_zero, mul_smul_comm, smul_zero,
      stdFourMomOp_mul_stdFourMomSq ħ μ]; module
  rw [lie_mul_r, lie_rgupShift_stdMom, hP, mul_smul_comm, ← mul_assoc,
    stdFourMomOp_mul_comm ħ ν μ]
  rcases eq_or_ne μ ν with rfl | hμν <;>
    [simp only [↓reduceIte, add_mul, smul_mul_assoc, ← sq (stdFourMomSq ħ)];
     simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hμν), zero_add, smul_mul_assoc]] <;> module
/-- Exact RGUP position–momentum commutator `[x^μ, p^ν]` via `stdFourMomOp` and `stdFourMomSq`
with explicit $O(\gamma^4)$ remainder. -/
theorem rgupFourPosOp_rgupFourMomOp_comm_std (ħ γ α α' ξ ε : ℂ) (μ ν : Fin 4) :
    ⁅rgupFourPosOp ħ γ α α' ξ μ, rgupFourMomOp ħ γ ε ν⁆ = (Complex.I * ħ) •
      ((if μ = ν then (minkowskiSign μ : ℂ) • (1 + ((ε - α) * γ ^ 2) • stdFourMomSq ħ) else 0) +
        ((α' + 2 * ε) * γ ^ 2) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν)) +
      (Complex.I * ħ * ε * γ ^ 4) •
        ((if μ = ν then (-α * (minkowskiSign μ : ℂ)) • stdFourMomSq ħ ^ 2 else 0) +
          (3 * α' - 2 * α) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν * stdFourMomSq ħ)) := by
  rw [rgupFourPosOp_eq_shift, rgupFourMomOp_apply, mul_add, mul_one, mul_smul_comm]
  simp only [lie_add_l, lie_add_r, lie_smul_l, lie_smul_r, stdFourPosOp_stdFourMomOp_comm,
    lie_stdPos_momSqMul, lie_rgupShift_stdMom, lie_rgupShift_momSqMul]
  rcases eq_or_ne μ ν with rfl | hμν <;> [simp only [↓reduceIte];
    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hμν), zero_add]] <;> module
/-- Exact RGUP position–momentum commutator (`GS_St.tex:121`) via `rgupFourMomOp` and
`rgupFourMomSq` plus explicit $O(\gamma^4)$ remainder. -/
theorem rgupFourPosOp_rgupFourMomOp_comm (ħ γ α α' ξ ε : ℂ) (μ ν : Fin 4) :
    ⁅rgupFourPosOp ħ γ α α' ξ μ, rgupFourMomOp ħ γ ε ν⁆ = (Complex.I * ħ) • ((if μ = ν then
        (minkowskiSign μ : ℂ) • (1 + ((ε - α) * γ ^ 2) • rgupFourMomSq ħ γ ε) else 0) +
        ((α' + 2 * ε) * γ ^ 2) • (rgupFourMomOp ħ γ ε μ * rgupFourMomOp ħ γ ε ν)) +
      (Complex.I * ħ * ε * γ ^ 4) • (((if μ = ν then
          (-α * (minkowskiSign μ : ℂ)) • stdFourMomSq ħ ^ 2 else 0) +
          (3 * α' - 2 * α) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν * stdFourMomSq ħ)) -
        (((if μ = ν then ((ε - α) * (minkowskiSign μ : ℂ)) • stdFourMomSq ħ ^ 2 else 0) +
          (α' + 2 * ε) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν * stdFourMomSq ħ)) *
          ((2 : WeylAlgebra ℂ (Fin 4)) + (ε * γ ^ 2) • stdFourMomSq ħ))) := by
  set P := stdFourMomSq ħ; set Q := stdFourMomOp ħ μ * stdFourMomOp ħ ν
  set T := (2 : WeylAlgebra ℂ (Fin 4)) + (ε * γ ^ 2) • P
  have hf : (1 + (ε * γ ^ 2) • P) ^ 2 = 1 + (ε * γ ^ 2) • (P * T) := by
    simp only [sq, T, add_mul, mul_add, mul_two, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
      smul_add, smul_smul]; module
  rw [rgupFourPosOp_rgupFourMomOp_comm_std, rgupFourMomSq_eq, rgupFourMomOp_mul,
    show P * (1 + (ε * γ ^ 2) • P) ^ 2 = P + (ε * γ ^ 2) • (P ^ 2 * T) by
      rw [hf, mul_add, mul_one, mul_smul_comm, ← mul_assoc, ← sq],
    show Q * (1 + (ε * γ ^ 2) • P) ^ 2 = Q + (ε * γ ^ 2) • (Q * P * T) by
      rw [hf, mul_add, mul_one, mul_smul_comm, ← mul_assoc]]
  rcases eq_or_ne μ ν with rfl | hμν <;>
    [simp only [↓reduceIte, smul_add, add_mul, smul_mul_assoc, smul_smul];
     simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hμν), zero_add, smul_add, add_mul,
       smul_mul_assoc, smul_smul]] <;> module
private lemma lie_shift_of_ne (ħ α α' ξ : ℂ) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (⁅stdFourPosOp μ, rgupPosShift ħ α α' ξ ν⁆ + ⁅rgupPosShift ħ α α' ξ μ, stdFourPosOp ν⁆ =
      (Complex.I * ħ * (2 * α + α')) •
        (stdFourPosOp μ * stdFourMomOp ħ ν - stdFourPosOp ν * stdFourMomOp ħ μ)) ∧
    ⁅rgupPosShift ħ α α' ξ μ, rgupPosShift ħ α α' ξ ν⁆ =
      (Complex.I * ħ * (α * (α' - 2 * α))) • (stdFourMomSq ħ *
        (stdFourPosOp μ * stdFourMomOp ħ ν - stdFourPosOp ν * stdFourMomOp ħ μ)) := by
  have hxp {a b : Fin 4} (h : a ≠ b) : ⁅stdFourPosOp a, stdFourMomOp ħ b⁆ = 0 := by
    rw [stdFourPosOp_stdFourMomOp_comm]; simp [h]
  have hcom {a b : Fin 4} (h : a ≠ b) :
      stdFourMomOp ħ b * stdFourPosOp a = stdFourPosOp a * stdFourMomOp ħ b := by
    have := hxp h; rwa [Ring.lie_def, sub_eq_zero, eq_comm] at this
  have hxV (a : Fin 4) : ⁅stdFourPosOp a, lorentzVirialSum ħ⁆ =
      (Complex.I * ħ) • stdFourPosOp a := by
    rw [lie_skew', lorentzVirialSum_comm_stdFourPosOp, neg_smul, neg_neg]
  have hxS {a b : Fin 4} (h : a ≠ b) : ⁅stdFourPosOp a, rgupPosShift ħ α α' ξ b⁆ = (-2 * α *
      Complex.I * ħ) • (stdFourPosOp b * stdFourMomOp ħ a) + (α' * Complex.I * ħ) •
      (stdFourPosOp a * stdFourMomOp ħ b) := by
    simp only [rgupPosShift, lie_add_r, lie_smul_r, lie_mul_r, stdFourPosOp_comm a b,
      stdFourPosOp_stdFourMomSq_comm, hxp h, hxV, mul_zero, add_zero, zero_mul, zero_add,
      smul_zero, smul_mul_assoc, mul_smul_comm, smul_smul, hcom h.symm, hcom h]; module
  have hAB {a b : Fin 4} (h : a ≠ b) : ⁅stdFourMomSq ħ * stdFourPosOp a, stdFourMomOp ħ b *
      lorentzVirialSum ħ⁆ = -(Complex.I * ħ) • (stdFourMomSq ħ * (stdFourPosOp a *
      stdFourMomOp ħ b)) := by
    rw [lie_mul_l, lie_mul_r, lie_mul_r, lie_skew' (stdFourMomSq ħ) (stdFourMomOp ħ b),
      stdFourMomOp_stdFourMomSq_comm, lie_skew' (stdFourMomSq ħ),
      lorentzVirialSum_comm_stdFourMomSq, hxp h, hxV]
    simp only [neg_zero, zero_mul, zero_add, mul_smul_comm, smul_mul_assoc,
      stdFourMomOp_mul_stdFourMomSq ħ b, mul_assoc (stdFourMomSq ħ), hcom h, ← neg_smul,
      ← add_smul]; congr 1; ring
  have hAp {a b : Fin 4} (h : a ≠ b) : ⁅stdFourMomSq ħ * stdFourPosOp a, stdFourMomOp ħ b⁆ =
      0 := by rw [lie_mul_l, lie_skew' (stdFourMomSq ħ), stdFourMomOp_stdFourMomSq_comm, hxp h,
    neg_zero, zero_mul, mul_zero, add_zero]
  have hBp (a b : Fin 4) : ⁅stdFourMomOp ħ a * lorentzVirialSum ħ, stdFourMomOp ħ b⁆ =
      (Complex.I * ħ) • (stdFourMomOp ħ a * stdFourMomOp ħ b) := by
    rw [lie_mul_l, stdFourMomOp_comm ħ a b, zero_mul, add_zero,
      lorentzVirialSum_comm_stdFourMomOp, mul_smul_comm]
  have hAA : ⁅stdFourMomSq ħ * stdFourPosOp μ, stdFourMomSq ħ * stdFourPosOp ν⁆ = (-2 * Complex.I
      * ħ) • (stdFourMomSq ħ * (stdFourPosOp μ * stdFourMomOp ħ ν - stdFourPosOp ν *
      stdFourMomOp ħ μ)) := by
    simp only [lie_mul_l, lie_mul_r, lie_self', lie_skew' (stdFourMomSq ħ) (stdFourPosOp ν),
      stdFourPosOp_stdFourMomSq_comm, stdFourPosOp_comm μ ν, zero_mul, zero_add, mul_zero,
      add_zero, mul_assoc, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, hcom hμν.symm,
      hcom hμν, mul_sub, smul_sub]; module
  have hBB : ⁅stdFourMomOp ħ μ * lorentzVirialSum ħ, stdFourMomOp ħ ν * lorentzVirialSum ħ⁆ =
      0 := by
    simp only [lie_mul_r, lie_mul_l, stdFourMomOp_comm ħ μ ν, lorentzVirialSum_comm_stdFourMomOp,
      lie_skew' (stdFourMomOp ħ μ), lie_self', zero_mul, add_zero, mul_zero, zero_add, neg_mul,
      mul_neg, mul_smul_comm, smul_mul_assoc, ← mul_assoc, stdFourMomOp_mul_comm ħ μ ν]; module
  refine ⟨by rw [hxS hμν, lie_skew' (rgupPosShift ħ α α' ξ μ), hxS hμν.symm]; module, ?_⟩
  rw [rgupPosShift, rgupPosShift]; simp only [lie_add_l, lie_add_r, lie_smul_l, lie_smul_r]
  rw [hAA, hAB hμν, lie_skew' (stdFourMomOp ħ μ * lorentzVirialSum ħ), hAB hμν.symm, hBB,
    hAp hμν, lie_skew' (stdFourMomOp ħ μ) (stdFourMomSq ħ * stdFourPosOp ν), hAp hμν.symm,
    hBp μ ν, lie_skew' (stdFourMomOp ħ μ) (stdFourMomOp ħ ν * _), hBp ν μ, stdFourMomOp_comm,
    stdFourMomOp_mul_comm ħ ν μ]
  simp only [smul_zero, neg_zero, add_zero, zero_add, neg_smul, smul_neg, mul_sub, smul_sub]
  module
/-- Exact RGUP position–position commutator `[x^μ, x^ν]` (`GS_St.tex:136`), repairing `-2 * α`. -/
theorem rgupFourPosOp_comm_std (ħ γ α α' ξ : ℂ) (μ ν : Fin 4) :
    ⁅rgupFourPosOp ħ γ α α' ξ μ, rgupFourPosOp ħ γ α α' ξ ν⁆ = (Complex.I * ħ * γ ^ 2) •
      ((2 * α + α') • (stdFourPosOp μ * stdFourMomOp ħ ν - stdFourPosOp ν * stdFourMomOp ħ μ) +
        (α * (α' - 2 * α) * γ ^ 2) • (stdFourMomSq ħ *
          (stdFourPosOp μ * stdFourMomOp ħ ν - stdFourPosOp ν * stdFourMomOp ħ μ))) := by
  rcases eq_or_ne μ ν with rfl | hμν
  · simp [lie_self']
  · obtain ⟨h1, h2⟩ := lie_shift_of_ne ħ α α' ξ hμν
    rw [rgupFourPosOp_eq_shift, rgupFourPosOp_eq_shift, lie_add_l, lie_add_r, lie_add_r,
      lie_smul_l, lie_smul_r, lie_smul_l, lie_smul_r, stdFourPosOp_comm, zero_add, ← add_assoc,
      ← smul_add, h1, smul_smul, h2]; module
/-- Repaired Eq. (136) (`GS_St.tex:136`) in cleared-denominator form with `(2 * α + α')`. -/
theorem rgupFourPosOp_comm_repaired (ħ γ α α' ξ ε : ℂ) (μ ν : Fin 4) : (1 + ((ε - α) * γ ^ 2) •
    rgupFourMomSq ħ γ ε) * ⁅rgupFourPosOp ħ γ α α' ξ μ, rgupFourPosOp ħ γ α α' ξ ν⁆ = (Complex.I *
    ħ * γ ^ 2 * (2 * α + α')) • (rgupFourPosOp ħ γ α α' ξ μ * rgupFourMomOp ħ γ ε ν -
    rgupFourPosOp ħ γ α α' ξ ν * rgupFourMomOp ħ γ ε μ) + (Complex.I * ħ * γ ^ 4) • ((α * (α' -
    2 * α)) • (stdFourMomSq ħ * (stdFourPosOp μ * stdFourMomOp ħ ν - stdFourPosOp ν *
    stdFourMomOp ħ μ)) + ((ε - α) * (2 * α + α')) • (rgupFourMomSq ħ γ ε * (stdFourPosOp μ *
    stdFourMomOp ħ ν - stdFourPosOp ν * stdFourMomOp ħ μ)) + ((ε - α) * (α * (α' - 2 * α)) *
    γ ^ 2) • (rgupFourMomSq ħ γ ε * (stdFourMomSq ħ * (stdFourPosOp μ * stdFourMomOp ħ ν -
    stdFourPosOp ν * stdFourMomOp ħ μ))) - (2 * α + α') • (((-α • (stdFourMomSq ħ * stdFourPosOp
    μ) + α' • (stdFourMomOp ħ μ * ∑ ρ : Fin 4, stdFourMomOp ħ ρ * stdFourPosOpCov ρ) + (ξ * ħ) •
    stdFourMomOp ħ μ) * stdFourMomOp ħ ν - (-α • (stdFourMomSq ħ * stdFourPosOp ν) + α' •
    (stdFourMomOp ħ ν * ∑ ρ : Fin 4, stdFourMomOp ħ ρ * stdFourPosOpCov ρ) + (ξ * ħ) •
    stdFourMomOp ħ ν) * stdFourMomOp ħ μ) + ε • (rgupFourPosOp ħ γ α α' ξ μ * (stdFourMomOp ħ ν *
    stdFourMomSq ħ) - rgupFourPosOp ħ γ α α' ξ ν * (stdFourMomOp ħ μ * stdFourMomSq ħ)))) := by
  rcases eq_or_ne μ ν with rfl | hμν
  · simp [lie_self']
  · set P := stdFourMomSq ħ; set D := stdFourPosOp μ * stdFourMomOp ħ ν - stdFourPosOp ν *
      stdFourMomOp ħ μ
    set S₁ := rgupPosShift ħ α α' ξ μ * stdFourMomOp ħ ν - rgupPosShift ħ α α' ξ ν *
      stdFourMomOp ħ μ
    set E := rgupFourPosOp ħ γ α α' ξ μ * (stdFourMomOp ħ ν * P) - rgupFourPosOp ħ γ α α' ξ ν *
      (stdFourMomOp ħ μ * P)
    rw [rgupFourPosOp_comm_std, show rgupFourPosOp ħ γ α α' ξ μ * rgupFourMomOp ħ γ ε ν -
        rgupFourPosOp ħ γ α α' ξ ν * rgupFourMomOp ħ γ ε μ = D + γ ^ 2 • (S₁ + ε • E) by
      simp only [rgupFourMomOp_apply, mul_add, mul_one, mul_smul_comm, rgupFourPosOp_eq_shift,
        add_mul, smul_mul_assoc, D, S₁, E]; module, add_mul, one_mul, smul_mul_assoc,
      mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm]
    change _ = _ + (Complex.I * ħ * γ ^ 4) • (_ - (2 * α + α') • (S₁ + ε • E))
    simp only [smul_add, smul_sub, smul_smul]; module
/-- Polynomial differential-operator representation of `WeylAlgebra ℂ (Fin 4)`. -/
def polyRep4 : WeylAlgebra ℂ (Fin 4) →ₐ[ℂ] Module.End ℂ (MvPolynomial (Fin 4) ℂ) :=
  WeylAlgebra.lift ℂ ⟨(MvPolynomial.weylMulX ℂ, MvPolynomial.weylPderiv ℂ),
    ⟨MvPolynomial.weylMulX_comm ℂ, MvPolynomial.weylPderiv_comm ℂ,
      fun _ _ h ↦ MvPolynomial.weylPderiv_mul_weylMulX_of_ne ℂ h,
      MvPolynomial.weylPderiv_mul_weylMulX_self ℂ⟩⟩
theorem polyRep4_def : polyRep4 = WeylAlgebra.lift ℂ
    ⟨(MvPolynomial.weylMulX ℂ, MvPolynomial.weylPderiv ℂ), ⟨MvPolynomial.weylMulX_comm ℂ,
      MvPolynomial.weylPderiv_comm ℂ, fun _ _ h ↦ MvPolynomial.weylPderiv_mul_weylMulX_of_ne ℂ h,
      MvPolynomial.weylPderiv_mul_weylMulX_self ℂ⟩⟩ := by rw [polyRep4]
@[simp] theorem polyRep4_apply (w : WeylAlgebra ℂ (Fin 4)) : polyRep4 w = WeylAlgebra.lift ℂ
    ⟨(MvPolynomial.weylMulX ℂ, MvPolynomial.weylPderiv ℂ), ⟨MvPolynomial.weylMulX_comm ℂ,
      MvPolynomial.weylPderiv_comm ℂ, fun _ _ h ↦ MvPolynomial.weylPderiv_mul_weylMulX_of_ne ℂ h,
      MvPolynomial.weylPderiv_mul_weylMulX_self ℂ⟩⟩ w := by rw [polyRep4]
private lemma polyRep4_mul (a b : WeylAlgebra ℂ (Fin 4)) (p : MvPolynomial (Fin 4) ℂ) :
    polyRep4 (a * b) p = polyRep4 a (polyRep4 b p) := by rw [map_mul, mul_apply_eq_comp]
private lemma polyRep4_stdPos (μ : Fin 4) (p : MvPolynomial (Fin 4) ℂ) :
    polyRep4 (stdFourPosOp μ) p = MvPolynomial.X μ * p := by
  rw [stdFourPosOp_apply]; simp [polyRep4_apply, WeylAlgebra.lift_X, MvPolynomial.weylMulX_apply]
private lemma polyRep4_stdMom (ħ : ℂ) (μ : Fin 4) (p : MvPolynomial (Fin 4) ℂ) :
    polyRep4 (stdFourMomOp ħ μ) p = (-Complex.I * ħ * (minkowskiSign μ : ℂ)) •
      MvPolynomial.pderiv μ p := by
  rw [stdFourMomOp_apply, map_smul]
  simp [polyRep4_apply, WeylAlgebra.lift_D, LinearMap.smul_apply, MvPolynomial.weylPderiv_apply]
private lemma polyRep4_stdMomSq_C_mul_X (ħ c : ℂ) (μ : Fin 4) :
    polyRep4 (stdFourMomSq ħ) (MvPolynomial.C c * MvPolynomial.X μ) = 0 := by
  rw [stdFourMomSq_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero]
  intro ρ _; rw [map_smul, LinearMap.smul_apply, sq, polyRep4_mul, polyRep4_stdMom,
    polyRep4_stdMom, ← MvPolynomial.smul_eq_C_mul]; simp_rw [Derivation.map_smul]
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  rcases eq_or_ne ρ μ with rfl | h <;> [simp; simp [h.symm]]
/-- Formal disproof of literal Eq. (136) (`GS_St.tex:136`) for all `ħ, γ, α ≠ 0`, `μ ≠ ν`. -/
theorem not_eq_rgupFourPosOp_comm_paper_136 {ħ γ α : ℂ} (hħ : ħ ≠ 0) (hγ : γ ≠ 0) (hα : α ≠ 0)
    (α' ε ξ : ℂ) {μ ν : Fin 4} (hμν : μ ≠ ν) : (1 + ((ε - α) * γ ^ 2) • rgupFourMomSq ħ γ ε) *
    ⁅rgupFourPosOp ħ γ α α' ξ μ, rgupFourPosOp ħ γ α α' ξ ν⁆ ≠ (Complex.I * ħ * γ ^ 2 * (-2 * α +
    α')) • (rgupFourPosOp ħ γ α α' ξ μ * rgupFourMomOp ħ γ ε ν - rgupFourPosOp ħ γ α α' ξ ν *
    rgupFourMomOp ħ γ ε μ) ∧ ⁅rgupFourPosOp ħ γ α α' ξ μ, rgupFourPosOp ħ γ α α' ξ ν⁆ ≠
    (Complex.I * ħ * γ ^ 2 * (-2 * α + α')) • (rgupFourPosOp ħ γ α α' ξ μ * rgupFourMomOp ħ γ ε ν
    - rgupFourPosOp ħ γ α α' ξ ν * rgupFourMomOp ħ γ ε μ) := by
  have h1f (a : ℂ) {q : MvPolynomial (Fin 4) ℂ} (hq : polyRep4 (stdFourMomSq ħ) q = 0) :
      polyRep4 (1 + a • stdFourMomSq ħ) q = q := by
    rw [map_add, map_one, map_smul, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, hq, smul_zero, add_zero]
  have hI (z : ℂ) : Complex.I * ħ * γ ^ 2 * z * (-Complex.I * ħ * (minkowskiSign ν : ℂ)) =
      (minkowskiSign ν : ℂ) * ħ ^ 2 * γ ^ 2 * z := by
    linear_combination -((minkowskiSign ν : ℂ) * ħ ^ 2 * γ ^ 2 * z) * Complex.I_mul_I
  have hposC (a : ℂ) (k : Fin 4) : polyRep4 (rgupFourPosOp ħ γ α α' ξ k) (MvPolynomial.C a) =
      MvPolynomial.C a * MvPolynomial.X k := by
    obtain ⟨c, hc⟩ :
        ∃ c : ℂ, polyRep4 (lorentzVirialSum ħ) (MvPolynomial.C a) = MvPolynomial.C c :=
      ⟨∑ ρ : Fin 4, (-Complex.I * ħ * (minkowskiSign ρ : ℂ)) * ((minkowskiSign ρ : ℂ) * a), by
        rw [lorentzVirialSum, map_sum, LinearMap.sum_apply, map_sum MvPolynomial.C]
        refine Finset.sum_congr rfl fun ρ _ ↦ by
          rw [polyRep4_mul, stdFourPosOpCov_apply, map_smul, LinearMap.smul_apply,
            polyRep4_stdPos, polyRep4_stdMom, mul_comm (MvPolynomial.X ρ),
            ← MvPolynomial.smul_eq_C_mul, smul_smul, Derivation.map_smul,
            MvPolynomial.pderiv_X_self, smul_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
            mul_one]⟩
    rw [rgupFourPosOp_eq_shift, rgupPosShift]; simp only [map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, polyRep4_stdPos, polyRep4_mul, hc]
    rw [mul_comm (MvPolynomial.X k) (MvPolynomial.C a), polyRep4_stdMomSq_C_mul_X,
      polyRep4_stdMom, polyRep4_stdMom]; simp only [MvPolynomial.pderiv_C, smul_zero, add_zero]
  have hang : polyRep4 (stdFourPosOp μ * stdFourMomOp ħ ν - stdFourPosOp ν * stdFourMomOp ħ μ)
      (MvPolynomial.X ν) = MvPolynomial.C (-Complex.I * ħ * (minkowskiSign ν : ℂ)) *
      MvPolynomial.X μ := by
    simp only [map_sub, LinearMap.sub_apply, polyRep4_mul, polyRep4_stdMom, MvPolynomial.pderiv_X,
      Pi.single_eq_same, Pi.single_eq_of_ne hμν.symm, polyRep4_stdPos, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, mul_one, mul_zero, sub_zero, mul_comm (MvPolynomial.X μ)]
  have hL : polyRep4 ⁅rgupFourPosOp ħ γ α α' ξ μ, rgupFourPosOp ħ γ α α' ξ ν⁆ (MvPolynomial.X ν) =
      MvPolynomial.C ((minkowskiSign ν : ℂ) * ħ ^ 2 * γ ^ 2 * (2 * α + α')) *
      MvPolynomial.X μ := by
    rw [rgupFourPosOp_comm_std, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hang, polyRep4_mul, hang,
      polyRep4_stdMomSq_C_mul_X, smul_zero, add_zero, smul_smul, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul, hI]
  have hLD : polyRep4 ((1 + ((ε - α) * γ ^ 2) • rgupFourMomSq ħ γ ε) * ⁅rgupFourPosOp ħ γ α α' ξ
      μ, rgupFourPosOp ħ γ α α' ξ ν⁆) (MvPolynomial.X ν) = MvPolynomial.C ((minkowskiSign ν : ℂ) *
      ħ ^ 2 * γ ^ 2 * (2 * α + α')) * MvPolynomial.X μ := by
    rw [polyRep4_mul, hL, map_add, map_one, map_smul, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, rgupFourMomSq_eq, polyRep4_mul, sq (1 + (ε * γ ^ 2) • stdFourMomSq ħ),
      polyRep4_mul, h1f _ (polyRep4_stdMomSq_C_mul_X _ _ _),
      h1f _ (polyRep4_stdMomSq_C_mul_X _ _ _), polyRep4_stdMomSq_C_mul_X, smul_zero, add_zero]
  have hm (a : Fin 4) : polyRep4 (rgupFourMomOp ħ γ ε a) (MvPolynomial.X ν) = if a = ν then
      MvPolynomial.C (-Complex.I * ħ * (minkowskiSign ν : ℂ)) else 0 := by
    rw [rgupFourMomOp_apply, polyRep4_mul, h1f _ (by simpa using polyRep4_stdMomSq_C_mul_X ħ 1 ν),
      polyRep4_stdMom, MvPolynomial.pderiv_X, Pi.single_apply]
    rcases eq_or_ne a ν with rfl | h <;>
      [simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]; simp [h, h.symm]]
  have hR : polyRep4 ((Complex.I * ħ * γ ^ 2 * (-2 * α + α')) • (rgupFourPosOp ħ γ α α' ξ μ *
      rgupFourMomOp ħ γ ε ν - rgupFourPosOp ħ γ α α' ξ ν * rgupFourMomOp ħ γ ε μ))
      (MvPolynomial.X ν) = MvPolynomial.C ((minkowskiSign ν : ℂ) * ħ ^ 2 * γ ^ 2 * (-2 * α + α'))
      * MvPolynomial.X μ := by
    rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, polyRep4_mul, polyRep4_mul,
      hm ν, hm μ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr
        (fun h ↦ absurd h hμν), map_zero, sub_zero, hposC, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul, hI]
  have hne : (minkowskiSign ν : ℂ) * ħ ^ 2 * γ ^ 2 * (2 * α + α') ≠ (minkowskiSign ν : ℂ) *
      ħ ^ 2 * γ ^ 2 * (-2 * α + α') := fun heq ↦ by
    have hd : (minkowskiSign ν : ℂ) * ħ ^ 2 * γ ^ 2 * (4 * α) = 0 := by linear_combination heq
    fin_cases ν <;> simp [hħ, hγ, hα] at hd
  refine ⟨fun heq ↦ hne ?_, fun heq ↦ hne ?_⟩ <;>
  · have hc := congrArg (fun T ↦ MvPolynomial.aeval (fun ρ ↦ if ρ = μ then (1 : ℂ) else 0)
      (polyRep4 T (MvPolynomial.X ν))) heq
    first | (rw [hLD, hR] at hc) | (rw [hL, hR] at hc)
    simpa [MvPolynomial.aeval_C, MvPolynomial.aeval_X] using hc
/-- Non-vacuity witness for `not_eq_rgupFourPosOp_comm_paper_136`. -/
theorem nonvacuity_rgupFourPosOp_comm_paper_136 : ((1 : ℂ) ≠ 0) ∧ ((0 : Fin 4) ≠ 1) ∧
    ⁅rgupFourPosOp 1 1 1 0 0 (0 : Fin 4), rgupFourPosOp 1 1 1 0 0 (1 : Fin 4)⁆ ≠
      (Complex.I * 1 * 1 ^ 2 * (-2 * 1 + 0)) • (rgupFourPosOp 1 1 1 0 0 0 *
        rgupFourMomOp 1 1 0 1 - rgupFourPosOp 1 1 1 0 0 1 * rgupFourMomOp 1 1 0 0) :=
  ⟨one_ne_zero, by decide, (not_eq_rgupFourPosOp_comm_paper_136
    (one_ne_zero : (1 : ℂ) ≠ 0) one_ne_zero one_ne_zero 0 0 0 (by decide : (0 : Fin 4) ≠ 1)).2⟩

/-! ### 4. Lorentz-Covariant & Stetsko–Tkachuk RGUP Specialization -/
/-- Setting `α' = ξ = 0` removes preferred-direction `p_0^μ` terms (`GS_St.tex:139`). -/
theorem rgupFourPosOp_lorentzCovariant (ħ γ α : ℂ) (μ : Fin 4) : rgupFourPosOp ħ γ α 0 0 μ =
    stdFourPosOp μ - (α * γ ^ 2) • (stdFourMomSq ħ * stdFourPosOp μ) := by
  rw [rgupFourPosOp_apply]; simp
/-- Stetsko–Tkachuk RGUP position operator (`GS_St.tex:147`). -/
def stFourPosOp (μ : Fin 4) : WeylAlgebra ℂ (Fin 4) := stdFourPosOp μ
theorem stFourPosOp_def : stFourPosOp = fun μ ↦ stdFourPosOp μ := by funext μ; rw [stFourPosOp]
@[simp] theorem stFourPosOp_apply (μ : Fin 4) :
    stFourPosOp μ = stdFourPosOp μ := by rw [stFourPosOp]
/-- Stetsko–Tkachuk RGUP momentum operator (`GS_St.tex:148`). -/
def stFourMomOp (ħ γ ε : ℂ) (μ : Fin 4) : WeylAlgebra ℂ (Fin 4) := rgupFourMomOp ħ γ ε μ
theorem stFourMomOp_def (ħ γ ε : ℂ) : stFourMomOp ħ γ ε = fun μ ↦ rgupFourMomOp ħ γ ε μ := by
  funext μ; rw [stFourMomOp]
@[simp] theorem stFourMomOp_apply (ħ γ ε : ℂ) (μ : Fin 4) :
    stFourMomOp ħ γ ε μ = rgupFourMomOp ħ γ ε μ := by rw [stFourMomOp]
/-- Setting `α = α' = ξ = 0` reduces `rgupFourPosOp` to `stFourPosOp`. -/
theorem rgupFourPosOp_zero_params (ħ γ : ℂ) (μ : Fin 4) :
    rgupFourPosOp ħ γ 0 0 0 μ = stFourPosOp μ := by
  rw [rgupFourPosOp_lorentzCovariant, stFourPosOp_apply]; simp
/-- Stetsko–Tkachuk RGUP 4-position operators pairwise commute. -/
theorem stFourPosOp_comm (μ ν : Fin 4) : ⁅stFourPosOp μ, stFourPosOp ν⁆ = 0 := by
  rw [stFourPosOp_apply, stFourPosOp_apply, stdFourPosOp_comm]
/-- Stetsko–Tkachuk RGUP 4-momentum operators pairwise commute. -/
theorem stFourMomOp_comm (ħ γ ε : ℂ) (μ ν : Fin 4) :
    ⁅stFourMomOp ħ γ ε μ, stFourMomOp ħ γ ε ν⁆ = 0 := by
  rw [stFourMomOp_apply, stFourMomOp_apply, rgupFourMomOp_comm]
/-- Exact Stetsko–Tkachuk commutator `[stFourPosOp μ, stFourMomOp ħ γ ε ν]` in terms of
`stdFourMomOp` and `stdFourMomSq`. -/
theorem stFourPosOp_stFourMomOp_comm_std (ħ γ ε : ℂ) (μ ν : Fin 4) : ⁅stFourPosOp μ, stFourMomOp ħ
    γ ε ν⁆ = (Complex.I * ħ) • ((if μ = ν then (minkowskiSign μ : ℂ) • (1 + (ε * γ ^ 2) •
    stdFourMomSq ħ) else 0) + (2 * ε * γ ^ 2) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν)) := by
  rw [← rgupFourPosOp_zero_params ħ γ μ, stFourMomOp_apply, rgupFourPosOp_rgupFourMomOp_comm_std]
  simp only [sub_zero, zero_add, zero_mul, neg_zero, zero_smul, mul_zero, ite_self, smul_zero,
    add_zero]
/-- Exact Stetsko–Tkachuk commutator (`GS_St.tex:141`, `\label{a1}`) with $O(\gamma^4)$ error. -/
theorem stFourPosOp_stFourMomOp_comm (ħ γ ε : ℂ) (μ ν : Fin 4) :
    ⁅stFourPosOp μ, stFourMomOp ħ γ ε ν⁆ = (Complex.I * ħ) •
        ((if μ = ν then (minkowskiSign μ : ℂ) • (1 + (ε * γ ^ 2) • rgupFourMomSq ħ γ ε) else 0) +
          (2 * ε * γ ^ 2) • (stFourMomOp ħ γ ε μ * stFourMomOp ħ γ ε ν)) -
      (Complex.I * ħ * ε ^ 2 * γ ^ 4) •
        (((if μ = ν then (minkowskiSign μ : ℂ) • stdFourMomSq ħ ^ 2 else 0) +
            (2 : ℂ) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν * stdFourMomSq ħ)) *
          ((2 : WeylAlgebra ℂ (Fin 4)) + (ε * γ ^ 2) • stdFourMomSq ħ)) := by
  rw [← rgupFourPosOp_zero_params ħ γ μ, stFourMomOp_apply, stFourMomOp_apply,
    rgupFourPosOp_rgupFourMomOp_comm]
  simp only [sub_zero, zero_add, zero_mul, neg_zero, zero_smul]
  rcases eq_or_ne μ ν with rfl | hμν <;>
    [simp only [↓reduceIte, add_mul, smul_mul_assoc];
     simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hμν), zero_add, smul_mul_assoc]] <;> module
/-- Algebraic and continuous `γ → 0` Heisenberg limits (`GS_St.tex:125`). -/
theorem rgup_heisenberg_limit_zero (ħ α α' ξ ε : ℂ) (μ ν : Fin 4) :
    rgupFourPosOp ħ 0 α α' ξ μ = stdFourPosOp μ ∧ rgupFourMomOp ħ 0 ε ν = stdFourMomOp ħ ν ∧
    ⁅rgupFourPosOp ħ 0 α α' ξ μ, rgupFourMomOp ħ 0 ε ν⁆ = ⁅stdFourPosOp μ, stdFourMomOp ħ ν⁆ := by
  refine ⟨by simp, by simp, ?_⟩
  rw [rgupFourPosOp_rgupFourMomOp_comm_std, stdFourPosOp_stdFourMomOp_comm]
  simp [minkowskiSign_apply]; split_ifs <;> simp [neg_smul]
/-- Coefficientwise `γ → 0` convergence of `polyRep4` images of `rgupFourPosOp` and
`[rgupFourPosOp, rgupFourMomOp]` to their standard Heisenberg limits. -/
theorem tendsto_polyRep4_rgup_heisenberg (ħ α α' ξ ε : ℂ) (μ ν : Fin 4)
    (p : MvPolynomial (Fin 4) ℂ) (m : Fin 4 →₀ ℕ) :
    Filter.Tendsto (fun γ : ℂ ↦ (polyRep4 (rgupFourPosOp ħ γ α α' ξ μ) p).coeff m)
        (nhds 0) (nhds ((polyRep4 (stdFourPosOp μ) p).coeff m)) ∧
    Filter.Tendsto (fun γ : ℂ ↦ (polyRep4 ⁅rgupFourPosOp ħ γ α α' ξ μ,
        rgupFourMomOp ħ γ ε ν⁆ p).coeff m) (nhds 0)
        (nhds ((polyRep4 ⁅stdFourPosOp μ, stdFourMomOp ħ ν⁆ p).coeff m)) := by
  let T₂ := (Complex.I * ħ) • ((if μ = ν then ((minkowskiSign μ : ℂ) * (ε - α)) •
    stdFourMomSq ħ else 0) + (α' + 2 * ε) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν))
  let T₄ := (Complex.I * ħ * ε) • ((if μ = ν then (-α * (minkowskiSign μ : ℂ)) •
    stdFourMomSq ħ ^ 2 else 0) + (3 * α' - 2 * α) • (stdFourMomOp ħ μ * stdFourMomOp ħ ν *
      stdFourMomSq ħ))
  have heq (γ : ℂ) : ⁅rgupFourPosOp ħ γ α α' ξ μ, rgupFourMomOp ħ γ ε ν⁆ =
      ⁅stdFourPosOp μ, stdFourMomOp ħ ν⁆ + γ ^ 2 • T₂ + γ ^ 4 • T₄ := by
    rw [rgupFourPosOp_rgupFourMomOp_comm_std, stdFourPosOp_stdFourMomOp_comm]
    rcases eq_or_ne μ ν with rfl | hμν <;> [simp only [T₂, T₄, ↓reduceIte];
      simp only [T₂, T₄, ite_eq_right_iff.mpr (fun h ↦ absurd h hμν)]] <;> module
  have ht (a b c : ℂ) : Filter.Tendsto (fun γ : ℂ ↦ a + γ ^ 2 * b + γ ^ 4 * c) (nhds 0) (nhds a)
    := by simpa using (by fun_prop : Continuous fun γ : ℂ ↦ a + γ ^ 2 * b + γ ^ 4 * c).tendsto 0
  exact ⟨by simpa only [rgupFourPosOp_eq_shift, ← MvPolynomial.lcoeff_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_zero, add_zero] using ht _ _ 0,
    by simpa only [heq, ← MvPolynomial.lcoeff_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] using ht _ _ _⟩
/-- Spatial restriction (`μ = i.succ, ν = j.succ`) recovers the 3D KMM commutator
(`GS_St.tex:125`). -/
theorem rgup_spatial_kmm_reduction (ħ γ α α' ξ ε : ℂ) (i j : Fin 3) :
    ⁅rgupFourPosOp ħ γ α α' ξ i.succ, rgupFourMomOp ħ γ ε j.succ⁆ = (Complex.I * ħ) •
        ((if i = j then 1 + ((ε - α) * γ ^ 2) • (∑ k : Fin 3, stdFourMomOp ħ k.succ ^ 2) -
            ((ε - α) * γ ^ 2) • (stdFourMomOp ħ 0 ^ 2) else 0) +
          ((α' + 2 * ε) * γ ^ 2) • (stdFourMomOp ħ i.succ * stdFourMomOp ħ j.succ)) +
      (Complex.I * ħ * ε * γ ^ 4) • ((if i = j then (-α) • stdFourMomSq ħ ^ 2 else 0) +
        (3 * α' - 2 * α) • (stdFourMomOp ħ i.succ * stdFourMomOp ħ j.succ * stdFourMomSq ħ)) := by
  have hsq : stdFourMomSq ħ = -(stdFourMomOp ħ 0 ^ 2) + ∑ k : Fin 3, stdFourMomOp ħ k.succ ^ 2 :=
    by rw [stdFourMomSq_apply, Fin.sum_univ_four, Fin.sum_univ_three]
       simp [minkowskiSign_apply]; module
  rw [rgupFourPosOp_rgupFourMomOp_comm_std]; simp only [Fin.succ_inj, minkowskiSign_succ,
    Complex.ofReal_one]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, one_smul, hsq, smul_add, smul_neg]; module
  · simp [hij]

/-! ### 5. RGUP Mass-Shell Dispersion Branch and Non-Relativistic / Classical Limits -/
/-- Algebraic identity behind Eq. (156) (`GS_St.tex:156`, `\label{3dis}`). -/
theorem dispersion_alg_expansion {R : Type*} [CommRing R] (u β : R) :
    u * (1 + β * u) ^ 2 = u * (1 + 2 * β * u) + β ^ 2 * u ^ 3 := by ring
/-- Expansion of `∑ ρ, minkowskiSign ρ • (stFourMomOp ħ γ ε ρ ^ 2)` in powers of `stdFourMomSq ħ`
(`GS_St.tex:156`, `\label{3dis}`). -/
theorem stFourMomSq_expansion (ħ γ ε : ℂ) : ∑ ρ : Fin 4, (minkowskiSign ρ : ℂ) • (stFourMomOp ħ γ
    ε ρ ^ 2) = stdFourMomSq ħ * (1 + (2 * ε * γ ^ 2) • stdFourMomSq ħ) + (ε * γ ^ 2) ^ 2 •
    stdFourMomSq ħ ^ 3 := by
  simp_rw [stFourMomOp_apply, ← rgupFourMomSq_apply, rgupFourMomSq_eq]
  rw [sq, mul_add, mul_one, add_mul, one_mul, mul_smul_comm, smul_mul_assoc,
    show stdFourMomSq ħ ^ 3 = stdFourMomSq ħ * (stdFourMomSq ħ * stdFourMomSq ħ) by
      rw [pow_succ, sq, mul_assoc]]
  simp only [mul_add, mul_one, mul_smul_comm, smul_smul, sq]; module
/-- Rationalized dispersion branch (`GS_St.tex:160-161`, `\label{rmo}`), continuous at `β = 0`. -/
def dispersionRoot (β m c : ℝ) : ℝ :=
  -(2 * (m * c) ^ 2) / (1 + Real.sqrt (1 - 8 * β * (m * c) ^ 2))
theorem dispersionRoot_def : dispersionRoot = fun β m c : ℝ ↦ -(2 * (m * c) ^ 2) / (1 +
    Real.sqrt (1 - 8 * β * (m * c) ^ 2)) := by funext β m c; rw [dispersionRoot]
@[simp] theorem dispersionRoot_apply (β m c : ℝ) : dispersionRoot β m c =
    -(2 * (m * c) ^ 2) / (1 + Real.sqrt (1 - 8 * β * (m * c) ^ 2)) := by rw [dispersionRoot]
/-- Value of `dispersionRoot` at `β = 0`. -/
theorem dispersionRoot_zero (m c : ℝ) : dispersionRoot 0 m c = -(m * c) ^ 2 := by
  rw [dispersionRoot_apply]; norm_num; ring
/-- Exact quadratic root check (`GS_St.tex:156`) for `dispersionRoot`. -/
theorem dispersionRoot_sq_eq {β m c : ℝ} (hdisc : 8 * β * (m * c) ^ 2 ≤ 1) :
    2 * β * (dispersionRoot β m c) ^ 2 + dispersionRoot β m c + (m * c) ^ 2 = 0 := by
  rw [dispersionRoot_apply]; set M := (m * c) ^ 2; set s := Real.sqrt (1 - 8 * β * M)
  have hs_sq : s ^ 2 = 1 - 8 * β * M := Real.sq_sqrt (by linarith)
  rw [show 2 * β * (-(2 * M) / (1 + s)) ^ 2 + -(2 * M) / (1 + s) + M =
      (M * (8 * β * M - 1 + s ^ 2)) / (1 + s) ^ 2 by
    have := Real.sqrt_nonneg (1 - 8 * β * M); field_simp [show 1 + s ≠ 0 by linarith]; ring,
    hs_sq]; simp
/-- Positive-`β` radical form of `dispersionRoot` under `8 * β * (m * c) ^ 2 ≤ 1` (`\label{rmo}`).
-/
theorem dispersionRoot_eq_sqrt_of_pos {β m c : ℝ} (hβ : 0 < β) (hdisc : 8 * β * (m * c) ^ 2 ≤ 1) :
    dispersionRoot β m c = -1 / (4 * β) + Real.sqrt (1 / (4 * β) ^ 2 - (m * c) ^ 2 / (2 * β)) :=
  by rw [dispersionRoot_apply]; set M := (m * c) ^ 2; set s := Real.sqrt (1 - 8 * β * M)
     have hs0 : 0 ≤ s := Real.sqrt_nonneg _
     have hs_sq : s ^ 2 = 1 - 8 * β * M := Real.sq_sqrt (by linarith)
     rw [show 1 / (4 * β) ^ 2 - M / (2 * β) = (s / (4 * β)) ^ 2 by
         rw [div_pow, hs_sq]; field_simp [hβ.ne']; ring,
       Real.sqrt_sq (div_nonneg hs0 (by linarith))]
     field_simp [show 1 + s ≠ 0 by linarith, hβ.ne']; nlinarith [hs_sq]
/-- Branch limit of `dispersionRoot (ε * γ ^ 2) m c` as `γ → 0` (`GS_St.tex:158`). -/
theorem tendsto_dispersionRoot (ε m c : ℝ) : Filter.Tendsto
    (fun γ : ℝ ↦ dispersionRoot (ε * γ ^ 2) m c) (nhds 0) (nhds (-(m * c) ^ 2)) := by
  have hd : Filter.Tendsto (fun γ : ℝ ↦ 1 + Real.sqrt (1 - 8 * (ε * γ ^ 2) * (m * c) ^ 2))
      (nhds 0) (nhds 2) := by
    convert (by fun_prop : Continuous fun γ : ℝ ↦ 1 + Real.sqrt (1 - 8 * (ε * γ ^ 2) *
      (m * c) ^ 2)).tendsto 0 using 2; norm_num
  rw [show -(m * c) ^ 2 = -(2 * (m * c) ^ 2) / 2 by ring]; simp_rw [dispersionRoot_apply]
  exact (tendsto_const_nhds (x := -(2 * (m * c) ^ 2))).div hd (by norm_num)
/-- For `m ≠ 0` and `c ≠ 0`, `dispersionRoot 0 m c` avoids the spurious `+(m * c)^2` root. -/
theorem dispersionRoot_zero_ne_pos {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) :
    dispersionRoot 0 m c ≠ (m * c) ^ 2 := by
  rw [dispersionRoot_zero]; have := sq_pos_of_ne_zero (mul_ne_zero hm hc); linarith
/-- Explicit $O(\gamma^4)$ asymptotic bound for `dispersionRoot (ε * γ ^ 2) m c` when
`8 * |ε| * γ ^ 2 * (m * c) ^ 2 ≤ 3 / 4` (`GS_St.tex:161`). -/
theorem dispersionRoot_asymptotic_bound {ε γ m c : ℝ}
    (hγ : 8 * |ε| * γ ^ 2 * (m * c) ^ 2 ≤ 3 / 4) :
    |dispersionRoot (ε * γ ^ 2) m c - (-(m * c) ^ 2 - 2 * ε * γ ^ 2 * (m * c) ^ 4)| ≤
      32 * ε ^ 2 * (m * c) ^ 6 * γ ^ 4 := by
  rw [dispersionRoot_apply]; set M := (m * c) ^ 2; set x := 8 * ε * γ ^ 2 * M
  have hM : 0 ≤ M := sq_nonneg (m * c)
  have hx : |x| ≤ 3 / 4 := by
    simpa [x, abs_mul, abs_of_nonneg (sq_nonneg γ), abs_of_nonneg hM] using hγ
  set s := Real.sqrt (1 - x)
  have hs_ge : (1 / 2 : ℝ) ≤ s := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      Real.sqrt_le_sqrt (by linarith [(abs_le.mp hx).2] : (1 / 2 : ℝ) ^ 2 ≤ 1 - x)
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt (by linarith [(abs_le.mp hx).2])
  have hdiff : -(2 * M) / (1 + s) - (-M - 2 * ε * γ ^ 2 * (m * c) ^ 4) =
      -(M * x ^ 2 * ((s + 3) / (4 * (1 + s) ^ 3))) := by
    rw [show 2 * ε * γ ^ 2 * (m * c) ^ 4 = M * x / 4 by dsimp [x, M]; ring]
    field_simp [show (0 : ℝ) < 1 + s by linarith |>.ne']
    rw [show x = 1 - s ^ 2 by linarith]; ring
  rw [show 8 * (ε * γ ^ 2) * M = x by dsimp [x]; ring, hdiff, abs_neg,
    abs_of_nonneg (by positivity), show 32 * ε ^ 2 * (m * c) ^ 6 * γ ^ 4 = M * x ^ 2 * (1 / 2) by
      dsimp [x, M]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]; have : (3 / 2 : ℝ) ^ 2 ≤ (1 + s) ^ 2 := by nlinarith
  nlinarith
/-- Energy-momentum quadratic form `minkowskiMetric ℝ` on `(E / c, pSpatial)` (`GS_St.tex:166`). -/
theorem minkowskiMetric_energy_momentum (E c : ℝ) (pSpatial : Fin 3 → ℝ) :
    minkowskiMetric ℝ ((fin4EquivPair ℝ).symm (E / c, pSpatial))
        ((fin4EquivPair ℝ).symm (E / c, pSpatial)) = -(E / c) ^ 2 + ∑ i : Fin 3, pSpatial i ^ 2 :=
  by rw [minkowskiMetric_apply, fin4EquivPair_symm_apply, Fin.sum_univ_four, Fin.sum_univ_three]
     simp only [Fin.isValue, ↓reduceIte, Fin.cons_zero,
       show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
       show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
       show (3 : Fin 4) = (2 : Fin 3).succ from rfl, Fin.cons_succ]
     norm_num; ring
/-- Non-relativistic `c → ∞` limit of the energy-momentum Minkowski form (`GS_St.tex:166`). -/
theorem tendsto_nonrelativistic_fourMomSq (E : ℝ) (pSpatial : Fin 3 → ℝ) : Filter.Tendsto
    (fun c : ℝ ↦ minkowskiMetric ℝ ((fin4EquivPair ℝ).symm (E / c, pSpatial))
      ((fin4EquivPair ℝ).symm (E / c, pSpatial)))
    Filter.atTop (nhds (∑ i : Fin 3, pSpatial i ^ 2)) := by
  simp_rw [minkowskiMetric_energy_momentum]
  simpa using ((tendsto_const_nhds.div_atTop tendsto_id : Filter.Tendsto (fun c : ℝ ↦ E / c)
    Filter.atTop (nhds 0)).pow 2).neg.add tendsto_const_nhds
/-- Classical spatial momentum differential operator `-i\hbar \partial_i` on `ℝ^3`. -/
def spatialMomOp (ħ : ℝ) (i : Fin 3) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) :
    EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun x ↦ (-Complex.I * (ħ : ℂ)) • fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)
theorem spatialMomOp_def (ħ : ℝ) (i : Fin 3) : spatialMomOp ħ i = fun ψ x ↦ (-Complex.I * (ħ : ℂ))
    • fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by funext ψ x; rw [spatialMomOp]
@[simp] theorem spatialMomOp_apply (ħ : ℝ) (i : Fin 3) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : spatialMomOp ħ i ψ x = (-Complex.I * (ħ : ℂ)) •
      fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by rw [spatialMomOp]
/-- Sum of squared classical spatial momentum operators equals `-(ħ ^ 2) • Δ ψ` at any point
where `fderiv ℝ ψ` is differentiable (`GS_St.tex:170`). -/
theorem sum_spatialMomOp_sq_eq_neg_ħ_sq_smul_laplacian (ħ : ℝ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) x) : ∑ i : Fin 3, spatialMomOp ħ i
      (spatialMomOp ħ i ψ) x = (-(ħ : ℂ) ^ 2) • Laplacian.laplacian ψ x := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hψ,
    Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfd := fderiv_const_smul (hψ.clm_apply (differentiableAt_const
    (EuclideanSpace.basisFun (Fin 3) ℝ i))) (-Complex.I * (ħ : ℂ))
  rw [spatialMomOp_apply, spatialMomOp_def]; dsimp only
  rw [show (fun x ↦ (-Complex.I * (ħ : ℂ)) • fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      (-Complex.I * (ħ : ℂ)) • fun y ↦ fderiv ℝ ψ y (EuclideanSpace.basisFun (Fin 3) ℝ i) from
    rfl, hfd, smul_apply, smul_smul]; congr 1
  rw [show (-Complex.I * (ħ : ℂ)) * (-Complex.I * (ħ : ℂ)) = (Complex.I * Complex.I) *
    (ħ : ℂ) ^ 2 by ring, Complex.I_mul_I]; ring
/-- Evaluation of `∑ i, (spatialMomOp ħ i)^2` on `y ↦ ‖y‖ ^ 2` gives `-(6 : ℂ) * (ħ : ℂ) ^ 2`. -/
theorem sum_spatialMomOp_sq_norm_sq (ħ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ∑ i : Fin 3,
    spatialMomOp ħ i (spatialMomOp ħ i (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ((‖y‖ ^ 2 : ℝ) : ℂ))) x = -(6 : ℂ) * (ħ : ℂ) ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hψ : DifferentiableAt ℝ (fderiv ℝ fun y ↦ (φ y : ℂ)) x := ((Complex.ofRealCLM.contDiff.comp
    (contDiff_norm_sq ℝ : ContDiff ℝ 2 φ)).fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) x
  have hlap : Laplacian.laplacian (fun y ↦ (φ y : ℂ)) x = (6 : ℂ) := by
    have hcomm := ((contDiff_norm_sq ℝ : ContDiff ℝ 2 φ).contDiffAt
      (x := x)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    have hnorm := TauCeti.laplacian_norm_sq x; rw [finrank_euclideanSpace_fin] at hnorm
    change Laplacian.laplacian (Complex.ofRealCLM ∘ φ) x = (6 : ℂ)
    rw [hcomm, Function.comp_apply, hnorm]; norm_num [Complex.ofRealCLM_apply]
  change ∑ i : Fin 3, spatialMomOp ħ i (spatialMomOp ħ i (fun y ↦ (φ y : ℂ))) x = _
  rw [sum_spatialMomOp_sq_eq_neg_ħ_sq_smul_laplacian ħ hψ, hlap, smul_eq_mul]; ring

end
end Papers.arxiv_2505_12985
