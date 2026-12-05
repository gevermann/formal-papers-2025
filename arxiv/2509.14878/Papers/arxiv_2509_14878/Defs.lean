module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Four classes
   of LCD codes from (*)-(L,P)-twisted generalized Reed-Solomon codes", arXiv:2509.14878 (v1),
   https://arxiv.org/abs/2509.14878. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Core Definitions for $(*)$-$(\mathcal{L},\mathcal{P})$-Twisted GRS Codes

Core definitions and basic equations for $(*)$-$(\mathcal{L},\mathcal{P})$-twisted generalized
Reed--Solomon codes (`arXiv:2509.14878`): `starTwistedPoly`, `starTwistedPolyLinearMap`,
`starTwistedPolySubmodule`, `starLPTGRSEvalLinearMap`, `starLPTGRSCode`, `starLPTGRSGenMatrix`,
`completeSymmPoly`, `puncturedProd`, `vandermondeFirstUnitSol`, `starLPTGRSOmega`,
`starLPTGRSPhi`, and `starLPTGRSParityMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14878

open Polynomial Module TauCeti
open scoped BigOperators Matrix

section StarLPTGRS

variable {F : Type*} [Field F]

/-- The $(*)$-twisted polynomial attached to twist vector `η : Fin (ℓ + 1) → F` and coefficient
vector `f : Fin k → F`. -/
def starTwistedPoly {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) (f : Fin k → F) : F[X] :=
  ∑ i : Fin k,
    if (i : ℕ) = 0 then
      C (f i) * (1 + ∑ j : Fin (ℓ + 1), C (η j) * X ^ (k + (j : ℕ)))
    else
      C (f i) * X ^ (i : ℕ)

/-- Defining sum formula for `starTwistedPoly`. -/
theorem starTwistedPoly_def {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) (f : Fin k → F) :
    starTwistedPoly η k f =
      ∑ i : Fin k,
        if (i : ℕ) = 0 then
          C (f i) * (1 + ∑ j : Fin (ℓ + 1), C (η j) * X ^ (k + (j : ℕ)))
        else
          C (f i) * X ^ (i : ℕ) := by
  rfl

/-- `F`-linear map `(Fin k → F) →ₗ[F] F[X]` sending `f` to `starTwistedPoly η k f`. -/
def starTwistedPolyLinearMap {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) :
    (Fin k → F) →ₗ[F] F[X] where
  toFun := starTwistedPoly η k
  map_add' f g := by
    rw [starTwistedPoly_def, starTwistedPoly_def, starTwistedPoly_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [add_mul]
  map_smul' c f := by
    rw [starTwistedPoly_def, starTwistedPoly_def, RingHom.id_apply, Polynomial.smul_eq_C_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [mul_assoc]

@[simp, grind =]
theorem starTwistedPolyLinearMap_apply {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) (f : Fin k → F) :
    starTwistedPolyLinearMap η k f = starTwistedPoly η k f := by
  rfl

/-- The `F`-submodule $\mathcal{F}_{n,k,\boldsymbol{\eta}} \le F[X]$ of $(*)$-twisted
polynomials. -/
def starTwistedPolySubmodule {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) : Submodule F F[X] :=
  LinearMap.range (starTwistedPolyLinearMap η k)

/-- `starTwistedPolySubmodule η k` is the range of `starTwistedPolyLinearMap η k`. -/
theorem starTwistedPolySubmodule_def {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) :
    starTwistedPolySubmodule η k = LinearMap.range (starTwistedPolyLinearMap η k) := by
  rfl

@[simp, grind =]
theorem mem_starTwistedPolySubmodule {ℓ : ℕ} {η : Fin (ℓ + 1) → F} {k : ℕ} {p : F[X]} :
    p ∈ starTwistedPolySubmodule η k ↔ ∃ f : Fin k → F, starTwistedPoly η k f = p := by
  rw [starTwistedPolySubmodule_def, LinearMap.mem_range]
  simp

/-- Weighted evaluation map `starTwistedPolySubmodule η k →ₗ[F] (Fin n → F)`. -/
def starLPTGRSEvalLinearMap {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (k : ℕ) :
    starTwistedPolySubmodule η k →ₗ[F] (Fin n → F) where
  toFun f s := v s * f.1.eval (α s)
  map_add' f g := by ext s; simp [mul_add]
  map_smul' c f := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul,
      Polynomial.smul_eq_C_mul, eval_mul, eval_C]
    ring

@[simp, grind =]
theorem starLPTGRSEvalLinearMap_apply {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    (k : ℕ) (f : starTwistedPolySubmodule η k) (s : Fin n) :
    starLPTGRSEvalLinearMap α v η k f s = v s * f.1.eval (α s) := by
  rfl

/-- The $(*)$-$(\mathcal{L},\mathcal{P})$-twisted generalized Reed--Solomon code
`starLPTGRSCode α v η k ≤ (Fin n → F)`. -/
def starLPTGRSCode {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (k : ℕ) :
    LinearCode F (Fin n) :=
  LinearMap.range (starLPTGRSEvalLinearMap α v η k)

/-- `starLPTGRSCode α v η k` is the range of `starLPTGRSEvalLinearMap α v η k`. -/
theorem starLPTGRSCode_def {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (k : ℕ) :
    starLPTGRSCode α v η k = LinearMap.range (starLPTGRSEvalLinearMap α v η k) := by
  rfl

@[simp, grind =]
theorem mem_starLPTGRSCode {n ℓ : ℕ} {α v : Fin n → F} {η : Fin (ℓ + 1) → F} {k : ℕ}
    {x : Fin n → F} :
    x ∈ starLPTGRSCode α v η k ↔
      ∃ f ∈ starTwistedPolySubmodule η k, ∀ s : Fin n, v s * f.eval (α s) = x s := by
  rw [starLPTGRSCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ ↦ rfl⟩
  · rintro ⟨f, hf, hfx⟩
    exact ⟨⟨f, hf⟩, funext hfx⟩

/-- The `k × n` generator matrix $\boldsymbol{G}_{k,*}$ of `starLPTGRSCode α v η k`. -/
def starLPTGRSGenMatrix {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (k : ℕ) :
    Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i s ↦
    if (i : ℕ) = 0 then
      v s * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ)))
    else
      v s * α s ^ (i : ℕ)

@[simp, grind =]
theorem starLPTGRSGenMatrix_apply {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (k : ℕ)
    (i : Fin k) (s : Fin n) :
    starLPTGRSGenMatrix α v η k i s =
      if (i : ℕ) = 0 then
        v s * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ)))
      else
        v s * α s ^ (i : ℕ) := by
  rfl

end StarLPTGRS

/-- The integer-indexed complete homogeneous symmetric polynomial $S_t(x)$. -/
def completeSymmPoly {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) (t : ℤ) : R :=
  if t < 0 then 0 else Finset.completeHomog Finset.univ x t.toNat

@[simp, grind =]
theorem completeSymmPoly_of_neg {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) {t : ℤ} (ht : t < 0) : completeSymmPoly x t = 0 := by
  simp [completeSymmPoly, ht]

@[simp, grind =]
theorem completeSymmPoly_natCast {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) (d : ℕ) :
    completeSymmPoly x (d : ℤ) = Finset.completeHomog Finset.univ x d := by
  simp [completeSymmPoly]

/-- The punctured coordinate product $P_i = \prod_{j \neq i} \alpha_j$. -/
def puncturedProd {R : Type*} [CommMonoid R] {n : ℕ} (α : Fin n → R) (i : Fin n) : R :=
  ∏ j ∈ Finset.univ.erase i, α j

/-- Defining product formula for `puncturedProd`. -/
theorem puncturedProd_def {R : Type*} [CommMonoid R] {n : ℕ} (α : Fin n → R) (i : Fin n) :
    puncturedProd α i = ∏ j ∈ Finset.univ.erase i, α j := by
  rfl

section FieldDefs

variable {F : Type*} [Field F]

/-- Solution vector $w_i = (-1)^{n - 1} u_i P_i$ to `(Matrix.vandermonde α)ᵀ *ᵥ w = e₀`. -/
def vandermondeFirstUnitSol {n : ℕ} (α : Fin n → F) (i : Fin n) : F :=
  (-1 : F) ^ (n - 1) * (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) * puncturedProd α i

@[simp, grind =]
theorem vandermondeFirstUnitSol_apply {n : ℕ} (α : Fin n → F) (i : Fin n) :
    vandermondeFirstUnitSol α i =
      (-1 : F) ^ (n - 1) * (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) * puncturedProd α i := by
  rfl

/-- Parity-check symmetric parameter
$\varOmega_r = \sum_{t = 0}^\ell \eta_t S_{t + 1 - r}(\alpha_1, \dots, \alpha_n)$. -/
def starLPTGRSOmega {n ℓ : ℕ} (α : Fin n → F) (η : Fin (ℓ + 1) → F) (r : ℕ) : F :=
  ∑ t : Fin (ℓ + 1), η t * completeSymmPoly α ((t : ℤ) + 1 - (r : ℤ))

@[simp, grind =]
theorem starLPTGRSOmega_apply {n ℓ : ℕ} (α : Fin n → F) (η : Fin (ℓ + 1) → F) (r : ℕ) :
    starLPTGRSOmega α η r =
      ∑ t : Fin (ℓ + 1), η t * completeSymmPoly α ((t : ℤ) + 1 - (r : ℤ)) := by
  rfl

/-- Scaled symmetric parameter $\varPhi_r = (-1)^{n - 1} \left(\prod_j \alpha_j\right)
\varOmega_r$. -/
def starLPTGRSPhi {n ℓ : ℕ} (α : Fin n → F) (η : Fin (ℓ + 1) → F) (r : ℕ) : F :=
  (-1 : F) ^ (n - 1) * (∏ j : Fin n, α j) * starLPTGRSOmega α η r

@[simp, grind =]
theorem starLPTGRSPhi_apply {n ℓ : ℕ} (α : Fin n → F) (η : Fin (ℓ + 1) → F) (r : ℕ) :
    starLPTGRSPhi α η r = (-1 : F) ^ (n - 1) * (∏ j : Fin n, α j) * starLPTGRSOmega α η r := by
  rfl

/-- The `(n - k) × n` parity-check matrix $\boldsymbol{H}_{n-k,*}$ of
`starLPTGRSCode α v η k`. -/
def starLPTGRSParityMatrix {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (k : ℕ) :
    Matrix (Fin (n - k)) (Fin n) F :=
  Matrix.of fun j s ↦
    ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) *
      if (j : ℕ) + (ℓ + 1) < n - k then
        α s ^ (j : ℕ)
      else
        α s ^ (j : ℕ) -
          (-1 : F) ^ (n - 1) * puncturedProd α s * starLPTGRSOmega α η (n - k - (j : ℕ))

@[simp, grind =]
theorem starLPTGRSParityMatrix_apply {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    (k : ℕ) (j : Fin (n - k)) (s : Fin n) :
    starLPTGRSParityMatrix α v η k j s =
      ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) *
        if (j : ℕ) + (ℓ + 1) < n - k then
          α s ^ (j : ℕ)
        else
          α s ^ (j : ℕ) -
            (-1 : F) ^ (n - 1) * puncturedProd α s *
              starLPTGRSOmega α η (n - k - (j : ℕ)) := by
  rfl

end FieldDefs

end Papers.arxiv_2509_14878
