module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Yu, Yanyong Hong, "Extended
   $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras",
   arXiv:2505.20735 (v1), https://arxiv.org/abs/2505.20735v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Novikov.YangBaxter
public import Papers.arxiv_2505_20735.PostNovikov
public import Papers.arxiv_2505_20735.ExtendedOOperator
public import Mathlib.Data.List.TFAE

/-!
# Extended Novikov Yang–Baxter Equations and Post-Novikov Structures

Formalization of Section 3.1 of Jianfeng Yu and Yanyong Hong, *Extended $\mathcal{O}$-operators,
Novikov Yang-Baxter equations and post-Novikov algebras*, `arXiv:2505.20735v1`. All results hold
over an arbitrary field (with `2 ≠ 0` where division by `2` enters), without finite-dimensionality
except in the explicit dual-map bridge `homDualTranspose`/`homSymmPart`/`homSkewPart`:

1. **Symmetric & skew-symmetric parts** (`tensorSymmPart`, `tensorSkewPart`, `rSkewHom`,
   `rSymmHom`, `homDualTranspose`, `homSymmPart`, `homSkewPart`).
2. **ENYBE** (`enybeTensor`, `IsENYBESolution`): Definition 3.6 & Remark 3.7.
3. **Invariant symmetric tensors** (`isInvariantTensor_tfae`): Lemma 3.3.
4. **Twisted dual bimodule algebras** (`dualTwistedAlg`, `lemma_dualTwisted_tfae`): Lemma 3.4.
5. **ENYBE–extended $\mathcal{O}$-operator equivalence** (`tripleDualEval_enybe_eq`,
   `isENYBESolution_iff_isBimoduleExtendedOOperator`): Theorem 3.5.
6. **NYBE equivalences & skew-symmetric case** (`rDualStar`, `isNYBESolution_tfae`,
   `isNYBESolution_iff_isBimoduleOOperator_of_isSkewSymm`): Corollary 3.8 & Remark 3.9.
7. **Post-Novikov triples from NYBE solutions** (`nybeDualCirc`, `nybeDualLhd`, `nybeDualRhd`,
   `isPostNovikovTriple_nybeDual`, `nybeInvCirc`, `nybeInvLhd`, `nybeInvRhd`,
   `isCompatiblePostNovikov_nybeInv`) and non-vacuity witness: Corollary 3.10.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra
open scoped TensorProduct

/-! ### 1. Symmetric and skew-symmetric parts of $r \in A \otimes A$ and $\hat{r}$ -/

section TensorSymmSkew
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Symmetric part `r_+ = (1/2) • (r + τ r)` of a $2$-tensor `r : A ⊗[K] A`. -/
def tensorSymmPart (r : A ⊗[K] A) : A ⊗[K] A := (2 : K)⁻¹ • (r + tensorSwap K A A r)
/-- Definitional unfolding of `tensorSymmPart`. -/
theorem tensorSymmPart_def (r : A ⊗[K] A) :
    tensorSymmPart r = (2 : K)⁻¹ • (r + tensorSwap K A A r) := rfl
/-- Skew-symmetric part `r_- = (1/2) • (r - τ r)` of a $2$-tensor `r : A ⊗[K] A`. -/
def tensorSkewPart (r : A ⊗[K] A) : A ⊗[K] A := (2 : K)⁻¹ • (r - tensorSwap K A A r)
/-- Definitional unfolding of `tensorSkewPart`. -/
theorem tensorSkewPart_def (r : A ⊗[K] A) :
    tensorSkewPart r = (2 : K)⁻¹ • (r - tensorSwap K A A r) := rfl
/-- Skew-symmetric contraction `α = r̂_- := tensorToHom (tensorSkewPart r)`. -/
def rSkewHom (r : A ⊗[K] A) : Module.Dual K A →ₗ[K] A := tensorToHom (tensorSkewPart r)
/-- Definitional unfolding of `rSkewHom`. -/
theorem rSkewHom_def (r : A ⊗[K] A) : rSkewHom r = tensorToHom (tensorSkewPart r) := rfl
/-- Symmetric contraction `β = r̂_+ := tensorToHom (tensorSymmPart r)`. -/
def rSymmHom (r : A ⊗[K] A) : Module.Dual K A →ₗ[K] A := tensorToHom (tensorSymmPart r)
/-- Definitional unfolding of `rSymmHom`. -/
theorem rSymmHom_def (r : A ⊗[K] A) : rSymmHom r = tensorToHom (tensorSymmPart r) := rfl

/-- The symmetric part of `0` is `0`. -/
@[simp, grind =] theorem tensorSymmPart_zero : tensorSymmPart (0 : A ⊗[K] A) = 0 := by
  simp [tensorSymmPart_def]
/-- The skew-symmetric part of `0` is `0`. -/
@[simp, grind =] theorem tensorSkewPart_zero : tensorSkewPart (0 : A ⊗[K] A) = 0 := by
  simp [tensorSkewPart_def]
/-- Additivity of `tensorSymmPart`. -/
@[simp] theorem tensorSymmPart_add (r s : A ⊗[K] A) :
    tensorSymmPart (r + s) = tensorSymmPart r + tensorSymmPart s := by
  simp only [tensorSymmPart_def, map_add, ← smul_add]; congr 1; abel
/-- Additivity of `tensorSkewPart`. -/
@[simp] theorem tensorSkewPart_add (r s : A ⊗[K] A) :
    tensorSkewPart (r + s) = tensorSkewPart r + tensorSkewPart s := by
  simp only [tensorSkewPart_def, map_add, ← smul_add]; congr 1; abel
/-- Negation rule for `tensorSymmPart`. -/
@[simp] theorem tensorSymmPart_neg (r : A ⊗[K] A) : tensorSymmPart (-r) = -tensorSymmPart r := by
  simp only [tensorSymmPart_def, map_neg, ← smul_neg]; congr 1; abel
/-- Negation rule for `tensorSkewPart`. -/
@[simp] theorem tensorSkewPart_neg (r : A ⊗[K] A) : tensorSkewPart (-r) = -tensorSkewPart r := by
  simp only [tensorSkewPart_def, map_neg, ← smul_neg]; congr 1; abel
/-- Scalar linearity of `tensorSymmPart`. -/
@[simp] theorem tensorSymmPart_smul (c : K) (r : A ⊗[K] A) :
    tensorSymmPart (c • r) = c • tensorSymmPart r := by
  simp only [tensorSymmPart_def, map_smul, ← smul_add, smul_smul, mul_comm]
/-- Scalar linearity of `tensorSkewPart`. -/
@[simp] theorem tensorSkewPart_smul (c : K) (r : A ⊗[K] A) :
    tensorSkewPart (c • r) = c • tensorSkewPart r := by
  simp only [tensorSkewPart_def, map_smul, ← smul_sub, smul_smul, mul_comm]
/-- The skew-symmetric contraction of `0` is `0`. -/
@[simp, grind =] theorem rSkewHom_zero : rSkewHom (0 : A ⊗[K] A) = 0 := by simp [rSkewHom_def]
/-- The symmetric contraction of `0` is `0`. -/
@[simp, grind =] theorem rSymmHom_zero : rSymmHom (0 : A ⊗[K] A) = 0 := by simp [rSymmHom_def]

/-- The symmetric part `tensorSymmPart r` is always a symmetric $2$-tensor. -/
theorem isSymmTensor_tensorSymmPart (r : A ⊗[K] A) : IsSymmTensor (tensorSymmPart r) :=
  (isSymmTensor_add_swap r).smul (2 : K)⁻¹
/-- The skew-symmetric part `tensorSkewPart r` is always a skew-symmetric $2$-tensor. -/
theorem isSkewSymmTensor_tensorSkewPart (r : A ⊗[K] A) : IsSkewSymmTensor (tensorSkewPart r) :=
  (isSkewSymmTensor_sub_swap r).smul (2 : K)⁻¹
/-- The symmetric part of a skew-symmetric $2$-tensor vanishes. -/
theorem tensorSymmPart_eq_zero_of_isSkewSymm {r : A ⊗[K] A} (h : IsSkewSymmTensor r) :
    tensorSymmPart r = 0 := by
  rw [tensorSymmPart_def, isSkewSymmTensor_iff_add_swap_eq_zero.mp h, smul_zero]
/-- The skew-symmetric part of a symmetric $2$-tensor vanishes. -/
theorem tensorSkewPart_eq_zero_of_isSymm {r : A ⊗[K] A} (h : IsSymmTensor r) :
    tensorSkewPart r = 0 := by rw [tensorSkewPart_def, isSymmTensor_iff.mp h, sub_self, smul_zero]
/-- The symmetric contraction `rSymmHom r` vanishes for skew-symmetric `r`. -/
theorem rSymmHom_eq_zero_of_isSkewSymm {r : A ⊗[K] A} (h : IsSkewSymmTensor r) :
    rSymmHom r = 0 := by rw [rSymmHom_def, tensorSymmPart_eq_zero_of_isSkewSymm h, map_zero]
/-- Twice the symmetric part equals `r + τ r` when `2 ≠ 0` in `K`. -/
theorem two_smul_tensorSymmPart (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    (2 : K) • tensorSymmPart r = r + tensorSwap K A A r := by
  rw [tensorSymmPart_def, smul_inv_smul₀ h2]
/-- Twice the skew-symmetric part equals `r - τ r` when `2 ≠ 0` in `K`. -/
theorem two_smul_tensorSkewPart (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    (2 : K) • tensorSkewPart r = r - tensorSwap K A A r := by
  rw [tensorSkewPart_def, smul_inv_smul₀ h2]
/-- Decomposition `r_- + r_+ = r` when `2 ≠ 0` in `K`. -/
@[simp] theorem tensorSkewPart_add_tensorSymmPart (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    tensorSkewPart r + tensorSymmPart r = r := by
  rw [tensorSkewPart_def, tensorSymmPart_def, ← smul_add,
    show (r - tensorSwap K A A r) + (r + tensorSwap K A A r) = (2 : K) • r by rw [two_smul]; abel,
    inv_smul_smul₀ h2]
/-- Difference `r_+ - r_- = τ r` when `2 ≠ 0` in `K`. -/
@[simp] theorem tensorSymmPart_sub_tensorSkewPart (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    tensorSymmPart r - tensorSkewPart r = tensorSwap K A A r := by
  rw [tensorSymmPart_def, tensorSkewPart_def, ← smul_sub,
    show (r + tensorSwap K A A r) - (r - tensorSwap K A A r) = (2 : K) • tensorSwap K A A r by
      rw [two_smul]; abel, inv_smul_smul₀ h2]
/-- Difference `r_- - r_+ = -τ r` when `2 ≠ 0` in `K`. -/
@[simp] theorem tensorSkewPart_sub_tensorSymmPart (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    tensorSkewPart r - tensorSymmPart r = -tensorSwap K A A r := by
  rw [← neg_sub, tensorSymmPart_sub_tensorSkewPart h2]
/-- A skew-symmetric $2$-tensor equals its own skew-symmetric part when `2 ≠ 0`. -/
theorem tensorSkewPart_eq_self_of_isSkewSymm (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (h : IsSkewSymmTensor r) : tensorSkewPart r = r := by
  simpa [tensorSymmPart_eq_zero_of_isSkewSymm h] using tensorSkewPart_add_tensorSymmPart h2 r
/-- A symmetric $2$-tensor equals its own symmetric part when `2 ≠ 0`. -/
theorem tensorSymmPart_eq_self_of_isSymm (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (h : IsSymmTensor r) : tensorSymmPart r = r := by
  simpa [tensorSkewPart_eq_zero_of_isSymm h] using tensorSkewPart_add_tensorSymmPart h2 r
/-- Formula `rSkewHom r = (1/2) • (r̂ - r̂^t)`. -/
theorem rSkewHom_eq (r : A ⊗[K] A) :
    rSkewHom r = (2 : K)⁻¹ • (tensorToHom r - tensorToHomTranspose r) := by
  rw [rSkewHom_def, tensorSkewPart_def, map_smul, map_sub, ← tensorToHomTranspose_def]
/-- Formula `rSymmHom r = (1/2) • (r̂ + r̂^t)`. -/
theorem rSymmHom_eq (r : A ⊗[K] A) :
    rSymmHom r = (2 : K)⁻¹ • (tensorToHom r + tensorToHomTranspose r) := by
  rw [rSymmHom_def, tensorSymmPart_def, map_smul, map_add, ← tensorToHomTranspose_def]
/-- Decomposition `α + β = r̂` when `2 ≠ 0` in `K`. -/
@[simp] theorem rSkewHom_add_rSymmHom (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    rSkewHom r + rSymmHom r = tensorToHom r := by
  rw [rSkewHom_def, rSymmHom_def, ← map_add, tensorSkewPart_add_tensorSymmPart h2]
/-- Difference `β - α = r̂^t` when `2 ≠ 0` in `K`. -/
@[simp] theorem rSymmHom_sub_rSkewHom (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    rSymmHom r - rSkewHom r = tensorToHomTranspose r := by
  rw [rSymmHom_def, rSkewHom_def, ← map_sub, tensorSymmPart_sub_tensorSkewPart h2,
    ← tensorToHomTranspose_def]
/-- Difference `α - β = -r̂^t` when `2 ≠ 0` in `K`. -/
@[simp] theorem rSkewHom_sub_rSymmHom (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    rSkewHom r - rSymmHom r = -tensorToHomTranspose r := by
  rw [← neg_sub, rSymmHom_sub_rSkewHom h2]
/-- Twice the symmetric contraction equals `r̂ + r̂^t` when `2 ≠ 0` in `K`. -/
theorem two_smul_rSymmHom (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    (2 : K) • rSymmHom r = tensorToHom r + tensorToHomTranspose r := by
  rw [rSymmHom_eq, smul_inv_smul₀ h2]
/-- Identity `r̂^t = 2 • β - r̂` used in Corollary 3.8 when `2 ≠ 0` in `K`. -/
theorem tensorToHomTranspose_eq_two_smul_rSymmHom_sub (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A) :
    tensorToHomTranspose r = (2 : K) • rSymmHom r - tensorToHom r := by
  rw [two_smul_rSymmHom h2, add_sub_cancel_left]
/-- For skew-symmetric `r` with `2 ≠ 0`, `rSkewHom r = tensorToHom r`. -/
theorem rSkewHom_eq_tensorToHom_of_isSkewSymm (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (h : IsSkewSymmTensor r) : rSkewHom r = tensorToHom r := by
  rw [rSkewHom_def, tensorSkewPart_eq_self_of_isSkewSymm h2 h]

section FiniteDimDualBridge
variable [Module.Finite K A]

/-- Dual-map transpose `α^* = (ev_A)⁻¹ ∘ α.dualMap` for finite-dimensional `A` (Prop. 3.2(ii)). -/
noncomputable def homDualTranspose (α : Module.Dual K A →ₗ[K] A) : Module.Dual K A →ₗ[K] A :=
  (Module.evalEquiv K A).symm.toLinearMap ∘ₗ α.dualMap
/-- Symmetric part `α_+ = (1/2) • (α + α^*)` of `α : A^* →ₗ[K] A`. -/
noncomputable def homSymmPart (α : Module.Dual K A →ₗ[K] A) : Module.Dual K A →ₗ[K] A :=
  (2 : K)⁻¹ • (α + homDualTranspose α)
/-- Skew-symmetric part `α_- = (1/2) • (α - α^*)` of `α : A^* →ₗ[K] A`. -/
noncomputable def homSkewPart (α : Module.Dual K A →ₗ[K] A) : Module.Dual K A →ₗ[K] A :=
  (2 : K)⁻¹ • (α - homDualTranspose α)
/-- Proposition 3.2(ii): `homDualTranspose (tensorToHom r) = tensorToHomTranspose r`. -/
@[simp] theorem homDualTranspose_tensorToHom (r : A ⊗[K] A) :
    homDualTranspose (tensorToHom r) = tensorToHomTranspose r :=
  evalEquiv_symm_comp_dualMap_tensorToHom r
/-- Compatibility `(r̂)_+ = r̂_+` between map and tensor symmetrization. -/
@[simp] theorem homSymmPart_tensorToHom (r : A ⊗[K] A) :
    homSymmPart (tensorToHom r) = rSymmHom r := by
  rw [homSymmPart, homDualTranspose_tensorToHom, ← rSymmHom_eq]
/-- Compatibility `(r̂)_- = r̂_-` between map and tensor antisymmetrization. -/
@[simp] theorem homSkewPart_tensorToHom (r : A ⊗[K] A) :
    homSkewPart (tensorToHom r) = rSkewHom r := by
  rw [homSkewPart, homDualTranspose_tensorToHom, ← rSkewHom_eq]
/-- Inverse identification `β̌ = r_+` via `tensorEquivDualHom` for finite-dimensional `A`. -/
@[simp] theorem tensorEquivDualHom_symm_rSymmHom (r : A ⊗[K] A) :
    (tensorEquivDualHom K A A).symm (rSymmHom r) = tensorSymmPart r := by
  rw [rSymmHom_def, ← tensorEquivDualHom_apply, LinearEquiv.symm_apply_apply]
/-- Inverse identification `α̌ = r_-` via `tensorEquivDualHom` for finite-dimensional `A`. -/
@[simp] theorem tensorEquivDualHom_symm_rSkewHom (r : A ⊗[K] A) :
    (tensorEquivDualHom K A A).symm (rSkewHom r) = tensorSkewPart r := by
  rw [rSkewHom_def, ← tensorEquivDualHom_apply, LinearEquiv.symm_apply_apply]
end FiniteDimDualBridge
end TensorSymmSkew

/-! ### 2. Extended Novikov Yang–Baxter equation (Definition 3.6 & Remark 3.7) -/

section ENYBE
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Extended Novikov Yang–Baxter $3$-tensor `r ⋄ r - ε • (r₁₃ + (τ r)₁₃) ∘ (r₂₃ + (τ r)₂₃)`
of mass `ε` (Definition 3.6). -/
def enybeTensor (ε : R) (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  nybeTensor r - ε • legMul1323 (r + tensorSwap R A A r) (r + tensorSwap R A A r)
/-- Definitional unfolding of `enybeTensor`. -/
theorem enybeTensor_def (ε : R) (r : A ⊗[R] A) :
    enybeTensor ε r =
      nybeTensor r - ε • legMul1323 (r + tensorSwap R A A r) (r + tensorSwap R A A r) := rfl
/-- The ENYBE $3$-tensor of `0` vanishes for every mass `ε`. -/
@[simp, grind =] theorem enybeTensor_zero (ε : R) : enybeTensor ε (0 : A ⊗[R] A) = 0 := by
  simp [enybeTensor_def]
/-- At mass `ε = 0`, `enybeTensor 0 r` coincides with `nybeTensor r`. -/
@[simp, grind =] theorem enybeTensor_zero_mass (r : A ⊗[R] A) :
    enybeTensor (0 : R) r = nybeTensor r := by simp [enybeTensor_def]
/-- Negating `r` leaves `enybeTensor ε r` unchanged. -/
@[simp, grind =] theorem enybeTensor_neg (ε : R) (r : A ⊗[R] A) :
    enybeTensor ε (-r) = enybeTensor ε r := by
  have hneg : -r + tensorSwap R A A (-r) = -(r + tensorSwap R A A r) := by rw [map_neg]; abel
  rw [enybeTensor_def, enybeTensor_def, nybeTensor_neg, hneg, map_neg, map_neg,
    LinearMap.neg_apply, neg_neg]
/-- Quadratic scaling `enybeTensor ε (c • r) = (c * c) • enybeTensor ε r`. -/
theorem enybeTensor_smul (ε c : R) (r : A ⊗[R] A) :
    enybeTensor ε (c • r) = (c * c) • enybeTensor ε r := by
  have hsm : c • r + tensorSwap R A A (c • r) = c • (r + tensorSwap R A A r) := by
    rw [map_smul, smul_add]
  rw [enybeTensor_def, enybeTensor_def, nybeTensor_smul, hsm, map_smul, map_smul,
    LinearMap.smul_apply, smul_sub, smul_smul, smul_smul, smul_smul]
  congr 2; ring
/-- Dual pairing of `enybeTensor ε r` against three functionals `a', b', c'`. -/
theorem tripleDualEval_enybeTensor (a' b' c' : Module.Dual R A) (ε : R) (r : A ⊗[R] A) :
    tripleDualEval a' b' c' (enybeTensor ε r) =
      c' (tensorToHom r a' * tensorToHom r b' -
        tensorToHom r (dualRep (mulSymm R) (tensorToHom r a') b' +
          dualRep (mulRight R) (tensorToHomTranspose r b') a') -
        ε • ((tensorToHom r a' + tensorToHomTranspose r a') *
          (tensorToHom r b' + tensorToHomTranspose r b'))) := by
  rw [enybeTensor_def, map_sub, map_smul, tripleDualEval_nybeTensor, tripleDualEval_legMul1323]
  simp only [map_add, LinearMap.add_apply, ← tensorToHomTranspose_def, map_sub, map_smul,
    smul_eq_mul]

/-- **Extended Novikov Yang–Baxter equation (ENYBE) of mass `ε`** (Definition 3.6):
`r₁₃ ∘ r₂₃ + r₁₂ ⋆ r₂₃ + r₁₃ ∘ r₁₂ = ε • (r₁₃ + (τ r)₁₃) ∘ (r₂₃ + (τ r)₂₃)`. -/
def IsENYBESolution (ε : R) (r : A ⊗[R] A) : Prop :=
  nybeTensor r = ε • legMul1323 (r + tensorSwap R A A r) (r + tensorSwap R A A r)
/-- Definitional unfolding of `IsENYBESolution`. -/
theorem isENYBESolution_def (ε : R) (r : A ⊗[R] A) :
    IsENYBESolution ε r =
      (nybeTensor r = ε • legMul1323 (r + tensorSwap R A A r) (r + tensorSwap R A A r)) := rfl
/-- Characterization of `IsENYBESolution`. -/
@[simp, grind =] theorem isENYBESolution_iff {ε : R} {r : A ⊗[R] A} :
    IsENYBESolution ε r ↔
      nybeTensor r = ε • legMul1323 (r + tensorSwap R A A r) (r + tensorSwap R A A r) := Iff.rfl
/-- Characterization of `IsENYBESolution ε r` via vanishing of `enybeTensor ε r`. -/
theorem isENYBESolution_iff_enybeTensor_eq_zero {ε : R} {r : A ⊗[R] A} :
    IsENYBESolution ε r ↔ enybeTensor ε r = 0 := by
  rw [isENYBESolution_iff, enybeTensor_def, sub_eq_zero]
/-- **Remark 3.7 (mass `0`)**: ENYBE of mass `0` coincides with NYBE. -/
theorem isENYBESolution_zero_mass_iff_isNYBESolution (r : A ⊗[R] A) :
    IsENYBESolution (0 : R) r ↔ IsNYBESolution r := by
  simp [isENYBESolution_iff, isNYBESolution_iff]
/-- **Remark 3.7 (skew-symmetric case)**: for skew-symmetric `r`, ENYBE coincides with NYBE. -/
theorem isENYBESolution_iff_isNYBESolution_of_isSkewSymm (ε : R) {r : A ⊗[R] A}
    (hskew : IsSkewSymmTensor r) : IsENYBESolution ε r ↔ IsNYBESolution r := by
  rw [isENYBESolution_iff, isNYBESolution_iff, isSkewSymmTensor_iff_add_swap_eq_zero.mp hskew]; simp
/-- The zero $2$-tensor solves ENYBE of every mass `ε`. -/
theorem isENYBESolution_zero (ε : R) : IsENYBESolution ε (0 : A ⊗[R] A) := by
  simp [isENYBESolution_iff]
/-- Scalar multiples of an ENYBE solution are ENYBE solutions of the same mass. -/
theorem IsENYBESolution.smul (c : R) {ε : R} {r : A ⊗[R] A} (hr : IsENYBESolution ε r) :
    IsENYBESolution ε (c • r) := by
  rw [isENYBESolution_iff_enybeTensor_eq_zero] at hr ⊢; rw [enybeTensor_smul, hr, smul_zero]
/-- Negation preserves and reflects ENYBE solutions. -/
@[grind =] theorem isENYBESolution_neg_iff {ε : R} {r : A ⊗[R] A} :
    IsENYBESolution ε (-r) ↔ IsENYBESolution ε r := by
  rw [isENYBESolution_iff_enybeTensor_eq_zero, isENYBESolution_iff_enybeTensor_eq_zero,
    enybeTensor_neg]
end ENYBE

/-! ### 3. Lemma 3.3: Invariant symmetric $2$-tensors -/

section Lemma33
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- **Lemma 3.3 ((i) ↔ (ii))**: a symmetric $2$-tensor `s : A ⊗[K] A` is invariant iff
`tensorToHom s` is balanced for `(L_{A,\star}^*, -R_A^*)`. -/
theorem isInvariantTensor_iff_isBalanced {s : A ⊗[K] A} (hsymm : IsSymmTensor s) :
    IsInvariantTensor s ↔
      IsBalanced (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (tensorToHom s) := by
  have hs : tensorToHomTranspose s = tensorToHom s :=
    ((isSymmTensor_iff_tensorToHom_eq_transpose s).mp hsymm).symm
  rw [isInvariantTensor_iff, isBalanced_iff]
  constructor
  · intro hinv a' b'
    have h0 : coboundaryDualMul s a' b' = 0 := by
      ext x; rw [coboundaryDualMul_apply, hinv x, map_zero, LinearMap.zero_apply]
    rw [coboundaryDualMul_eq, hs, neg_eq_zero, add_eq_zero_iff_eq_neg] at h0
    simpa only [LinearMap.neg_apply] using h0
  · intro hbal x
    refine eq_zero_of_forall_pairDualEval_eq_zero fun a' b' ↦ ?_
    rw [← coboundaryDualMul_apply, coboundaryDualMul_eq, hs]
    have hb := hbal a' b'; simp only [LinearMap.neg_apply] at hb
    rw [hb, neg_add_cancel, neg_zero, LinearMap.zero_apply]

/-- **Lemma 3.3 ((ii) ↔ (iii))**: for symmetric `s`, balancedness is equivalent to equivariance. -/
theorem isBalanced_iff_isBimoduleHom_of_isSymm {s : A ⊗[K] A} (hsymm : IsSymmTensor s) :
    IsBalanced (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A))) (tensorToHom s) ↔
      IsBimoduleHom (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (mulLeft K (A := A)) (mulRight K (A := A)) (tensorToHom s) :=
  (isInvariantTensor_iff_isBalanced hsymm).symm.trans (isInvariantTensor_iff_isBimoduleHom hsymm)

/-- **Lemma 3.3 (combined)**: a symmetric $2$-tensor `s` is invariant iff `tensorToHom s` is a
balanced `A`-bimodule homomorphism. -/
theorem isInvariantTensor_iff_isBalancedBimoduleHom {s : A ⊗[K] A} (hsymm : IsSymmTensor s) :
    IsInvariantTensor s ↔
      IsBalancedBimoduleHom (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (tensorToHom s) := by
  rw [isBalancedBimoduleHom_iff]
  exact ⟨fun h ↦ ⟨(isInvariantTensor_iff_isBalanced hsymm).mp h,
      (isInvariantTensor_iff_isBimoduleHom hsymm).mp h⟩,
    fun h ↦ (isInvariantTensor_iff_isBalanced hsymm).mpr h.1⟩

/-- Invariance of `tensorSymmPart r` implies `rSymmHom r` is a balanced `A`-bimodule hom. -/
theorem isBalancedBimoduleHom_rSymmHom {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsBalancedBimoduleHom (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
      (rSymmHom r) :=
  (isInvariantTensor_iff_isBalancedBimoduleHom (isSymmTensor_tensorSymmPart r)).mp hinv

/-- **Lemma 3.3 (TFAE)**: invariance, balancedness, and `A`-bimodule equivariance are equivalent
for symmetric $2$-tensors `s : A ⊗[K] A`. -/
theorem isInvariantTensor_tfae {s : A ⊗[K] A} (hsymm : IsSymmTensor s) :
    List.TFAE
      [IsInvariantTensor s,
       IsBalanced (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A))) (tensorToHom s),
       IsBimoduleHom (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
         (mulLeft K (A := A)) (mulRight K (A := A)) (tensorToHom s)] := by
  tfae_have 1 ↔ 2 := isInvariantTensor_iff_isBalanced hsymm
  tfae_have 1 ↔ 3 := isInvariantTensor_iff_isBimoduleHom hsymm
  tfae_finish
end Lemma33

/-! ### 4. Lemma 3.4: Twisted dual bimodule Novikov algebras -/

section Lemma34
section DefsAndEquiv
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- Twisted dual carrier `(A^*, ∘_s)` with `a^* ∘_s b^* = s • L_{A,\star}^*(β a^*) b^*`. -/
abbrev dualTwistedAlg (s : K) (β : Module.Dual K A →ₗ[K] A) :=
  BimoduleTwistedAlg (dualRep (mulSymm K (A := A))) s β
/-- Coadjoint left action `L_{A,\star}^*` transported to `dualTwistedAlg s β`. -/
abbrev dualTwistedLeftAct (s : K) (β : Module.Dual K A →ₗ[K] A) :
    A →ₗ[K] Module.End K (dualTwistedAlg s β) :=
  bimoduleTwistedLeftAct (dualRep (mulSymm K (A := A))) s β
/-- Coadjoint right action `-R_A^*` transported to `dualTwistedAlg s β`. -/
abbrev dualTwistedRightAct (s : K) (β : Module.Dual K A →ₗ[K] A) :
    A →ₗ[K] Module.End K (dualTwistedAlg s β) :=
  bimoduleTwistedRightAct (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A))) s β

/-- **Lemma 3.4 (`+` sign)**: mass-`-1` extended $\mathcal{O}$-operator vs weight-`1`
$\mathcal{O}$-operator `tensorToHom r` on `(A^*, ∘_+, L_{A,\star}^*, -R_A^*)`. -/
theorem isBimoduleExtendedOOperator_neg_one_iff_isOOperator_dualTwistedPlus
    (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A} (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (-1 : K) (rSymmHom r) (rSkewHom r) ↔
      IsOOperator (dualTwistedLeftAct (-2 : K) (rSymmHom r))
        (dualTwistedRightAct (-2 : K) (rSymmHom r)) (1 : K)
        ((tensorToHom r).comp BilinCarrier.toVal) := by
  have hbb := isBalancedBimoduleHom_rSymmHom hinv
  have h := isBimoduleExtendedOOperator_neg_one_iff_isOOperator_bimoduleTwistedPlus
    hbb.1 hbb.2 (rSkewHom r)
  rwa [rSkewHom_add_rSymmHom h2] at h

/-- **Lemma 3.4 (`-` sign)**: mass-`-1` extended $\mathcal{O}$-operator vs weight-`1`
$\mathcal{O}$-operator `-tensorToHomTranspose r` on `(A^*, ∘_-, L_{A,\star}^*, -R_A^*)`. -/
theorem isBimoduleExtendedOOperator_neg_one_iff_isOOperator_dualTwistedMinus
    (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A} (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (-1 : K) (rSymmHom r) (rSkewHom r) ↔
      IsOOperator (dualTwistedLeftAct (2 : K) (rSymmHom r))
        (dualTwistedRightAct (2 : K) (rSymmHom r)) (1 : K)
        ((-tensorToHomTranspose r).comp BilinCarrier.toVal) := by
  have hbb := isBalancedBimoduleHom_rSymmHom hinv
  have h := isBimoduleExtendedOOperator_neg_one_iff_isOOperator_bimoduleTwistedMinus
    hbb.1 hbb.2 (rSkewHom r)
  rwa [rSkewHom_sub_rSymmHom h2] at h

/-- **Lemma 3.4 (TFAE)**: equivalence of the mass-`-1` extended $\mathcal{O}$-operator condition
with both `+` (`tensorToHom r`) and `-` (`-tensorToHomTranspose r`) $\mathcal{O}$-operators. -/
theorem lemma_dualTwisted_tfae (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) :
    List.TFAE
      [IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
         (-1 : K) (rSymmHom r) (rSkewHom r),
       IsOOperator (dualTwistedLeftAct (-2 : K) (rSymmHom r))
         (dualTwistedRightAct (-2 : K) (rSymmHom r)) (1 : K)
         ((tensorToHom r).comp BilinCarrier.toVal),
       IsOOperator (dualTwistedLeftAct (2 : K) (rSymmHom r))
         (dualTwistedRightAct (2 : K) (rSymmHom r)) (1 : K)
         ((-tensorToHomTranspose r).comp BilinCarrier.toVal)] := by
  tfae_have 1 ↔ 2 := isBimoduleExtendedOOperator_neg_one_iff_isOOperator_dualTwistedPlus h2 hinv
  tfae_have 1 ↔ 3 := isBimoduleExtendedOOperator_neg_one_iff_isOOperator_dualTwistedMinus h2 hinv
  tfae_finish
end DefsAndEquiv

section BimoduleAlgStructure
variable {K A : Type*} [Field K] [LeftNovikovRing A] [LeftNovikovAlgebra K A]

/-- **Lemma 3.4 (bimodule algebra)**: `(dualTwistedAlg s (rSymmHom r), L_{A,\star}^*, -R_A^*)` is
an `A`-bimodule Novikov algebra for every twist scalar `s : K`. -/
theorem isBimoduleAlgebra_dualTwistedAlg {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) (s : K) :
    IsBimoduleAlgebra (dualTwistedLeftAct s (rSymmHom r))
      (dualTwistedRightAct s (rSymmHom r)) :=
  isBimoduleAlgebra_bimoduleTwistedAlg (isBalancedBimoduleHom_rSymmHom hinv).1
    (isBalancedBimoduleHom_rSymmHom hinv).2 s
end BimoduleAlgStructure
end Lemma34

/-! ### 5. Theorem 3.5: ENYBE and extended $\mathcal{O}$-operators -/

section Theorem35
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- **Theorem 3.5(i)**: `r : A ⊗[K] A` solves NYBE iff
`r̂(a^*) * r̂(b^*) = r̂(L_{A,\star}^*(r̂ a^*) b^* - (-R_A^*)(r̂^t b^*) a^*)`. -/
theorem isNYBESolution_iff_tensorToHom_eq (r : A ⊗[K] A) :
    IsNYBESolution r ↔
      ∀ a' b' : Module.Dual K A,
        tensorToHom r a' * tensorToHom r b' =
          tensorToHom r (dualRep (mulSymm K (A := A)) (tensorToHom r a') b' -
            (-dualRep (mulRight K (A := A))) (tensorToHomTranspose r b') a') := by
  rw [isNYBESolution_iff_tensorToHom]
  exact forall₂_congr fun _ _ ↦ by simp only [LinearMap.neg_apply, sub_neg_eq_add]

/-- Pairing identity in Theorem 3.5(ii): pairing `enybeTensor ((κ + 1) / 4) r` against
`a' ⊗ b' ⊗ c'` equals `c'` evaluated on the mass-`κ` extended $\mathcal{O}$-operator defect of
`(rSkewHom r, rSymmHom r)`. -/
theorem tripleDualEval_enybe_eq (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) (κ : K) (a' b' c' : Module.Dual K A) :
    tripleDualEval a' b' c' (enybeTensor ((κ + 1) / 4) r) =
      c' (rSkewHom r a' * rSkewHom r b' -
        rSkewHom r (dualRep (mulSymm K (A := A)) (rSkewHom r a') b' +
          (-dualRep (mulRight K (A := A))) (rSkewHom r b') a') -
        κ • (rSymmHom r a' * rSymmHom r b')) := by
  have hbb := isBalancedBimoduleHom_rSymmHom hinv
  have hbal : dualRep (mulSymm K (A := A)) (rSymmHom r a') b' =
      -dualRep (mulRight K (A := A)) (rSymmHom r b') a' := by
    simpa only [LinearMap.neg_apply] using hbb.1 a' b'
  have hsum : ∀ u, tensorToHom r u = rSkewHom r u + rSymmHom r u := fun u ↦ by
    rw [← LinearMap.add_apply, rSkewHom_add_rSymmHom h2]
  have htr : ∀ u, tensorToHomTranspose r u = rSymmHom r u - rSkewHom r u := fun u ↦ by
    rw [← LinearMap.sub_apply, rSymmHom_sub_rSkewHom h2]
  have h2β : ∀ u, tensorToHom r u + tensorToHomTranspose r u = (2 : K) • rSymmHom r u := fun u ↦ by
    rw [← LinearMap.add_apply, ← two_smul_rSymmHom h2, LinearMap.smul_apply]
  have harg : dualRep (mulSymm K (A := A)) (tensorToHom r a') b' +
      dualRep (mulRight K (A := A)) (tensorToHomTranspose r b') a' =
      dualRep (mulSymm K (A := A)) (rSkewHom r a') b' +
        (-dualRep (mulRight K (A := A))) (rSkewHom r b') a' := by
    rw [hsum a', htr b', map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hbal]
    simp only [LinearMap.neg_apply]; abel
  have h4 : ((κ + 1) / 4 * 2 * 2 : K) = κ + 1 := by
    have h22 : (2 * 2 : K) = 4 := by norm_num
    rw [mul_assoc, h22, div_mul_cancel₀ _ (by rw [← h22]; exact mul_ne_zero h2 h2)]
  rw [tripleDualEval_enybeTensor]
  congr 1
  rw [harg, h2β a', h2β b', smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, h4,
    hsum (dualRep (mulSymm K (A := A)) (rSkewHom r a') b' +
      (-dualRep (mulRight K (A := A))) (rSkewHom r b') a'),
    map_add (rSymmHom r), hbb.2.map_lA, hbb.2.map_rA, LinearMap.mul_apply', LinearMap.flip_apply,
    LinearMap.mul_apply', hsum a', hsum b', add_mul, mul_add, mul_add, add_smul, one_smul]; abel

/-- **Theorem 3.5(ii)**: when `2 ≠ 0` and `tensorSymmPart r` is invariant, `r` solves ENYBE of
mass `(κ + 1) / 4` iff `rSkewHom r` is an extended $\mathcal{O}$-operator with extension
`rSymmHom r` of mass `κ`. -/
theorem isENYBESolution_iff_isBimoduleExtendedOOperator (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) (κ : K) :
    IsENYBESolution ((κ + 1) / 4) r ↔
      IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        κ (rSymmHom r) (rSkewHom r) := by
  have hbb := isBalancedBimoduleHom_rSymmHom hinv
  rw [isENYBESolution_iff_enybeTensor_eq_zero, isBimoduleExtendedOOperator_iff]
  constructor
  · intro heny
    refine ⟨hbb.1, hbb.isAInvariant κ, fun a' b' ↦ ?_⟩
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff K (V := A) _).mp fun c' ↦ ?_
    rw [← tripleDualEval_enybe_eq h2 hinv κ a' b' c', heny, map_zero]
  · rintro ⟨_, _, hop⟩
    refine eq_zero_of_forall_tripleDualEval_eq_zero fun a' b' c' ↦ ?_
    rw [tripleDualEval_enybe_eq h2 hinv κ a' b' c', hop a' b', sub_self, map_zero]
end Theorem35

/-! ### 6. Corollary 3.8 & Remark 3.9: NYBE equivalences -/

section Corollary38
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- Induced dual product `a^* * b^* = L_{A,\star}^*(r̂ a^*) b^* - (-R_A^*)(r̂^t b^*) a^*`
appearing in Corollary 3.8(d). -/
def rDualStar (r : A ⊗[K] A) (a' b' : Module.Dual K A) : Module.Dual K A :=
  dualRep (mulSymm K (A := A)) (tensorToHom r a') b' -
    (-dualRep (mulRight K (A := A))) (tensorToHomTranspose r b') a'
/-- Definitional unfolding of `rDualStar`. -/
theorem rDualStar_def (r : A ⊗[K] A) (a' b' : Module.Dual K A) :
    rDualStar r a' b' =
      dualRep (mulSymm K (A := A)) (tensorToHom r a') b' -
        (-dualRep (mulRight K (A := A))) (tensorToHomTranspose r b') a' := rfl
/-- Additive form `rDualStar r a' b' = L_{A,\star}^*(r̂ a^*) b^* + R_A^*(r̂^t b^*) a^*`. -/
theorem rDualStar_eq_add (r : A ⊗[K] A) (a' b' : Module.Dual K A) :
    rDualStar r a' b' =
      dualRep (mulSymm K (A := A)) (tensorToHom r a') b' +
        dualRep (mulRight K (A := A)) (tensorToHomTranspose r b') a' := by
  simp only [rDualStar_def, LinearMap.neg_apply, sub_neg_eq_add]

/-- When `2 ≠ 0` and `tensorSymmPart r` is invariant, `rDualStar r` equals `bimoduleExtendedMul`. -/
theorem rDualStar_eq_bimoduleExtendedMul (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) (a' b' : Module.Dual K A) :
    rDualStar r a' b' =
      bimoduleExtendedMul (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (rSkewHom r) a' b' := by
  have hbal : dualRep (mulSymm K (A := A)) (rSymmHom r a') b' =
      -dualRep (mulRight K (A := A)) (rSymmHom r b') a' := by
    simpa only [LinearMap.neg_apply] using (isBalancedBimoduleHom_rSymmHom hinv).1 a' b'
  rw [rDualStar_eq_add, bimoduleExtendedMul_def,
    show tensorToHom r a' = rSkewHom r a' + rSymmHom r a' by
      rw [← LinearMap.add_apply, rSkewHom_add_rSymmHom h2],
    show tensorToHomTranspose r b' = rSymmHom r b' - rSkewHom r b' by
      rw [← LinearMap.sub_apply, rSymmHom_sub_rSkewHom h2],
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hbal]
  simp only [LinearMap.neg_apply]; abel

/-- Plus-twisted decomposition of `rDualStar r` matching the argument of `r̂` in Cor. 3.8(b). -/
theorem rDualStar_eq_dualTwistedPlus (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) (a' b' : Module.Dual K A) :
    rDualStar r a' b' =
      dualRep (mulSymm K (A := A)) (tensorToHom r a') b' +
        (-dualRep (mulRight K (A := A))) (tensorToHom r b') a' +
        (-2 : K) • dualRep (mulSymm K (A := A)) (rSymmHom r a') b' := by
  have hbal : dualRep (mulSymm K (A := A)) (rSymmHom r a') b' =
      -dualRep (mulRight K (A := A)) (rSymmHom r b') a' := by
    simpa only [LinearMap.neg_apply] using (isBalancedBimoduleHom_rSymmHom hinv).1 a' b'
  rw [rDualStar_eq_add,
    show tensorToHomTranspose r b' = (2 : K) • rSymmHom r b' - tensorToHom r b' by
      rw [tensorToHomTranspose_eq_two_smul_rSymmHom_sub h2, LinearMap.sub_apply,
        LinearMap.smul_apply],
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hbal, neg_smul, smul_neg]
  simp only [LinearMap.neg_apply]; abel

/-- Minus-twisted decomposition of `rDualStar r` matching the argument of `-r̂^t` in Cor. 3.8(b). -/
theorem rDualStar_eq_dualTwistedMinus (h2 : (2 : K) ≠ 0) (r : A ⊗[K] A)
    (a' b' : Module.Dual K A) :
    rDualStar r a' b' =
      dualRep (mulSymm K (A := A)) ((-tensorToHomTranspose r) a') b' +
        (-dualRep (mulRight K (A := A))) ((-tensorToHomTranspose r) b') a' +
        (2 : K) • dualRep (mulSymm K (A := A)) (rSymmHom r a') b' := by
  have hsum : tensorToHom r a' = (2 : K) • rSymmHom r a' - tensorToHomTranspose r a' := by
    have h2e := LinearMap.congr_fun (two_smul_rSymmHom h2 r) a'
    simp only [LinearMap.smul_apply, LinearMap.add_apply] at h2e
    exact eq_sub_of_add_eq h2e.symm
  rw [rDualStar_eq_add, hsum, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  simp only [LinearMap.neg_apply, map_neg, neg_neg]; abel

/-- **Corollary 3.8 (full six-way TFAE)**: when `2 ≠ 0` and `tensorSymmPart r` is invariant, the
following six conditions are equivalent: (a) `r` solves NYBE; (b±) `tensorToHom r` /
`-tensorToHomTranspose r` is a weight-`1` $\mathcal{O}$-operator on
`dualTwistedAlg (∓2) (rSymmHom r)`; (c) `rSkewHom r` is an extended $\mathcal{O}$-operator with
extension `rSymmHom r` of mass `-1`; (d±) `tensorToHom r` / `-tensorToHomTranspose r` preserves
`rDualStar r`. -/
theorem isNYBESolution_tfae (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) :
    List.TFAE
      [IsNYBESolution r,
       IsOOperator (dualTwistedLeftAct (-2 : K) (rSymmHom r))
         (dualTwistedRightAct (-2 : K) (rSymmHom r)) (1 : K)
         ((tensorToHom r).comp BilinCarrier.toVal),
       IsOOperator (dualTwistedLeftAct (2 : K) (rSymmHom r))
         (dualTwistedRightAct (2 : K) (rSymmHom r)) (1 : K)
         ((-tensorToHomTranspose r).comp BilinCarrier.toVal),
       IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
         (-1 : K) (rSymmHom r) (rSkewHom r),
       ∀ a' b' : Module.Dual K A,
         tensorToHom r (rDualStar r a' b') = tensorToHom r a' * tensorToHom r b',
       ∀ a' b' : Module.Dual K A,
         (-tensorToHomTranspose r) (rDualStar r a' b') =
           (-tensorToHomTranspose r) a' * (-tensorToHomTranspose r) b'] := by
  tfae_have 1 ↔ 4 := by
    have h := isENYBESolution_iff_isBimoduleExtendedOOperator h2 hinv (-1 : K)
    rwa [show ((-1 : K) + 1) / 4 = 0 by norm_num,
      isENYBESolution_zero_mass_iff_isNYBESolution] at h
  tfae_have 4 ↔ 2 := isBimoduleExtendedOOperator_neg_one_iff_isOOperator_dualTwistedPlus h2 hinv
  tfae_have 4 ↔ 3 := isBimoduleExtendedOOperator_neg_one_iff_isOOperator_dualTwistedMinus h2 hinv
  tfae_have 2 ↔ 5 := by
    simp only [isOOperator_iff, LinearMap.comp_apply, BilinCarrier.toVal_apply,
      BilinCarrier.add_val, BilinCarrier.mul_val, BilinCarrier.transportAct_apply_val,
      bimoduleTwistedMulBilin_apply, one_smul, ← rDualStar_eq_dualTwistedPlus h2 hinv]
    exact ⟨fun h a' b' ↦ (h ⟨a'⟩ ⟨b'⟩).symm, fun h ⟨a'⟩ ⟨b'⟩ ↦ (h a' b').symm⟩
  tfae_have 3 ↔ 6 := by
    simp only [isOOperator_iff, LinearMap.comp_apply, BilinCarrier.toVal_apply,
      BilinCarrier.add_val, BilinCarrier.mul_val, BilinCarrier.transportAct_apply_val,
      bimoduleTwistedMulBilin_apply, one_smul, ← rDualStar_eq_dualTwistedMinus h2]
    exact ⟨fun h a' b' ↦ (h ⟨a'⟩ ⟨b'⟩).symm, fun h ⟨a'⟩ ⟨b'⟩ ↦ (h a' b').symm⟩
  tfae_finish

/-- Corollary 3.8 ((a) ↔ (b+)): NYBE vs weight-`1` $\mathcal{O}$-operator on `(A^*, ∘_+)`. -/
theorem isNYBESolution_iff_isOOperator_dualTwistedPlus (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsNYBESolution r ↔
      IsOOperator (dualTwistedLeftAct (-2 : K) (rSymmHom r))
        (dualTwistedRightAct (-2 : K) (rSymmHom r)) (1 : K)
        ((tensorToHom r).comp BilinCarrier.toVal) :=
  (isNYBESolution_tfae h2 hinv).out 1 2
/-- Corollary 3.8 ((a) ↔ (b-)): NYBE vs weight-`1` $\mathcal{O}$-operator on `(A^*, ∘_-)`. -/
theorem isNYBESolution_iff_isOOperator_dualTwistedMinus (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsNYBESolution r ↔
      IsOOperator (dualTwistedLeftAct (2 : K) (rSymmHom r))
        (dualTwistedRightAct (2 : K) (rSymmHom r)) (1 : K)
        ((-tensorToHomTranspose r).comp BilinCarrier.toVal) :=
  (isNYBESolution_tfae h2 hinv).out 1 3
/-- Corollary 3.8 ((a) ↔ (c)): NYBE vs mass-`-1` extended $\mathcal{O}$-operator. -/
theorem isNYBESolution_iff_isBimoduleExtendedOOperator_neg_one (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsNYBESolution r ↔
      IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (-1 : K) (rSymmHom r) (rSkewHom r) :=
  (isNYBESolution_tfae h2 hinv).out 1 4
/-- Corollary 3.8 ((a) ↔ (d+)): NYBE iff `tensorToHom r` preserves `rDualStar r`. -/
theorem isNYBESolution_iff_forall_rDualStar_pos (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsNYBESolution r ↔
      ∀ a' b' : Module.Dual K A,
        tensorToHom r (rDualStar r a' b') = tensorToHom r a' * tensorToHom r b' :=
  (isNYBESolution_tfae h2 hinv).out 1 5
/-- Corollary 3.8 ((a) ↔ (d-)): NYBE iff `-tensorToHomTranspose r` preserves `rDualStar r`. -/
theorem isNYBESolution_iff_forall_rDualStar_neg (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsNYBESolution r ↔
      ∀ a' b' : Module.Dual K A,
        (-tensorToHomTranspose r) (rDualStar r a' b') =
          (-tensorToHomTranspose r) a' * (-tensorToHomTranspose r) b' :=
  (isNYBESolution_tfae h2 hinv).out 1 6

/-- **Remark 3.9** (Hong–Bai–Guo): for skew-symmetric `r : A ⊗[K] A`, `r` solves NYBE iff
`tensorToHom r : A^* →ₗ[K] A` is a pure bimodule $\mathcal{O}$-operator. -/
theorem isNYBESolution_iff_isBimoduleOOperator_of_isSkewSymm {r : A ⊗[K] A}
    (hskew : IsSkewSymmTensor r) :
    IsNYBESolution r ↔
      IsBimoduleOOperator (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (tensorToHom r) :=
  isNYBESolution_iff_isBimoduleOOperator hskew
end Corollary38

/-! ### 7. Corollary 3.10: Post-Novikov structures from NYBE solutions -/

section Corollary310
section Ops
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- Third post-Novikov operation `a^* ⊙ b^* = -2 L_{A,\star}^*(β a^*) b^*` on `A^*` (Cor. 3.10). -/
def nybeDualCirc (r : A ⊗[K] A) : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A :=
  bimoduleTwistedMulBilin (dualRep (mulSymm K (A := A))) (-2 : K) (rSymmHom r)
/-- Left post-Novikov operation `a^* ◁ b^* = -R_A^*(r̂ b^*) a^*` on `A^*` (Cor. 3.10). -/
def nybeDualLhd (r : A ⊗[K] A) : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A :=
  ((-dualRep (mulRight K (A := A))).comp (tensorToHom r)).flip
/-- Right post-Novikov operation `a^* ▷ b^* = L_{A,\star}^*(r̂ a^*) b^*` on `A^*` (Cor. 3.10). -/
def nybeDualRhd (r : A ⊗[K] A) : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A :=
  (dualRep (mulSymm K (A := A))).comp (tensorToHom r)

/-- Pointwise evaluation of `nybeDualCirc`. -/
@[simp, grind =] theorem nybeDualCirc_apply (r : A ⊗[K] A) (a' b' : Module.Dual K A) :
    nybeDualCirc r a' b' = (-2 : K) • dualRep (mulSymm K (A := A)) (rSymmHom r a') b' := rfl
/-- Pointwise evaluation of `nybeDualLhd`. -/
@[simp, grind =] theorem nybeDualLhd_apply (r : A ⊗[K] A) (a' b' : Module.Dual K A) :
    nybeDualLhd r a' b' = -dualRep (mulRight K (A := A)) (tensorToHom r b') a' := by
  simp [nybeDualLhd]
/-- Pointwise evaluation of `nybeDualRhd`. -/
@[simp, grind =] theorem nybeDualRhd_apply (r : A ⊗[K] A) (a' b' : Module.Dual K A) :
    nybeDualRhd r a' b' = dualRep (mulSymm K (A := A)) (tensorToHom r a') b' := rfl

/-- Third compatible post-Novikov operation on `A` pushed forward along `hrEquiv` (Cor. 3.10). -/
def nybeInvCirc (r : A ⊗[K] A) (hrEquiv : Module.Dual K A ≃ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  (((nybeDualCirc r).compl₂ hrEquiv.symm.toLinearMap).compr₂ hrEquiv.toLinearMap).comp
    hrEquiv.symm.toLinearMap
/-- Left compatible post-Novikov operation on `A` pushed forward along `hrEquiv` (Cor. 3.10). -/
def nybeInvLhd (r : A ⊗[K] A) (hrEquiv : Module.Dual K A ≃ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  (((nybeDualLhd r).compl₂ hrEquiv.symm.toLinearMap).compr₂ hrEquiv.toLinearMap).comp
    hrEquiv.symm.toLinearMap
/-- Right compatible post-Novikov operation on `A` pushed forward along `hrEquiv` (Cor. 3.10). -/
def nybeInvRhd (r : A ⊗[K] A) (hrEquiv : Module.Dual K A ≃ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  (((nybeDualRhd r).compl₂ hrEquiv.symm.toLinearMap).compr₂ hrEquiv.toLinearMap).comp
    hrEquiv.symm.toLinearMap

/-- Pointwise formula for `nybeInvCirc` (Cor. 3.10). -/
@[simp, grind =] theorem nybeInvCirc_apply (r : A ⊗[K] A) (hrEquiv : Module.Dual K A ≃ₗ[K] A)
    (x y : A) : nybeInvCirc r hrEquiv x y =
      (-2 : K) • hrEquiv (dualRep (mulSymm K (A := A)) (rSymmHom r (hrEquiv.symm x))
        (hrEquiv.symm y)) := by simp [nybeInvCirc]
/-- Pointwise formula for `nybeInvLhd`. -/
@[simp, grind =] theorem nybeInvLhd_apply (r : A ⊗[K] A) (hrEquiv : Module.Dual K A ≃ₗ[K] A)
    (x y : A) : nybeInvLhd r hrEquiv x y =
      -hrEquiv (dualRep (mulRight K (A := A)) (tensorToHom r (hrEquiv.symm y))
        (hrEquiv.symm x)) := by simp [nybeInvLhd]
/-- Pointwise formula for `nybeInvRhd`. -/
@[simp, grind =] theorem nybeInvRhd_apply (r : A ⊗[K] A) (hrEquiv : Module.Dual K A ≃ₗ[K] A)
    (x y : A) : nybeInvRhd r hrEquiv x y =
      hrEquiv (dualRep (mulSymm K (A := A)) (tensorToHom r (hrEquiv.symm x))
        (hrEquiv.symm y)) := by simp [nybeInvRhd]

/-- Under `hrEquiv.toLinearMap = tensorToHom r`, `nybeInvLhd` simplifies to
`-hrEquiv (R_A^*(y) (hrEquiv⁻¹ x))` (Cor. 3.10). -/
theorem nybeInvLhd_apply_of_eq {r : A ⊗[K] A} {hrEquiv : Module.Dual K A ≃ₗ[K] A}
    (hrE : hrEquiv.toLinearMap = tensorToHom r) (x y : A) :
    nybeInvLhd r hrEquiv x y = -hrEquiv (dualRep (mulRight K (A := A)) y (hrEquiv.symm x)) := by
  rw [nybeInvLhd_apply, ← hrE, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
/-- Under `hrEquiv.toLinearMap = tensorToHom r`, `nybeInvRhd` simplifies to
`hrEquiv (L_{A,\star}^*(x) (hrEquiv⁻¹ y))` (Cor. 3.10). -/
theorem nybeInvRhd_apply_of_eq {r : A ⊗[K] A} {hrEquiv : Module.Dual K A ≃ₗ[K] A}
    (hrE : hrEquiv.toLinearMap = tensorToHom r) (x y : A) :
    nybeInvRhd r hrEquiv x y = hrEquiv (dualRep (mulSymm K (A := A)) x (hrEquiv.symm y)) := by
  rw [nybeInvRhd_apply, ← hrE, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
end Ops

section Theorems
variable {K A : Type*} [Field K] [LeftNovikovRing A] [LeftNovikovAlgebra K A]

/-- **Corollary 3.10 (Part 1)**: if `2 ≠ 0`, `r : A ⊗[K] A` solves NYBE, and `tensorSymmPart r` is
invariant, then `(nybeDualCirc r, nybeDualLhd r, nybeDualRhd r)` is a post-Novikov triple on
`Module.Dual K A`. -/
theorem isPostNovikovTriple_nybeDual (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hr : IsNYBESolution r) (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsPostNovikovTriple (nybeDualCirc r) (nybeDualLhd r) (nybeDualRhd r) := by
  let _ : IsBimoduleAlgebra (dualTwistedLeftAct (-2 : K) (rSymmHom r))
      (dualTwistedRightAct (-2 : K) (rSymmHom r)) :=
    isBimoduleAlgebra_dualTwistedAlg hinv (-2 : K)
  have hO : IsOOperator (dualTwistedLeftAct (-2 : K) (rSymmHom r))
      (dualTwistedRightAct (-2 : K) (rSymmHom r)) (1 : K)
      ((tensorToHom r).comp BilinCarrier.toVal) :=
    (isNYBESolution_iff_isOOperator_dualTwistedPlus h2 hinv).mp hr
  refine (isPostNovikovTriple_of_isOOperator hO).of_surjective_hom
    (f := BilinCarrier.toVal) ?_ (fun a' ↦ ⟨⟨a'⟩, rfl⟩)
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp [one_smul]

/-- **Corollary 3.10 (Part 2)**: if moreover `hrEquiv : Module.Dual K A ≃ₗ[K] A` represents
`tensorToHom r`, then `(nybeInvCirc r hrEquiv, nybeInvLhd r hrEquiv, nybeInvRhd r hrEquiv)` is a
compatible post-Novikov structure on `A`. -/
theorem isCompatiblePostNovikov_nybeInv (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hr : IsNYBESolution r) (hinv : IsInvariantTensor (tensorSymmPart r))
    {hrEquiv : Module.Dual K A ≃ₗ[K] A} (hrE : hrEquiv.toLinearMap = tensorToHom r) :
    IsCompatiblePostNovikov (nybeInvCirc r hrEquiv) (nybeInvLhd r hrEquiv)
      (nybeInvRhd r hrEquiv) := by
  refine ⟨(isPostNovikovTriple_nybeDual h2 hr hinv).of_equiv hrEquiv, fun x y ↦ ?_⟩
  have hO := (isNYBESolution_iff_isOOperator_dualTwistedPlus h2 hinv).mp hr
    ⟨hrEquiv.symm x⟩ ⟨hrEquiv.symm y⟩
  have happly : ∀ u : Module.Dual K A, tensorToHom r u = hrEquiv u := fun u ↦ by
    rw [← hrE, LinearEquiv.coe_toLinearMap]
  simp only [LinearMap.comp_apply, BilinCarrier.toVal_apply, BilinCarrier.add_val,
    BilinCarrier.mul_val, BilinCarrier.transportAct_apply_val, bimoduleTwistedMulBilin_apply,
    one_smul, happly, LinearEquiv.apply_symm_apply] at hO
  rw [hO, map_add, map_add, map_smul, nybeInvRhd_apply_of_eq hrE, nybeInvLhd_apply_of_eq hrE,
    nybeInvCirc_apply]
  simp only [LinearMap.neg_apply, map_neg]
end Theorems

section NonVacuity
universe u

private def nilp2DMulBilin (K : Type u) [Field K] : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun x y : K × K ↦ (x.2 * y.2, 0))
    (fun _ _ _ ↦ Prod.ext (by simp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp; ring) (by simp))

private abbrev Nilp2D (K : Type u) [Field K] := BilinCarrier (nilp2DMulBilin K)

/-- **Non-vacuity witness for Section 3.1**: over any field `K` with `2 ≠ 0`, there exist a
non-trivial $2$-dimensional left Novikov `K`-algebra `A`, a non-symmetric non-skew-symmetric
NYBE solution `r : A ⊗[K] A` with invariant symmetric part, and `hrEquiv : A^* ≃ₗ[K] A`
representing `tensorToHom r`, yielding a compatible post-Novikov structure on `A` (Cor. 3.10). -/
theorem exists_nonSkew_invertible_nybeSolution {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) :
    ∃ (A : Type u) (_ : LeftNovikovRing A) (_ : LeftNovikovAlgebra K A) (r : A ⊗[K] A)
      (hrEquiv : Module.Dual K A ≃ₗ[K] A),
      (∃ a b : A, a * b ≠ 0) ∧ tensorSymmPart r ≠ 0 ∧ tensorSkewPart r ≠ 0 ∧
      IsInvariantTensor (tensorSymmPart r) ∧ IsNYBESolution r ∧
      hrEquiv.toLinearMap = tensorToHom r ∧
      IsCompatiblePostNovikov (nybeInvCirc r hrEquiv) (nybeInvLhd r hrEquiv)
        (nybeInvRhd r hrEquiv) := by
  let hNR : LeftNovikovRing (Nilp2D K) :=
    { assoc_symm' := fun x y z ↦ BilinCarrier.ext <| Prod.ext
        (by simp [associator_apply, nilp2DMulBilin]) (by simp [associator_apply, nilp2DMulBilin])
      mul_right_comm' := fun x y z ↦ BilinCarrier.ext <| Prod.ext
        (by simp [nilp2DMulBilin]) (by simp [nilp2DMulBilin]) }
  let hNA : @LeftNovikovAlgebra K (Nilp2D K) _ hNR :=
    { smul_assoc := smul_mul_assoc, smul_comm := fun c x y ↦ (mul_smul_comm c x y).symm }
  let e₁ : Nilp2D K := ⟨(1, 0)⟩
  let e₂ : Nilp2D K := ⟨(0, 1)⟩
  let p₁ : Module.Dual K (Nilp2D K) := ⟨⟨fun x ↦ x.val.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let p₂ : Module.Dual K (Nilp2D K) := ⟨⟨fun x ↦ x.val.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let r : Nilp2D K ⊗[K] Nilp2D K := e₁ ⊗ₜ[K] e₂ - e₂ ⊗ₜ[K] e₁ + e₁ ⊗ₜ[K] e₁
  have hsymmEq : tensorSymmPart r = e₁ ⊗ₜ[K] e₁ := by
    rw [tensorSymmPart_def, show r + tensorSwap K (Nilp2D K) (Nilp2D K) r = (2 : K) • (e₁ ⊗ₜ[K] e₁)
      by simp only [r, map_add, map_sub, tensorSwap_tmul, two_smul]; abel, inv_smul_smul₀ h2]
  have hskewEq : tensorSkewPart r = e₁ ⊗ₜ[K] e₂ - e₂ ⊗ₜ[K] e₁ := by
    rw [tensorSkewPart_def, show r - tensorSwap K (Nilp2D K) (Nilp2D K) r =
      (2 : K) • (e₁ ⊗ₜ[K] e₂ - e₂ ⊗ₜ[K] e₁) by
        simp only [r, map_add, map_sub, tensorSwap_tmul, two_smul]; abel, inv_smul_smul₀ h2]
  have he1 : ∀ x : Nilp2D K, x * e₁ = 0 ∧ e₁ * x = 0 := fun x ↦
    ⟨BilinCarrier.ext <| Prod.ext (mul_zero _) rfl, BilinCarrier.ext <| Prod.ext (zero_mul _) rfl⟩
  have he22 : e₂ * e₂ = e₁ := BilinCarrier.ext <| Prod.ext (one_mul 1) rfl
  have hsymm : ∀ x : Nilp2D K, LeftNovikovRing.symmMul x e₁ = 0 ∧
      LeftNovikovRing.symmMul e₁ x = 0 := fun x ↦
    ⟨by simp [LeftNovikovRing.symmMul_def, (he1 x).1, (he1 x).2],
     by simp [LeftNovikovRing.symmMul_def, (he1 x).1, (he1 x).2]⟩
  have hsymm22 : LeftNovikovRing.symmMul e₂ e₂ = e₁ + e₁ := by
    rw [LeftNovikovRing.symmMul_def, he22]
  have hinv : IsInvariantTensor (tensorSymmPart r) := fun a ↦ by
    rw [hsymmEq, novikovCoboundary_tmul, (he1 a).1, (hsymm a).1, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  have hr : IsNYBESolution r := by
    rw [isNYBESolution_iff, nybeTensor_def]
    simp only [r, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, legMul1323_tmul,
      legSymm1223_tmul, legMul1312_tmul, (he1 e₁).1, (he1 e₂).1, (he1 e₂).2, he22,
      (hsymm e₁).1, (hsymm e₂).1, (hsymm e₂).2, hsymm22, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  let hrEquiv : Module.Dual K (Nilp2D K) ≃ₗ[K] Nilp2D K :=
    { toFun := fun f ↦ ⟨(f e₁ - f e₂, f e₁)⟩
      invFun := fun a ↦ a.val.2 • p₁ + (a.val.2 - a.val.1) • p₂
      map_add' := fun f g ↦ BilinCarrier.ext <| Prod.ext (by simp; ring) rfl
      map_smul' := fun c f ↦ BilinCarrier.ext <| Prod.ext (by simp; ring) rfl
      left_inv := fun f ↦ by
        ext ⟨⟨x₁, x₂⟩⟩
        have hdecomp : (⟨(x₁, x₂)⟩ : Nilp2D K) = x₁ • e₁ + x₂ • e₂ :=
          BilinCarrier.ext <| Prod.ext (by simp [e₁, e₂]) (by simp [e₁, e₂])
        conv_rhs => rw [hdecomp, map_add, map_smul, map_smul]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, p₁, p₂, LinearMap.coe_mk,
          AddHom.coe_mk, smul_eq_mul]; ring
      right_inv := fun ⟨⟨x₁, x₂⟩⟩ ↦ BilinCarrier.ext <| Prod.ext
        (by simp [p₁, p₂, e₁, e₂]) (by simp [p₁, p₂, e₁]) }
  have hrE : hrEquiv.toLinearMap = tensorToHom r := by
    ext f
    · change f e₁ - f e₂ = (tensorToHom r f).val.1; simp [r, e₁, e₂]; ring
    · change f e₁ = (tensorToHom r f).val.2; simp [r, e₁, e₂]
  refine ⟨Nilp2D K, hNR, hNA, r, hrEquiv, ⟨e₂, e₂, fun h ↦ one_ne_zero (α := K) ?_⟩,
    fun h ↦ one_ne_zero (α := K) ?_, fun h ↦ one_ne_zero (α := K) ?_, hinv, hr, hrE,
    isCompatiblePostNovikov_nybeInv h2 hr hinv hrE⟩
  · exact congrArg (fun a : Nilp2D K ↦ a.val.1) (he22.symm.trans h)
  · simpa [p₁, e₁] using congrArg (pairDualEval p₁ p₁) (hsymmEq.symm.trans h)
  · simpa [p₁, p₂, e₁, e₂] using congrArg (pairDualEval p₁ p₂) (hskewEq.symm.trans h)
end NonVacuity
end Corollary310

end Papers.arxiv_2505_20735
