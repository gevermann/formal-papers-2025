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

public import Papers.arxiv_2505_20735.SemidirectEmbedding
public import Papers.arxiv_2505_20735.TensorENYBE

/-!
# Semidirect ENYBE/NYBE Equivalences, Rota–Baxter Constructions, and Counterexample

Formalization of Section 3.3 Corollary 3.17 of Jianfeng Yu and Yanyong Hong,
*Extended $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras*,
`arXiv:2505.20735v1` (`Extended_O-operator-5-26-new.tex`,
lines 2638–2682):

1. **Symmetric/skew decomposition and sign invariance**:
   exact formulas for `tensorSymmPart`, `tensorSkewPart`, `rSymmHom`, and `rSkewHom` on
   `semidirectLiftSkewTensor lA rA α ± semidirectLiftSymmTensor lA rA β`, together with sign
   invariance of `IsBalancedBimoduleHom` and `IsBimoduleExtendedOOperator` under `β ↦ -β`.
2. **Corollary 3.17(i)(a)**: equivalence between weight-$0$ extended $\mathcal{O}$-operators of
   mass `(\kappa, 0)` and ENYBE solutions of mass `(\kappa + 1) / 4` in
   `DualBimoduleSemidirect lA rA` (`isBimoduleExtendedOOperator_iff_isENYBESolution_semidirect_add`,
   `isBimoduleExtendedOOperator_iff_isENYBESolution_semidirect_sub`).
3. **Corollary 3.17(i)(b)** (including Hong–Bai–Guo 2023 Theorem 3.29): equivalence between
   weight-$0$ $\mathcal{O}$-operators (and weight-$0$ Rota–Baxter operators) and skew-symmetric
   NYBE solutions (`isBimoduleOOperator_iff_isNYBESolution_semidirectLiftSkewTensor`,
   `isRotaBaxterOperator_zero_iff_isNYBESolution_coadjoint`).
4. **Corollary 3.17(i)(c)**: mass-`(-1, 0)` NYBE specialization
   (`isBimoduleExtendedOOperator_neg_one_iff_isNYBESolution_semidirect_add`,
   `isBimoduleExtendedOOperator_neg_one_iff_isNYBESolution_semidirect_sub`).
5. **Corollary 3.17(ii)(a)**: Baxter operators on `A` vs NYBE solutions in
   `CoadjointSemidirect K A` (`isBaxterOperator_iff_isNYBESolution_coadjoint_add`,
   `isBaxterOperator_iff_isNYBESolution_coadjoint_sub`).
6. **Corollary 3.17(ii)(b) (repaired) & counterexample**: nonzero-weight Rota–Baxter equivalence
   with the corrected second tensor `(2 / lam) • (𝒯 - τ 𝒯) - 2 • τ ι`
   (`isRotaBaxterOperator_iff_isNYBESolution_coadjoint_repaired`), and an explicit counterexample
   on `A = ℚ`, `lam = 1`, `T = -id` showing that the unswapped second tensor
   `(2 / lam) • (𝒯 - τ 𝒯) - 2 • ι` fails NYBE (`counterexample_cor_gN_minus_two_id`).
7. **Intended-domain non-vacuity witness**: instantiation of Corollary 3.17(ii)(a) on
   `BaiMeng2D ℚ` with `baiMengBaxter ℚ` producing explicit non-skew, non-symmetric NYBE solutions
   in `CoadjointSemidirect ℚ (BaiMeng2D ℚ)`.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra
open scoped TensorProduct

/-! ### 1. Symmetric/skew decomposition and extension-sign invariance -/

section SignInvariance

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Negating `β` preserves and reflects `IsBalanced lA rA β`. -/
theorem isBalanced_neg_iff {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A} :
    IsBalanced lA rA (-β) ↔ IsBalanced lA rA β := by
  simp only [isBalanced_iff, LinearMap.neg_apply, map_neg, neg_inj]

/-- Negating `β` preserves and reflects `IsAInvariant lA rA κ β`. -/
theorem isAInvariant_neg_iff {lA rA : A →ₗ[R] Module.End R V} {κ : R} {β : V →ₗ[R] A} :
    IsAInvariant lA rA κ (-β) ↔ IsAInvariant lA rA κ β := by
  simp only [isAInvariant_iff, LinearMap.neg_apply, mul_neg, neg_mul, smul_neg, neg_inj]

/-- Negating `β` preserves and reflects `IsBalancedBimoduleHom lA rA β`. -/
theorem isBalancedBimoduleHom_neg_iff [SMulCommClass R A A] [IsScalarTower R A A]
    {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A} :
    IsBalancedBimoduleHom lA rA (-β) ↔ IsBalancedBimoduleHom lA rA β := by
  simp only [isBalancedBimoduleHom_iff, isBalanced_neg_iff, isBimoduleHom_iff,
    LinearMap.neg_apply, LinearMap.mul_apply', LinearMap.flip_apply, mul_neg, neg_mul, neg_inj]

/-- Negating the extension `β` leaves `IsBimoduleExtendedOOperator lA rA κ β α` unchanged. -/
theorem isBimoduleExtendedOOperator_neg_ext_iff {lA rA : A →ₗ[R] Module.End R V}
    {κ : R} {β α : V →ₗ[R] A} :
    IsBimoduleExtendedOOperator lA rA κ (-β) α ↔ IsBimoduleExtendedOOperator lA rA κ β α := by
  simp only [isBimoduleExtendedOOperator_iff, isBalanced_neg_iff, isAInvariant_neg_iff,
    LinearMap.neg_apply, neg_mul_neg]

end SignInvariance

section TensorDecomposition

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Symmetric part of `semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β`. -/
theorem tensorSymmPart_semidirectLiftSkewTensor_add_symm (h2 : (2 : K) ≠ 0)
    (lA rA : A →ₗ[K] Module.End K V) (α β : V →ₗ[K] A) :
    tensorSymmPart (semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β) =
      semidirectLiftSymmTensor lA rA β := by
  rw [tensorSymmPart_add,
    tensorSymmPart_eq_zero_of_isSkewSymm (isSkewSymmTensor_semidirectLiftSkewTensor lA rA α),
    zero_add,
    tensorSymmPart_eq_self_of_isSymm h2 (isSymmTensor_semidirectLiftSymmTensor lA rA β)]

/-- Skew-symmetric part of `semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β`. -/
theorem tensorSkewPart_semidirectLiftSkewTensor_add_symm (h2 : (2 : K) ≠ 0)
    (lA rA : A →ₗ[K] Module.End K V) (α β : V →ₗ[K] A) :
    tensorSkewPart (semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β) =
      semidirectLiftSkewTensor lA rA α := by
  rw [tensorSkewPart_add,
    tensorSkewPart_eq_self_of_isSkewSymm h2 (isSkewSymmTensor_semidirectLiftSkewTensor lA rA α),
    tensorSkewPart_eq_zero_of_isSymm (isSymmTensor_semidirectLiftSymmTensor lA rA β), add_zero]

/-- Symmetric part of `semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β`. -/
@[simp] theorem tensorSymmPart_semidirectLiftSkewTensor_sub_symm (h2 : (2 : K) ≠ 0)
    (lA rA : A →ₗ[K] Module.End K V) (α β : V →ₗ[K] A) :
    tensorSymmPart (semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β) =
      -semidirectLiftSymmTensor lA rA β := by
  rw [sub_eq_add_neg, tensorSymmPart_add, tensorSymmPart_neg,
    tensorSymmPart_eq_zero_of_isSkewSymm (isSkewSymmTensor_semidirectLiftSkewTensor lA rA α),
    zero_add,
    tensorSymmPart_eq_self_of_isSymm h2 (isSymmTensor_semidirectLiftSymmTensor lA rA β)]

/-- Skew-symmetric part of `semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β`. -/
@[simp] theorem tensorSkewPart_semidirectLiftSkewTensor_sub_symm (h2 : (2 : K) ≠ 0)
    (lA rA : A →ₗ[K] Module.End K V) (α β : V →ₗ[K] A) :
    tensorSkewPart (semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β) =
      semidirectLiftSkewTensor lA rA α := by
  rw [sub_eq_add_neg, tensorSkewPart_add, tensorSkewPart_neg,
    tensorSkewPart_eq_self_of_isSkewSymm h2 (isSkewSymmTensor_semidirectLiftSkewTensor lA rA α),
    tensorSkewPart_eq_zero_of_isSymm (isSymmTensor_semidirectLiftSymmTensor lA rA β), neg_zero,
    add_zero]

/-- Symmetric contraction of `semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β`
equals `semidirectLiftSymmOp lA rA β`. -/
@[simp] theorem rSymmHom_semidirectLiftSkewTensor_add_symm (h2 : (2 : K) ≠ 0)
    (lA rA : A →ₗ[K] Module.End K V) (α β : V →ₗ[K] A) :
    rSymmHom (semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β) =
      semidirectLiftSymmOp lA rA β := by
  rw [rSymmHom_def, tensorSymmPart_semidirectLiftSkewTensor_add_symm h2,
    tensorToHom_semidirectLiftSymmTensor]

/-- Skew-symmetric contraction of
`semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β` equals
`semidirectLiftSkewOp lA rA α`. -/
@[simp] theorem rSkewHom_semidirectLiftSkewTensor_add_symm (h2 : (2 : K) ≠ 0)
    (lA rA : A →ₗ[K] Module.End K V) (α β : V →ₗ[K] A) :
    rSkewHom (semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β) =
      semidirectLiftSkewOp lA rA α := by
  rw [rSkewHom_def, tensorSkewPart_semidirectLiftSkewTensor_add_symm h2,
    tensorToHom_semidirectLiftSkewTensor]

/-- Symmetric contraction of `semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β`
equals `-semidirectLiftSymmOp lA rA β`. -/
@[simp] theorem rSymmHom_semidirectLiftSkewTensor_sub_symm (h2 : (2 : K) ≠ 0)
    (lA rA : A →ₗ[K] Module.End K V) (α β : V →ₗ[K] A) :
    rSymmHom (semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β) =
      -semidirectLiftSymmOp lA rA β := by
  rw [rSymmHom_def, tensorSymmPart_semidirectLiftSkewTensor_sub_symm h2, map_neg,
    tensorToHom_semidirectLiftSymmTensor]

/-- Skew-symmetric contraction of
`semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β` equals
`semidirectLiftSkewOp lA rA α`. -/
@[simp] theorem rSkewHom_semidirectLiftSkewTensor_sub_symm (h2 : (2 : K) ≠ 0)
    (lA rA : A →ₗ[K] Module.End K V) (α β : V →ₗ[K] A) :
    rSkewHom (semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β) =
      semidirectLiftSkewOp lA rA α := by
  rw [rSkewHom_def, tensorSkewPart_semidirectLiftSkewTensor_sub_symm h2,
    tensorToHom_semidirectLiftSkewTensor]

end TensorDecomposition

/-! ### 2. Corollary 3.17(i): Semidirect ENYBE and NYBE equivalences -/

section Corollary317PartI

variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- **Corollary 3.17(i)(a) (`+` sign)**: when `2 ≠ 0` and `β : V →ₗ[K] A` is a
balanced `A`-bimodule homomorphism, `α` is an extended $\mathcal{O}$-operator of weight `0` with
extension `β` of mass `(κ, 0)` on `A` associated to `(V, lA, rA)` if and only if
`semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β` solves ENYBE of mass
`(κ + 1) / 4` in `DualBimoduleSemidirect lA rA`. -/
theorem isBimoduleExtendedOOperator_iff_isENYBESolution_semidirect_add (h2 : (2 : K) ≠ 0)
    {lA rA : A →ₗ[K] Module.End K V} {β : V →ₗ[K] A} (hβ : IsBalancedBimoduleHom lA rA β)
    (κ : K) (α : V →ₗ[K] A) :
    IsBimoduleExtendedOOperator lA rA κ β α ↔
      IsENYBESolution ((κ + 1) / 4)
        (semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β) := by
  have hinv : IsInvariantTensor
      (tensorSymmPart (semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β)) := by
    rw [tensorSymmPart_semidirectLiftSkewTensor_add_symm h2]
    exact (isInvariantTensor_semidirectLiftSymmTensor_iff lA rA β).mpr hβ
  rw [isENYBESolution_iff_isBimoduleExtendedOOperator h2 hinv κ,
    rSymmHom_semidirectLiftSkewTensor_add_symm h2, rSkewHom_semidirectLiftSkewTensor_add_symm h2]
  exact isBimoduleExtendedOOperator_semidirectLiftSkewOp_iff_of_isBalancedBimoduleHom lA rA κ β α hβ

/-- **Corollary 3.17(i)(a) (`-` sign)**: when `2 ≠ 0` and `β : V →ₗ[K] A` is a
balanced `A`-bimodule homomorphism, `α` is an extended $\mathcal{O}$-operator of weight `0` with
extension `β` of mass `(κ, 0)` on `A` associated to `(V, lA, rA)` if and only if
`semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β` solves ENYBE of mass
`(κ + 1) / 4` in `DualBimoduleSemidirect lA rA`. -/
theorem isBimoduleExtendedOOperator_iff_isENYBESolution_semidirect_sub (h2 : (2 : K) ≠ 0)
    {lA rA : A →ₗ[K] Module.End K V} {β : V →ₗ[K] A} (hβ : IsBalancedBimoduleHom lA rA β)
    (κ : K) (α : V →ₗ[K] A) :
    IsBimoduleExtendedOOperator lA rA κ β α ↔
      IsENYBESolution ((κ + 1) / 4)
        (semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β) := by
  rw [sub_eq_add_neg, ← map_neg (semidirectLiftSymmTensor lA rA),
    ← isBimoduleExtendedOOperator_neg_ext_iff]
  exact isBimoduleExtendedOOperator_iff_isENYBESolution_semidirect_add h2
    (isBalancedBimoduleHom_neg_iff.mpr hβ) κ α

/-- **Corollary 3.17(i)(b) (Hong–Bai–Guo Theorem 3.29)**: over any field `K`
(including characteristic `2`), `α : V →ₗ[K] A` is a weight-$0$ $\mathcal{O}$-operator associated
to `(V, lA, rA)` if and only if `semidirectLiftSkewTensor lA rA α` solves NYBE in
`DualBimoduleSemidirect lA rA` (where it is always skew-symmetric by
`isSkewSymmTensor_semidirectLiftSkewTensor`). -/
theorem isBimoduleOOperator_iff_isNYBESolution_semidirectLiftSkewTensor
    (lA rA : A →ₗ[K] Module.End K V) (α : V →ₗ[K] A) :
    IsBimoduleOOperator lA rA α ↔ IsNYBESolution (semidirectLiftSkewTensor lA rA α) := by
  rw [isBimoduleOOperator_semidirectLiftSkewOp_iff, ← tensorToHom_semidirectLiftSkewTensor,
    ← isNYBESolution_iff_isBimoduleOOperator_of_isSkewSymm
      (isSkewSymmTensor_semidirectLiftSkewTensor lA rA α)]

/-- Skew-symmetric bundle form of Corollary 3.17(i)(b): `α` is a weight-$0$ $\mathcal{O}$-operator
iff `semidirectLiftSkewTensor lA rA α` is a skew-symmetric solution of NYBE. -/
theorem isBimoduleOOperator_iff_isSkewSymm_and_isNYBESolution_semidirectLiftSkewTensor
    (lA rA : A →ₗ[K] Module.End K V) (α : V →ₗ[K] A) :
    IsBimoduleOOperator lA rA α ↔
      IsSkewSymmTensor (semidirectLiftSkewTensor lA rA α) ∧
        IsNYBESolution (semidirectLiftSkewTensor lA rA α) :=
  ⟨fun h ↦ ⟨isSkewSymmTensor_semidirectLiftSkewTensor lA rA α,
      (isBimoduleOOperator_iff_isNYBESolution_semidirectLiftSkewTensor lA rA α).mp h⟩,
    fun h ↦ (isBimoduleOOperator_iff_isNYBESolution_semidirectLiftSkewTensor lA rA α).mpr h.2⟩

/-- **Corollary 3.17(i)(c) (`+` sign)**: mass-`(-1, 0)` specialization of
Corollary 3.17(i)(a) yielding NYBE solutions in `DualBimoduleSemidirect lA rA`. -/
theorem isBimoduleExtendedOOperator_neg_one_iff_isNYBESolution_semidirect_add (h2 : (2 : K) ≠ 0)
    {lA rA : A →ₗ[K] Module.End K V} {β : V →ₗ[K] A} (hβ : IsBalancedBimoduleHom lA rA β)
    (α : V →ₗ[K] A) :
    IsBimoduleExtendedOOperator lA rA (-1 : K) β α ↔
      IsNYBESolution (semidirectLiftSkewTensor lA rA α + semidirectLiftSymmTensor lA rA β) := by
  have h := isBimoduleExtendedOOperator_iff_isENYBESolution_semidirect_add h2 hβ (-1 : K) α
  rwa [show ((-1 : K) + 1) / 4 = 0 by norm_num,
    isENYBESolution_zero_mass_iff_isNYBESolution] at h

/-- **Corollary 3.17(i)(c) (`-` sign)**: mass-`(-1, 0)` specialization of
Corollary 3.17(i)(a) yielding NYBE solutions in `DualBimoduleSemidirect lA rA`. -/
theorem isBimoduleExtendedOOperator_neg_one_iff_isNYBESolution_semidirect_sub (h2 : (2 : K) ≠ 0)
    {lA rA : A →ₗ[K] Module.End K V} {β : V →ₗ[K] A} (hβ : IsBalancedBimoduleHom lA rA β)
    (α : V →ₗ[K] A) :
    IsBimoduleExtendedOOperator lA rA (-1 : K) β α ↔
      IsNYBESolution (semidirectLiftSkewTensor lA rA α - semidirectLiftSymmTensor lA rA β) := by
  have h := isBimoduleExtendedOOperator_iff_isENYBESolution_semidirect_sub h2 hβ (-1 : K) α
  rwa [show ((-1 : K) + 1) / 4 = 0 by norm_num,
    isENYBESolution_zero_mass_iff_isNYBESolution] at h

end Corollary317PartI

/-! ### 3. Corollary 3.17(i)(b) (weight-`0` Rota–Baxter) and Corollary 3.17(ii) -/

section BaxterBridge

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- On `(A, L_A, R_A)`, `IsBaxterOperator α` coincides with being a pure-bimodule extended
$\mathcal{O}$-operator with extension `LinearMap.id` of mass `-1`. -/
theorem isBaxterOperator_iff_isBimoduleExtendedOOperator_id (α : Module.End R A) :
    IsBaxterOperator α ↔
      IsBimoduleExtendedOOperator (mulLeft R (A := A)) (mulRight R (A := A)) (-1 : R)
        LinearMap.id α := by
  simp only [isBaxterOperator_iff, isBimoduleExtendedOOperator_iff, isBalanced_id, isAInvariant_id,
    true_and, LinearMap.mul_apply', LinearMap.flip_apply, LinearMap.id_coe, id_eq, neg_one_smul]

end BaxterBridge

section RotaBaxterNormalization

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- Weight normalization between Rota–Baxter operators of nonzero weight `lam` and Baxter operators:
`T` is a Rota–Baxter operator of weight `lam ≠ 0` iff `(2 / lam) • T + id` is a Baxter operator. -/
theorem isRotaBaxterOperator_iff_isBaxterOperator_scale_add_id (h2 : (2 : K) ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (T : Module.End K A) :
    IsRotaBaxterOperator K lam T ↔ IsBaxterOperator ((2 / lam) • T + LinearMap.id) := by
  rw [isBaxterOperator_iff_isRotaBaxter_sub_id, add_sub_cancel_right,
    ← isOOperator_self_iff_isRotaBaxterOperator, ← isOOperator_self_iff_isRotaBaxterOperator]
  constructor
  · intro hT
    simpa only [div_mul_cancel₀ _ hlam] using hT.smul (2 / lam)
  · intro hS
    have hmul : (lam / 2) * (2 / lam) = (1 : K) := by field_simp [h2, hlam]
    simpa only [div_mul_cancel₀ _ h2, smul_smul, hmul, one_smul] using hS.smul (lam / 2)

/-- Sign-flipped weight normalization: `T` is a Rota–Baxter operator of weight `-lam` (`lam ≠ 0`)
iff `(2 / lam) • T - id` is a Baxter operator. -/
theorem isRotaBaxterOperator_neg_iff_isBaxterOperator_scale_sub_id (h2 : (2 : K) ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (T : Module.End K A) :
    IsRotaBaxterOperator K (-lam) T ↔ IsBaxterOperator ((2 / lam) • T - LinearMap.id) := by
  rw [isBaxterOperator_iff_isRotaBaxter_add_id, sub_add_cancel,
    ← isOOperator_self_iff_isRotaBaxterOperator, ← isOOperator_self_iff_isRotaBaxterOperator]
  constructor
  · intro hT
    have hmul : (2 / lam) * (-lam) = (-2 : K) := by field_simp [hlam]
    simpa only [hmul] using hT.smul (2 / lam)
  · intro hS
    have hmul : (lam / 2) * (2 / lam) = (1 : K) := by field_simp [h2, hlam]
    have hw : (lam / 2) * (-2 : K) = -lam := by field_simp [h2]
    simpa only [hw, smul_smul, hmul, one_smul] using hS.smul (lam / 2)

end RotaBaxterNormalization

section CoadjointCor317

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [Module.Finite K A]

/-- **Corollary 3.17(i)(b) (weight-$0$ Rota–Baxter specialization)**: a linear endomorphism `T` of
a finite-dimensional algebra `A` is a Rota–Baxter operator of weight `0` iff
`semidirectLiftSkewTensor (mulLeft K) (mulRight K) T` solves NYBE in `CoadjointSemidirect K A`. -/
theorem isRotaBaxterOperator_zero_iff_isNYBESolution_coadjoint (T : Module.End K A) :
    IsRotaBaxterOperator K (0 : K) T ↔
      IsNYBESolution (semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A)) T) := by
  rw [← isOOperator_self_iff_isRotaBaxterOperator, isOOperator_zero_weight_iff_isBimoduleOOperator]
  exact isBimoduleOOperator_iff_isNYBESolution_semidirectLiftSkewTensor (mulLeft K) (mulRight K) T

/-- Skew-symmetric bundle form of the weight-$0$ Rota–Baxter specialization of Corollary 3.17(i)(b)
in `CoadjointSemidirect K A`. -/
theorem isRotaBaxterOperator_zero_iff_isSkewSymm_and_isNYBESolution_coadjoint (T : Module.End K A) :
    IsRotaBaxterOperator K (0 : K) T ↔
      IsSkewSymmTensor (semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A)) T) ∧
        IsNYBESolution (semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A)) T) :=
  ⟨fun h ↦ ⟨isSkewSymmTensor_semidirectLiftSkewTensor (mulLeft K) (mulRight K) T,
      (isRotaBaxterOperator_zero_iff_isNYBESolution_coadjoint T).mp h⟩,
    fun h ↦ (isRotaBaxterOperator_zero_iff_isNYBESolution_coadjoint T).mpr h.2⟩

/-- **Corollary 3.17(ii)(a) (`+` sign)**: when `2 ≠ 0` and `A` is
finite-dimensional, `α : Module.End K A` is a Baxter operator iff
`semidirectLiftSkewTensor (mulLeft K) (mulRight K) α + semidirectLiftSymmTensor (mulLeft K)
(mulRight K) LinearMap.id` solves NYBE in `CoadjointSemidirect K A`. -/
theorem isBaxterOperator_iff_isNYBESolution_coadjoint_add (h2 : (2 : K) ≠ 0)
    (α : Module.End K A) :
    IsBaxterOperator α ↔
      IsNYBESolution
        (semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A)) α +
          semidirectLiftSymmTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id) := by
  rw [isBaxterOperator_iff_isBimoduleExtendedOOperator_id]
  exact isBimoduleExtendedOOperator_neg_one_iff_isNYBESolution_semidirect_add h2
    isBalancedBimoduleHom_id α

/-- **Corollary 3.17(ii)(a) (`-` sign)**: when `2 ≠ 0` and `A` is
finite-dimensional, `α : Module.End K A` is a Baxter operator iff
`semidirectLiftSkewTensor (mulLeft K) (mulRight K) α - semidirectLiftSymmTensor (mulLeft K)
(mulRight K) LinearMap.id` solves NYBE in `CoadjointSemidirect K A`. -/
theorem isBaxterOperator_iff_isNYBESolution_coadjoint_sub (h2 : (2 : K) ≠ 0)
    (α : Module.End K A) :
    IsBaxterOperator α ↔
      IsNYBESolution
        (semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A)) α -
          semidirectLiftSymmTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id) := by
  rw [isBaxterOperator_iff_isBimoduleExtendedOOperator_id]
  exact isBimoduleExtendedOOperator_neg_one_iff_isNYBESolution_semidirect_sub h2
    isBalancedBimoduleHom_id α

/-- Tensor expansion for the `+` sign in Corollary 3.17(ii)(b):
`((2 / lam) • T + id)_- + id_+ = (2 / lam) • (𝒯 - τ 𝒯) + 2 • ι`. -/
theorem semidirectLiftSkewTensor_scale_add_id_add_symm_id (lam : K) (T : Module.End K A) :
    let 𝒯 := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) T
    let ι := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id
    semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A))
        ((2 / lam) • T + LinearMap.id) +
      semidirectLiftSymmTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id =
      (2 / lam) • (𝒯 - tensorSwap K _ _ 𝒯) + (2 : K) • ι := by
  intro 𝒯 ι
  rw [map_add, map_smul, semidirectLiftSkewTensor_def, semidirectLiftSkewTensor_def,
    semidirectLiftSymmTensor_def, two_smul]
  abel

/-- Tensor expansion for the `-` sign in Corollary 3.17(ii)(b):
`((2 / lam) • T + id)_- - id_+ = (2 / lam) • (𝒯 - τ 𝒯) - 2 • τ ι`. -/
theorem semidirectLiftSkewTensor_scale_add_id_sub_symm_id (lam : K) (T : Module.End K A) :
    let 𝒯 := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) T
    let ι := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id
    semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A))
        ((2 / lam) • T + LinearMap.id) -
      semidirectLiftSymmTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id =
      (2 / lam) • (𝒯 - tensorSwap K _ _ 𝒯) - (2 : K) • tensorSwap K _ _ ι := by
  intro 𝒯 ι
  rw [map_add, map_smul, semidirectLiftSkewTensor_def, semidirectLiftSkewTensor_def,
    semidirectLiftSymmTensor_def, two_smul]
  abel

/-- Tensor expansion showing that the unswapped second tensor
`(2 / lam) • (𝒯 - τ 𝒯) - 2 • ι` equals `((2 / lam) • T - id)_- - id_+`. -/
theorem semidirectLiftSkewTensor_scale_sub_id_sub_symm_id (lam : K) (T : Module.End K A) :
    let 𝒯 := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) T
    let ι := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id
    semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A))
        ((2 / lam) • T - LinearMap.id) -
      semidirectLiftSymmTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id =
      (2 / lam) • (𝒯 - tensorSwap K _ _ 𝒯) - (2 : K) • ι := by
  intro 𝒯 ι
  rw [map_sub, map_smul, semidirectLiftSkewTensor_def, semidirectLiftSkewTensor_def,
    semidirectLiftSymmTensor_def, two_smul]
  abel

/-- **Corollary 3.17(ii)(b) (first tensor)**: for `2 ≠ 0` and `lam ≠ 0`, `T` is a
Rota–Baxter operator of weight `lam` iff `(2 / lam) • (𝒯 - τ 𝒯) + 2 • ι` solves NYBE in
`CoadjointSemidirect K A`. -/
theorem isRotaBaxterOperator_iff_isNYBESolution_coadjoint_add_two_id (h2 : (2 : K) ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (T : Module.End K A) :
    let 𝒯 := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) T
    let ι := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id
    IsRotaBaxterOperator K lam T ↔
      IsNYBESolution ((2 / lam) • (𝒯 - tensorSwap K _ _ 𝒯) + (2 : K) • ι) := by
  dsimp only
  rw [isRotaBaxterOperator_iff_isBaxterOperator_scale_add_id h2 hlam,
    isBaxterOperator_iff_isNYBESolution_coadjoint_add h2,
    semidirectLiftSkewTensor_scale_add_id_add_symm_id]

/-- **Corollary 3.17(ii)(b) (repaired second tensor)**: for `2 ≠ 0` and
`lam ≠ 0`, `T` is a Rota–Baxter operator of weight `lam` iff `(2 / lam) • (𝒯 - τ 𝒯) - 2 • τ ι`
solves NYBE in `CoadjointSemidirect K A`. -/
theorem isRotaBaxterOperator_iff_isNYBESolution_coadjoint_sub_two_swap_id (h2 : (2 : K) ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (T : Module.End K A) :
    let 𝒯 := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) T
    let ι := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id
    IsRotaBaxterOperator K lam T ↔
      IsNYBESolution ((2 / lam) • (𝒯 - tensorSwap K _ _ 𝒯) - (2 : K) • tensorSwap K _ _ ι) := by
  dsimp only
  rw [isRotaBaxterOperator_iff_isBaxterOperator_scale_add_id h2 hlam,
    isBaxterOperator_iff_isNYBESolution_coadjoint_sub h2,
    semidirectLiftSkewTensor_scale_add_id_sub_symm_id]

/-- **Repaired Corollary 3.17(ii)(b)**: for `2 ≠ 0` and `lam ≠ 0`, `T` is a
Rota–Baxter operator of weight `lam` iff both `(2 / lam) • (𝒯 - τ 𝒯) + 2 • ι` and
`(2 / lam) • (𝒯 - τ 𝒯) - 2 • τ ι` solve NYBE in `CoadjointSemidirect K A`. -/
theorem isRotaBaxterOperator_iff_isNYBESolution_coadjoint_repaired (h2 : (2 : K) ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (T : Module.End K A) :
    let 𝒯 := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) T
    let ι := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id
    IsRotaBaxterOperator K lam T ↔
      IsNYBESolution ((2 / lam) • (𝒯 - tensorSwap K _ _ 𝒯) + (2 : K) • ι) ∧
        IsNYBESolution ((2 / lam) • (𝒯 - tensorSwap K _ _ 𝒯) - (2 : K) • tensorSwap K _ _ ι) := by
  dsimp only
  have h1 := isRotaBaxterOperator_iff_isNYBESolution_coadjoint_add_two_id h2 hlam T
  have h2' := isRotaBaxterOperator_iff_isNYBESolution_coadjoint_sub_two_swap_id h2 hlam T
  dsimp only at h1 h2'
  exact ⟨fun hT ↦ ⟨h1.mp hT, h2'.mp hT⟩, fun h ↦ h1.mpr h.1⟩

/-- Exact characterization of the unswapped second tensor printed in Corollary 3.17(ii)(b):
`(2 / lam) • (𝒯 - τ 𝒯) - 2 • ι` solves NYBE in `CoadjointSemidirect K A` iff `T` is a
Rota–Baxter operator of weight `-lam` (rather than `+lam`). -/
theorem isRotaBaxterOperator_neg_iff_isNYBESolution_coadjoint_sub_two_id (h2 : (2 : K) ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (T : Module.End K A) :
    let 𝒯 := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) T
    let ι := semidirectLiftTensor (mulLeft K (A := A)) (mulRight K (A := A)) LinearMap.id
    IsRotaBaxterOperator K (-lam) T ↔
      IsNYBESolution ((2 / lam) • (𝒯 - tensorSwap K _ _ 𝒯) - (2 : K) • ι) := by
  dsimp only
  rw [isRotaBaxterOperator_neg_iff_isBaxterOperator_scale_sub_id h2 hlam,
    isBaxterOperator_iff_isNYBESolution_coadjoint_sub h2,
    semidirectLiftSkewTensor_scale_sub_id_sub_symm_id]

end CoadjointCor317

/-! ### 4. Counterexample to the unswapped second tensor in Corollary 3.17(ii)(b) -/

section Counterexample

/-- **Counterexample to the literal second tensor in Corollary 3.17(ii)(b) (`\label{cor-gN}`,
`arXiv:2505.20735v1`)**: on the one-dimensional left Novikov `ℚ`-algebra `A = ℚ` with `lam = 1 ≠ 0`
and `T = -id`, `T` is a Rota–Baxter operator of weight `1`, yet the unswapped tensor
`(2 / 1) • (𝒯 - τ 𝒯) - 2 • ι` in `CoadjointSemidirect ℚ ℚ` does not satisfy NYBE. -/
theorem counterexample_cor_gN_minus_two_id :
    let lA := mulLeft ℚ (A := ℚ)
    let rA := mulRight ℚ (A := ℚ)
    let T : Module.End ℚ ℚ := -LinearMap.id
    let 𝒯 : CoadjointSemidirect ℚ ℚ ⊗[ℚ] CoadjointSemidirect ℚ ℚ :=
      semidirectLiftTensor lA rA T
    let ι : CoadjointSemidirect ℚ ℚ ⊗[ℚ] CoadjointSemidirect ℚ ℚ :=
      semidirectLiftTensor lA rA LinearMap.id
    IsLeftNovikovMul ℚ ∧ IsLeftNovikovMul (CoadjointSemidirect ℚ ℚ) ∧
      (1 : ℚ) ≠ 0 ∧ IsRotaBaxterOperator ℚ (1 : ℚ) T ∧
      ¬ IsNYBESolution ((2 / (1 : ℚ)) • (𝒯 - tensorSwap ℚ _ _ 𝒯) - (2 : ℚ) • ι) := by
  have hNovQ : IsLeftNovikovMul ℚ :=
    ⟨fun x y z ↦ by simp [associator_apply]; ring, fun x y z ↦ mul_right_comm x y z⟩
  have hNovCoadj : IsLeftNovikovMul (CoadjointSemidirect ℚ ℚ) := by
    let _ : LeftNovikovRing ℚ := CommRing.instLeftNovikovRing
    let _ : LeftNovikovAlgebra ℚ ℚ := Algebra.instLeftNovikovAlgebra
    exact LeftNovikovRing.IsLeftNovikovMul.of_leftNovikovRing
  refine ⟨hNovQ, hNovCoadj, one_ne_zero, isRotaBaxterOperator_neg_id ℚ, fun hNYBE ↦ ?_⟩
  have hRBneg : IsRotaBaxterOperator ℚ (-1 : ℚ) (-LinearMap.id : Module.End ℚ ℚ) :=
    (isRotaBaxterOperator_neg_iff_isNYBESolution_coadjoint_sub_two_id
      (by norm_num : (2 : ℚ) ≠ 0) (one_ne_zero : (1 : ℚ) ≠ 0)
      (-LinearMap.id : Module.End ℚ ℚ)).mpr hNYBE
  have h11 := hRBneg (1 : ℚ) (1 : ℚ)
  simp only [LinearMap.neg_apply, LinearMap.id_coe, id_eq, smul_eq_mul] at h11
  norm_num at h11

end Counterexample

/-! ### 5. Intended-domain non-vacuity witness on `BaiMeng2D` -/

section NonVacuity

/-- Canonical `R`-linear equivalence `BilinCarrier μ ≃ₗ[R] W`. -/
def BilinCarrier.equivVal {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (μ : W →ₗ[R] W →ₗ[R] W) : BilinCarrier μ ≃ₗ[R] W where
  toFun := BilinCarrier.val
  invFun w := ⟨w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-dimensionality of `BilinCarrier μ` inherited from `W`. -/
instance BilinCarrier.instModuleFinite {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [Module.Finite R W] {μ : W →ₗ[R] W →ₗ[R] W} : Module.Finite R (BilinCarrier μ) :=
  Module.Finite.equiv (BilinCarrier.equivVal μ).symm

/-- Plus-sign non-skew NYBE solution in `CoadjointSemidirect K (BaiMeng2D K)` associated to
`baiMengBaxter K` via Corollary 3.17(ii)(a). -/
noncomputable def baiMengNYBEPlus (K : Type*) [Field K] :
    CoadjointSemidirect K (BaiMeng2D K) ⊗[K] CoadjointSemidirect K (BaiMeng2D K) :=
  semidirectLiftSkewTensor (mulLeft K (A := BaiMeng2D K)) (mulRight K (A := BaiMeng2D K))
      (baiMengBaxter K) +
    semidirectLiftSymmTensor (mulLeft K (A := BaiMeng2D K)) (mulRight K (A := BaiMeng2D K))
      LinearMap.id

/-- Definitional unfolding of `baiMengNYBEPlus`. -/
theorem baiMengNYBEPlus_def (K : Type*) [Field K] :
    baiMengNYBEPlus K =
      semidirectLiftSkewTensor (mulLeft K (A := BaiMeng2D K)) (mulRight K (A := BaiMeng2D K))
          (baiMengBaxter K) +
        semidirectLiftSymmTensor (mulLeft K (A := BaiMeng2D K)) (mulRight K (A := BaiMeng2D K))
          LinearMap.id := rfl

/-- Minus-sign non-skew NYBE solution in `CoadjointSemidirect K (BaiMeng2D K)` associated to
`baiMengBaxter K` via Corollary 3.17(ii)(a). -/
noncomputable def baiMengNYBEMinus (K : Type*) [Field K] :
    CoadjointSemidirect K (BaiMeng2D K) ⊗[K] CoadjointSemidirect K (BaiMeng2D K) :=
  semidirectLiftSkewTensor (mulLeft K (A := BaiMeng2D K)) (mulRight K (A := BaiMeng2D K))
      (baiMengBaxter K) -
    semidirectLiftSymmTensor (mulLeft K (A := BaiMeng2D K)) (mulRight K (A := BaiMeng2D K))
      LinearMap.id

/-- Definitional unfolding of `baiMengNYBEMinus`. -/
theorem baiMengNYBEMinus_def (K : Type*) [Field K] :
    baiMengNYBEMinus K =
      semidirectLiftSkewTensor (mulLeft K (A := BaiMeng2D K)) (mulRight K (A := BaiMeng2D K))
          (baiMengBaxter K) -
        semidirectLiftSymmTensor (mulLeft K (A := BaiMeng2D K)) (mulRight K (A := BaiMeng2D K))
          LinearMap.id := rfl

/-- **Intended-domain non-vacuity witness for Corollary 3.17(ii)(a)**: over any field `K` with
`2 ≠ 0`, lifting the non-scalar Baxter operator `baiMengBaxter K` on the two-dimensional left
Novikov algebra `BaiMeng2D K` yields two distinct, non-skew-symmetric, non-symmetric NYBE
solutions `baiMengNYBEPlus K` and `baiMengNYBEMinus K` with invariant symmetric parts in the
four-dimensional left Novikov algebra `CoadjointSemidirect K (BaiMeng2D K)`. -/
theorem baiMengBaxter_coadjoint_nybeSolutions {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsNYBESolution (baiMengNYBEPlus K) ∧ IsNYBESolution (baiMengNYBEMinus K) ∧
      ¬ IsSkewSymmTensor (baiMengNYBEPlus K) ∧ ¬ IsSkewSymmTensor (baiMengNYBEMinus K) ∧
      ¬ IsSymmTensor (baiMengNYBEPlus K) ∧ ¬ IsSymmTensor (baiMengNYBEMinus K) ∧
      IsInvariantTensor (tensorSymmPart (baiMengNYBEPlus K)) ∧
      IsInvariantTensor (tensorSymmPart (baiMengNYBEMinus K)) ∧
      baiMengNYBEPlus K ≠ baiMengNYBEMinus K := by
  let lA := mulLeft K (A := BaiMeng2D K)
  let rA := mulRight K (A := BaiMeng2D K)
  have hBax : IsBaxterOperator (baiMengBaxter K) := isBaxterOperator_baiMengBaxter K
  have hNYBEPlus : IsNYBESolution (baiMengNYBEPlus K) :=
    (isBaxterOperator_iff_isNYBESolution_coadjoint_add h2 (baiMengBaxter K)).mp hBax
  have hNYBEMinus : IsNYBESolution (baiMengNYBEMinus K) :=
    (isBaxterOperator_iff_isNYBESolution_coadjoint_sub h2 (baiMengBaxter K)).mp hBax
  have hSymmPlus : tensorSymmPart (baiMengNYBEPlus K) =
      semidirectLiftSymmTensor lA rA LinearMap.id :=
    tensorSymmPart_semidirectLiftSkewTensor_add_symm h2 lA rA (baiMengBaxter K) LinearMap.id
  have hSymmMinus : tensorSymmPart (baiMengNYBEMinus K) =
      -semidirectLiftSymmTensor lA rA LinearMap.id :=
    tensorSymmPart_semidirectLiftSkewTensor_sub_symm h2 lA rA (baiMengBaxter K) LinearMap.id
  have hSkewPlus : tensorSkewPart (baiMengNYBEPlus K) =
      semidirectLiftSkewTensor lA rA (baiMengBaxter K) :=
    tensorSkewPart_semidirectLiftSkewTensor_add_symm h2 lA rA (baiMengBaxter K) LinearMap.id
  have hSkewMinus : tensorSkewPart (baiMengNYBEMinus K) =
      semidirectLiftSkewTensor lA rA (baiMengBaxter K) :=
    tensorSkewPart_semidirectLiftSkewTensor_sub_symm h2 lA rA (baiMengBaxter K) LinearMap.id
  have hSymmNe :
      semidirectLiftSymmTensor lA rA (LinearMap.id : Module.End K (BaiMeng2D K)) ≠ 0 := by
    intro h0
    have h1 := congrArg
      (fun t ↦ (tensorToHom t (semidirectDualOfMod (lA := lA) (rA := rA)
        (⟨(1, 0)⟩ : BaiMeng2D K))).algPart.val.1) h0
    simp only [tensorToHom_semidirectLiftSymmTensor, semidirectLiftSymmOp_semidirectDualOfMod,
      BimoduleSemidirect.inl_algPart, LinearMap.id_coe, id_eq, map_zero, LinearMap.zero_apply,
      BimoduleSemidirect.zero_algPart, BilinCarrier.zero_val, Prod.fst_zero] at h1
    exact one_ne_zero h1
  have hSkewNe : semidirectLiftSkewTensor lA rA (baiMengBaxter K) ≠ 0 := by
    intro h0
    have h1 := congrArg
      (fun t ↦ (tensorToHom t (semidirectDualOfMod (lA := lA) (rA := rA)
        (⟨(1, 0)⟩ : BaiMeng2D K))).algPart.val.1) h0
    simp only [tensorToHom_semidirectLiftSkewTensor, semidirectLiftSkewOp_semidirectDualOfMod,
      BimoduleSemidirect.inl_algPart, map_zero, LinearMap.zero_apply,
      BimoduleSemidirect.zero_algPart, BilinCarrier.zero_val, Prod.fst_zero] at h1
    exact one_ne_zero h1
  have hInvPlus : IsInvariantTensor (tensorSymmPart (baiMengNYBEPlus K)) := by
    rw [hSymmPlus]
    exact (isInvariantTensor_semidirectLiftSymmTensor_iff lA rA LinearMap.id).mpr
      isBalancedBimoduleHom_id
  have hInvMinus : IsInvariantTensor (tensorSymmPart (baiMengNYBEMinus K)) := by
    rw [hSymmMinus, ← map_neg]
    exact (isInvariantTensor_semidirectLiftSymmTensor_iff lA rA (-LinearMap.id)).mpr
      (isBalancedBimoduleHom_neg_iff.mpr isBalancedBimoduleHom_id)
  have hNe : baiMengNYBEPlus K ≠ baiMengNYBEMinus K := fun heq ↦ by
    have hs := hSymmPlus.symm.trans ((congrArg tensorSymmPart heq).trans hSymmMinus)
    have h2s : (2 : K) • semidirectLiftSymmTensor lA rA
        (LinearMap.id : Module.End K (BaiMeng2D K)) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hs
    exact hSymmNe ((smul_eq_zero.mp h2s).resolve_left h2)
  exact ⟨hNYBEPlus, hNYBEMinus,
    fun h ↦ hSymmNe (hSymmPlus.symm.trans (tensorSymmPart_eq_zero_of_isSkewSymm h)),
    fun h ↦ hSymmNe
      (neg_eq_zero.mp (hSymmMinus.symm.trans (tensorSymmPart_eq_zero_of_isSkewSymm h))),
    fun h ↦ hSkewNe (hSkewPlus.symm.trans (tensorSkewPart_eq_zero_of_isSymm h)),
    fun h ↦ hSkewNe (hSkewMinus.symm.trans (tensorSkewPart_eq_zero_of_isSymm h)),
    hInvPlus, hInvMinus, hNe⟩

/-- Rational specialization of `baiMengBaxter_coadjoint_nybeSolutions`: concrete non-skew,
non-symmetric NYBE solutions in `CoadjointSemidirect ℚ (BaiMeng2D ℚ)` obtained from
`baiMengBaxter ℚ` via Corollary 3.17(ii)(a). -/
theorem baiMengBaxter_coadjoint_nybeSolutions_rat :
    IsNYBESolution (baiMengNYBEPlus ℚ) ∧ IsNYBESolution (baiMengNYBEMinus ℚ) ∧
      ¬ IsSkewSymmTensor (baiMengNYBEPlus ℚ) ∧ ¬ IsSkewSymmTensor (baiMengNYBEMinus ℚ) ∧
      ¬ IsSymmTensor (baiMengNYBEPlus ℚ) ∧ ¬ IsSymmTensor (baiMengNYBEMinus ℚ) ∧
      IsInvariantTensor (tensorSymmPart (baiMengNYBEPlus ℚ)) ∧
      IsInvariantTensor (tensorSymmPart (baiMengNYBEMinus ℚ)) ∧
      baiMengNYBEPlus ℚ ≠ baiMengNYBEMinus ℚ :=
  baiMengBaxter_coadjoint_nybeSolutions (by norm_num : (2 : ℚ) ≠ 0)

end NonVacuity

end Papers.arxiv_2505_20735
