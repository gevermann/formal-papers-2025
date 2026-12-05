module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ZPow
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Extension

/-!
# Companion Matrix Representation and Transposed Duals over Binary Extension Fields

Formalizes Appendices A and B of Kenta Kasai, *Quantum Error Correction Exploiting Degeneracy to
Approach the Hashing Bound* (`arXiv:2506.15636`): binary coordinate isomorphisms (`coordVecV`,
`coordVecW`), companion and transposed matrix representations (`companionRep`,
`companionTransposeRep`) for `pb : PowerBasis (ZMod 2) Fq`, bilinear inner-product duality, and
concrete `AdjoinRoot` witnesses over $\mathbb{F}_{256}$, $\mathbb{F}_8$, and $\mathbb{F}_4$.

## Main declarations

- `coordVecV`, `companionRep`, `companionRepRangeEquiv`, `companionTransposeRep`,
  `companionTransposeRepRangeEquiv`, `coordVecW`, `coordVecV_dotProduct_coordVecW`,
  `forall_coordVecV_mul_dotProduct_coordVecW_eq_zero_iff`
- `gf256PrimitivePoly`, `irreducible_gf256PrimitivePoly`, `gf256`,
  `gf256_coordVecV_gen_pow_eight`, `gf256_coordVecV_gen_pow_eight_ne`
- `gf8PrimitivePoly`, `irreducible_gf8PrimitivePoly`, `gf8`,
  `gf8_companionTransposeRep_mulVec_coordVecV_ne`, `gf8_companionRep_mulVec_coordVecW_ne`
- `gf4PrimitivePoly`, `irreducible_gf4PrimitivePoly`, `gf4`, `card_adjoinRoot_gf4PrimitivePoly`,
  `gf4_gen_sq`, `gf4_gen_pow_three`

## Source correspondence

- `main.tex` Appendix A (`\label{234926_5Apr25}`,
  `\eqref{153337_11May25}`, `\eqref{031734_22Mar25}`,
  `\eqref{044508_22Mar25}`, `\eqref{044514_22Mar25}`, `\eqref{044517_22Mar25}`,
  `\eqref{025939_22Mar25}`, `main.tex:2491–2648`), Example
  `\label{ex:023559_22Mar25}` (`main.tex:2506–2517`), and Appendix B (`\label{234956_5Apr25}`,
  `\eqref{221847_25Mar25}`, `\eqref{012141_26Mar25}`,
  `\eqref{012303_26Mar25}`, Table III, `main.tex:2650–2854`).

## Formalization Notes

- Example `\label{ex:023559_22Mar25}` (`main.tex:2514`): for $a(x) = x^8 + x^4 + x^3 + x^2 + 1$
  over $\mathbb{F}_2$, $\alpha^8 = 1 + \alpha^2 + \alpha^3 + \alpha^4$ yields
  $\underline{v}(\alpha^8) = (1, 0, 1, 1, 1, 0, 0, 0)^\top$, not $(1, 0, 1, 1, 0, 0, 0, 0)^\top$
  (`gf256_coordVecV_gen_pow_eight`, `gf256_coordVecV_gen_pow_eight_ne`).
-/

public section

namespace Papers.arxiv_2506_15636

open Matrix Polynomial

private lemma algebra_zmod_two_eq_zero {R : Type*} [Ring R] [Algebra (ZMod 2) R] : (2 : R) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

private theorem isField_of_ringEquiv {Fq R : Type*} [Field Fq] [Ring R] (e : Fq ≃+* R) :
    IsField R where
  exists_pair_ne := ⟨e 0, e 1, e.injective.ne zero_ne_one⟩
  mul_comm x y := by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, mul_comm (e.symm x), map_mul]
  mul_inv_cancel {a} ha := by
    have ha' : e.symm a ≠ 0 := fun h ↦ ha (by rw [← e.apply_symm_apply a, h, map_zero])
    refine ⟨e (e.symm a)⁻¹, ?_⟩
    calc a * e (e.symm a)⁻¹ = e (e.symm a) * e (e.symm a)⁻¹ := by rw [e.apply_symm_apply]
      _ = e (e.symm a * (e.symm a)⁻¹) := (map_mul e _ _).symm
      _ = e 1 := by rw [mul_inv_cancel₀ ha']
      _ = 1 := map_one e

/-! ### Companion Matrix and Transposed Representations -/

section CompanionAndTranspose
variable {Fq : Type*} [Field Fq] [Algebra (ZMod 2) Fq] (pb : PowerBasis (ZMod 2) Fq)

/-- The $\mathbb{F}_2$-linear coordinate isomorphism $\underline{v} : F_q \simeq_{\mathbb{F}_2}
\mathbb{F}_2^e$ in the power basis $\{1, \alpha, \dots, \alpha^{e-1}\}$. -/
noncomputable def coordVecV : Fq ≃ₗ[ZMod 2] (Fin pb.dim → ZMod 2) := pb.basis.equivFun

lemma coordVecV_def : coordVecV pb = pb.basis.equivFun := by rfl
lemma coordVecV_apply (γ : Fq) (j : Fin pb.dim) : coordVecV pb γ j = pb.basis.repr γ j := by rfl
@[simp, grind =] theorem coordVecV_symm_apply (g : Fin pb.dim → ZMod 2) :
    (coordVecV pb).symm g = ∑ j : Fin pb.dim, g j • pb.gen ^ (j : ℕ) := by
  rw [coordVecV_def, Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pb.basis_eq_pow]

/-- Unique power-basis expansion $\gamma = \sum_{j=0}^{e-1} \underline{v}(\gamma)_j \alpha^j$. -/
theorem eq_sum_coordVecV_smul_gen_pow (γ : Fq) :
    γ = ∑ j : Fin pb.dim, coordVecV pb γ j • pb.gen ^ (j : ℕ) := by
  conv_lhs => rw [← (coordVecV pb).symm_apply_apply γ]
  exact coordVecV_symm_apply pb (coordVecV pb γ)

@[grind =] theorem coordVecV_zero : coordVecV pb 0 = 0 := map_zero (coordVecV pb)
@[grind =] theorem coordVecV_add (γ₁ γ₂ : Fq) :
    coordVecV pb (γ₁ + γ₂) = coordVecV pb γ₁ + coordVecV pb γ₂ := map_add (coordVecV pb) γ₁ γ₂

/-- For $i < e$, $\underline{v}(\alpha^i)$ is the standard basis vector `Pi.single ⟨i, hi⟩ 1`. -/
@[simp, grind =] theorem coordVecV_gen_pow {i : ℕ} (hi : i < pb.dim) :
    coordVecV pb (pb.gen ^ i) = Pi.single ⟨i, hi⟩ 1 := by
  have hpow : pb.gen ^ i = pb.basis ⟨i, hi⟩ := (pb.basis_eq_pow ⟨i, hi⟩).symm
  ext j; rw [hpow, coordVecV_def, Module.Basis.equivFun_self, Pi.single_apply]
  by_cases hij : j = ⟨i, hi⟩ <;> simp [hij, eq_comm]

@[simp, grind =] theorem coordVecV_one : coordVecV pb 1 = Pi.single ⟨0, pb.dim_pos⟩ 1 := by
  simpa only [pow_zero] using coordVecV_gen_pow pb pb.dim_pos

/-- The companion matrix representation $A : F_q \to_{\mathbb{F}_2\text{-alg}} M_e(\mathbb{F}_2)$
defined as the left-multiplication matrix in `pb.basis`. -/
noncomputable def companionRep : Fq →ₐ[ZMod 2] Matrix (Fin pb.dim) (Fin pb.dim) (ZMod 2) :=
  Algebra.leftMulMatrix pb.basis

lemma companionRep_def : companionRep pb = Algebra.leftMulMatrix pb.basis := by rfl
theorem companionRep_apply (γ : Fq) (i j : Fin pb.dim) :
    companionRep pb γ i j = coordVecV pb (γ * pb.gen ^ (j : ℕ)) i := by
  rw [companionRep_def, Algebra.leftMulMatrix_eq_repr_mul, pb.basis_eq_pow, coordVecV_def,
    Module.Basis.equivFun_apply]

/-- Column $j$ of $A(\alpha)$ equals $\underline{v}(\alpha^{j+1})$. -/
theorem companionRep_gen_col (j : Fin pb.dim) :
    (fun i ↦ companionRep pb pb.gen i j) = coordVecV pb (pb.gen ^ (j.val + 1)) := by
  ext i; rw [companionRep_apply, ← pow_succ']

/-- $A(\alpha)$ coincides with `Matrix.companion pb.dim (minpoly (ZMod 2) pb.gen)`. -/
theorem companionRep_gen_eq_companion :
    companionRep pb pb.gen = PaperLib.Matrix.companion pb.dim (minpoly (ZMod 2) pb.gen) := by
  rw [companionRep_def, pb.leftMulMatrix, pb.minpolyGen_eq]
  ext i j; rw [Matrix.of_apply, PaperLib.Matrix.companion_apply]
  by_cases hj : j.val + 1 < pb.dim
  · rw [ite_eq_right (Nat.ne_of_lt hj), ite_eq_left hj]
  · rw [ite_eq_left (by omega : j.val + 1 = pb.dim), ite_eq_right hj]

@[grind =] theorem companionRep_zero : companionRep pb 0 = 0 := map_zero (companionRep pb)
@[grind =] theorem companionRep_one : companionRep pb 1 = 1 := map_one (companionRep pb)
theorem companionRep_pow (γ : Fq) (l : ℕ) : companionRep pb (γ ^ l) = companionRep pb γ ^ l :=
  map_pow (companionRep pb) γ l
theorem companionRep_gen_pow (l : ℕ) :
    companionRep pb (pb.gen ^ l) = companionRep pb pb.gen ^ l := map_pow (companionRep pb) pb.gen l
theorem companionRep_inv {γ : Fq} (hγ : γ ≠ 0) : (companionRep pb γ)⁻¹ = companionRep pb γ⁻¹ :=
  Matrix.inv_eq_right_inv (A := companionRep pb γ) (B := companionRep pb γ⁻¹)
    (by rw [← map_mul, mul_inv_cancel₀ hγ, map_one])
theorem companionRep_zpow {γ : Fq} (hγ : γ ≠ 0) (k : ℤ) :
    companionRep pb (γ ^ k) = companionRep pb γ ^ k := by
  cases k with
  | ofNat l => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, map_pow]
  | negSucc l =>
    rw [zpow_negSucc, zpow_negSucc, ← companionRep_inv pb (pow_ne_zero (l + 1) hγ), map_pow]
theorem companionRep_gen_zpow (hgen : pb.gen ≠ 0) (k : ℤ) :
    companionRep pb (pb.gen ^ k) = companionRep pb pb.gen ^ k := companionRep_zpow pb hgen k

/-- The companion matrix representation $A : F_q \to M_e(\mathbb{F}_2)$ is injective. -/
theorem companionRep_injective : Function.Injective (companionRep pb) :=
  Algebra.leftMulMatrix_injective pb.basis
@[simp, grind =] theorem companionRep_eq_zero_iff (γ : Fq) : companionRep pb γ = 0 ↔ γ = 0 :=
  map_eq_zero_iff (companionRep pb) (companionRep_injective pb)

/-- Ring isomorphism $F_q \simeq_{+\ast} A(F_q)$ onto the image subalgebra of `companionRep`. -/
noncomputable def companionRepRangeEquiv : Fq ≃+* (companionRep pb).range :=
  (AlgEquiv.ofInjective (companionRep pb) (companionRep_injective pb)).toRingEquiv
lemma companionRepRangeEquiv_def : companionRepRangeEquiv pb =
    (AlgEquiv.ofInjective (companionRep pb) (companionRep_injective pb)).toRingEquiv := by rfl
@[simp] theorem coe_companionRepRangeEquiv_apply (γ : Fq) :
    (companionRepRangeEquiv pb γ : Matrix (Fin pb.dim) (Fin pb.dim) (ZMod 2)) =
      companionRep pb γ := by rfl

/-- Field structure on the image subalgebra $A(F_q)$ of `companionRep`. -/
noncomputable scoped instance instFieldCompanionRepRange : Field (companionRep pb).range :=
  (by exact isField_of_ringEquiv (companionRepRangeEquiv pb) :
    IsField (companionRep pb).range).toField

@[grind =] theorem companionRep_mul (γ₁ γ₂ : Fq) :
    companionRep pb (γ₁ * γ₂) = companionRep pb γ₁ * companionRep pb γ₂ :=
  map_mul (companionRep pb) γ₁ γ₂
theorem companionRep_mul_comm (γ₁ γ₂ : Fq) :
    companionRep pb γ₁ * companionRep pb γ₂ = companionRep pb γ₂ * companionRep pb γ₁ := by
  rw [← map_mul, mul_comm, map_mul]
@[grind =] theorem companionRep_add (γ₁ γ₂ : Fq) :
    companionRep pb (γ₁ + γ₂) = companionRep pb γ₁ + companionRep pb γ₂ :=
  map_add (companionRep pb) γ₁ γ₂

/-- Matrix-vector intertwining: $A(\gamma) \underline{v}(\delta) = \underline{v}(\gamma \delta)$. -/
@[simp, grind =] theorem companionRep_mulVec_coordVecV (γ δ : Fq) :
    (companionRep pb γ).mulVec (coordVecV pb δ) = coordVecV pb (γ * δ) :=
  Algebra.leftMulMatrix_mulVec_repr pb.basis γ δ
theorem companionRep_gen_mulVec_coordVecV_pow (i : ℕ) :
    (companionRep pb pb.gen).mulVec (coordVecV pb (pb.gen ^ i)) =
      coordVecV pb (pb.gen ^ (i + 1)) := by rw [companionRep_mulVec_coordVecV, ← pow_succ']

/-- The coordinate vector $\underline{v}(\gamma)$ equals the leftmost column of $A(\gamma)$. -/
theorem coordVecV_eq_companionRep_col_zero (γ : Fq) :
    coordVecV pb γ = fun r ↦ companionRep pb γ r ⟨0, pb.dim_pos⟩ := by
  ext r; rw [companionRep_apply, Fin.val_mk, pow_zero, mul_one]
theorem coordVecV_gen_pow_eq_companionRep_col_zero (i : ℕ) :
    coordVecV pb (pb.gen ^ i) = fun r ↦ companionRep pb (pb.gen ^ i) r ⟨0, pb.dim_pos⟩ :=
  coordVecV_eq_companionRep_col_zero pb (pb.gen ^ i)

/-- Scalar linear relation equivalence $\sum_j \delta_j \xi_j = \sigma \iff \sum_j A(\delta_j)
\underline{v}(\xi_j) = \underline{v}(\sigma)$. -/
theorem sum_mul_eq_iff_sum_companionRep_mulVec_coordVecV {J : Type*} [Fintype J]
    (δ ξ : J → Fq) (σ : Fq) :
    ∑ j : J, δ j * ξ j = σ ↔
      ∑ j : J, (companionRep pb (δ j)).mulVec (coordVecV pb (ξ j)) = coordVecV pb σ := by
  simp_rw [companionRep_mulVec_coordVecV, ← map_sum (coordVecV pb)]
  exact (coordVecV pb).injective.eq_iff.symm

/-- The transposed companion matrix representation $A^\top : F_q \to_{\mathbb{F}_2\text{-alg}}
M_e(\mathbb{F}_2)$ sending $\gamma \mapsto A(\gamma)^\top$. -/
noncomputable def companionTransposeRep :
    Fq →ₐ[ZMod 2] Matrix (Fin pb.dim) (Fin pb.dim) (ZMod 2) where
  toFun γ := (companionRep pb γ)ᵀ
  map_one' := by rw [map_one, Matrix.transpose_one]
  map_mul' γ₁ γ₂ := by rw [mul_comm γ₁ γ₂, map_mul, Matrix.transpose_mul]
  map_zero' := by rw [map_zero, Matrix.transpose_zero]
  map_add' γ₁ γ₂ := by rw [map_add, Matrix.transpose_add]
  commutes' c := by
    ext i j; rw [Matrix.transpose_apply, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij]

lemma companionTransposeRep_eq_transpose (γ : Fq) :
    companionTransposeRep pb γ = (companionRep pb γ)ᵀ := by rfl
lemma companionTransposeRep_apply (γ : Fq) (i j : Fin pb.dim) :
    companionTransposeRep pb γ i j = companionRep pb γ j i := by rfl
@[grind =] theorem companionTransposeRep_zero : companionTransposeRep pb 0 = 0 :=
  map_zero (companionTransposeRep pb)
@[grind =] theorem companionTransposeRep_one : companionTransposeRep pb 1 = 1 :=
  map_one (companionTransposeRep pb)
theorem companionTransposeRep_pow (γ : Fq) (i : ℕ) :
    companionTransposeRep pb (γ ^ i) = companionTransposeRep pb γ ^ i :=
  map_pow (companionTransposeRep pb) γ i
theorem companionTransposeRep_gen_pow (i : ℕ) :
    companionTransposeRep pb (pb.gen ^ i) = ((companionRep pb pb.gen)ᵀ) ^ i :=
  map_pow (companionTransposeRep pb) pb.gen i
theorem companionTransposeRep_inv {γ : Fq} (hγ : γ ≠ 0) :
    (companionTransposeRep pb γ)⁻¹ = companionTransposeRep pb γ⁻¹ :=
  Matrix.inv_eq_right_inv (A := companionTransposeRep pb γ) (B := companionTransposeRep pb γ⁻¹)
    (by rw [← map_mul, mul_inv_cancel₀ hγ, map_one])
theorem companionTransposeRep_zpow {γ : Fq} (hγ : γ ≠ 0) (k : ℤ) :
    companionTransposeRep pb (γ ^ k) = companionTransposeRep pb γ ^ k := by
  cases k with
  | ofNat l => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, map_pow]
  | negSucc l =>
    rw [zpow_negSucc, zpow_negSucc,
      ← companionTransposeRep_inv pb (pow_ne_zero (l + 1) hγ), map_pow]
theorem companionTransposeRep_gen_zpow (hgen : pb.gen ≠ 0) (k : ℤ) :
    companionTransposeRep pb (pb.gen ^ k) = ((companionRep pb pb.gen)ᵀ) ^ k := by
  rw [companionTransposeRep_eq_transpose, companionRep_gen_zpow pb hgen]
  cases k with
  | ofNat l => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Matrix.transpose_pow]
  | negSucc l =>
    rw [zpow_negSucc, zpow_negSucc, Matrix.transpose_nonsing_inv, Matrix.transpose_pow]

theorem companionTransposeRep_injective : Function.Injective (companionTransposeRep pb) :=
  fun _ _ h ↦ companionRep_injective pb (Matrix.transpose_injective h)
@[simp, grind =] theorem companionTransposeRep_eq_zero_iff (γ : Fq) :
    companionTransposeRep pb γ = 0 ↔ γ = 0 :=
  map_eq_zero_iff (companionTransposeRep pb) (companionTransposeRep_injective pb)
@[grind =] theorem companionTransposeRep_add (γ₁ γ₂ : Fq) :
    companionTransposeRep pb (γ₁ + γ₂) =
      companionTransposeRep pb γ₁ + companionTransposeRep pb γ₂ :=
  map_add (companionTransposeRep pb) γ₁ γ₂
@[grind =] theorem companionTransposeRep_mul (γ₁ γ₂ : Fq) :
    companionTransposeRep pb (γ₁ * γ₂) =
      companionTransposeRep pb γ₁ * companionTransposeRep pb γ₂ :=
  map_mul (companionTransposeRep pb) γ₁ γ₂
theorem companionTransposeRep_mul_comm (γ₁ γ₂ : Fq) :
    companionTransposeRep pb γ₁ * companionTransposeRep pb γ₂ =
      companionTransposeRep pb γ₂ * companionTransposeRep pb γ₁ := by
  rw [← map_mul, mul_comm, map_mul]

/-- Ring isomorphism $F_q \simeq_{+\ast} A^\top(F_q)$ onto `(companionTransposeRep pb).range`. -/
noncomputable def companionTransposeRepRangeEquiv : Fq ≃+* (companionTransposeRep pb).range :=
  (AlgEquiv.ofInjective (companionTransposeRep pb) (companionTransposeRep_injective pb)).toRingEquiv
lemma companionTransposeRepRangeEquiv_def : companionTransposeRepRangeEquiv pb =
    (AlgEquiv.ofInjective (companionTransposeRep pb)
      (companionTransposeRep_injective pb)).toRingEquiv := by rfl
@[simp] theorem coe_companionTransposeRepRangeEquiv_apply (γ : Fq) :
    (companionTransposeRepRangeEquiv pb γ : Matrix (Fin pb.dim) (Fin pb.dim) (ZMod 2)) =
      companionTransposeRep pb γ := by rfl

/-- Field structure on the image subalgebra $A^\top(F_q)$ of `companionTransposeRep`. -/
noncomputable scoped instance instFieldCompanionTransposeRepRange :
    Field (companionTransposeRep pb).range :=
  (by exact isField_of_ringEquiv (companionTransposeRepRangeEquiv pb) :
    IsField (companionTransposeRep pb).range).toField

/-- The dual $\mathbb{F}_2$-linear coordinate isomorphism $\underline{w} : F_q \simeq_{\mathbb{F}_2}
\mathbb{F}_2^e$ sending $\gamma$ to the leftmost column of $A^\top(\gamma)$. -/
noncomputable def coordVecW : Fq ≃ₗ[ZMod 2] (Fin pb.dim → ZMod 2) :=
  LinearEquiv.ofBijective
    { toFun := fun γ r ↦ companionTransposeRep pb γ r ⟨0, pb.dim_pos⟩
      map_add' := fun _ _ ↦ by ext r; simp
      map_smul' := fun _ _ ↦ by ext r; simp }
    (by
      have hinj :
          Function.Injective fun γ r ↦ companionTransposeRep pb γ r ⟨0, pb.dim_pos⟩ := by
        intro γ₁ γ₂ h; rw [← sub_eq_zero]; by_contra hne; set γ := γ₁ - γ₂
        let φ : Fq →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x ↦ coordVecV pb (γ * x) ⟨0, pb.dim_pos⟩
            map_add' := fun x y ↦ by rw [mul_add, map_add, Pi.add_apply]
            map_smul' := fun c x ↦ by
              rw [mul_smul_comm, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] }
        have hφ : φ = 0 := pb.basis.ext fun j ↦ by
          have hj : companionTransposeRep pb γ j ⟨0, pb.dim_pos⟩ = 0 := by
            rw [map_sub, Matrix.sub_apply, sub_eq_zero]; exact congrFun h j
          rwa [companionTransposeRep_apply, companionRep_apply, ← pb.basis_eq_pow] at hj
        have h1 : φ γ⁻¹ = 0 := by rw [hφ, LinearMap.zero_apply]
        change coordVecV pb (γ * γ⁻¹) ⟨0, pb.dim_pos⟩ = 0 at h1
        rw [mul_inv_cancel₀ hne, coordVecV_one, Pi.single_eq_same] at h1
        exact one_ne_zero h1
      have hsurj := Finite.injective_iff_surjective.mp (hinj.comp (coordVecV pb).symm.injective)
      exact ⟨hinj, fun v ↦ let ⟨u, hu⟩ := hsurj v; ⟨(coordVecV pb).symm u, hu⟩⟩)

lemma coordVecW_apply (γ : Fq) (r : Fin pb.dim) :
    coordVecW pb γ r = companionTransposeRep pb γ r ⟨0, pb.dim_pos⟩ := by rfl
theorem coordVecW_eq_companionTransposeRep_col_zero (γ : Fq) :
    coordVecW pb γ = fun r ↦ companionTransposeRep pb γ r ⟨0, pb.dim_pos⟩ := by rfl
theorem coordVecW_eq_mulVec_single_zero (γ : Fq) :
    coordVecW pb γ = (companionTransposeRep pb γ).mulVec (Pi.single ⟨0, pb.dim_pos⟩ 1) := by
  ext r; rw [coordVecW_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single ⟨0, pb.dim_pos⟩ fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
    Pi.single_eq_same, mul_one]

@[grind =] theorem coordVecW_zero : coordVecW pb 0 = 0 := map_zero (coordVecW pb)
@[grind =] theorem coordVecW_add (γ₁ γ₂ : Fq) :
    coordVecW pb (γ₁ + γ₂) = coordVecW pb γ₁ + coordVecW pb γ₂ := map_add (coordVecW pb) γ₁ γ₂
@[simp, grind =] theorem coordVecW_one : coordVecW pb 1 = Pi.single ⟨0, pb.dim_pos⟩ 1 := by
  rw [coordVecW_eq_mulVec_single_zero, map_one, Matrix.one_mulVec]
theorem coordVecW_gen_pow (i : ℕ) :
    coordVecW pb (pb.gen ^ i) =
      (companionTransposeRep pb (pb.gen ^ i)).mulVec (coordVecW pb 1) := by
  rw [coordVecW_one, coordVecW_eq_mulVec_single_zero]

/-- Intertwining identity $A^\top(\gamma_1) \underline{w}(\gamma_2) =
\underline{w}(\gamma_1 \gamma_2)$. -/
@[simp, grind =] theorem companionTransposeRep_mulVec_coordVecW (γ₁ γ₂ : Fq) :
    (companionTransposeRep pb γ₁).mulVec (coordVecW pb γ₂) = coordVecW pb (γ₁ * γ₂) := by
  rw [coordVecW_eq_mulVec_single_zero pb γ₂, Matrix.mulVec_mulVec, ← map_mul,
    ← coordVecW_eq_mulVec_single_zero]

/-- Scalar linear relation equivalence $\sum_j \gamma_j \zeta_j = \tau \iff \sum_j A^\top(\gamma_j)
\underline{w}(\zeta_j) = \underline{w}(\tau)$. -/
theorem sum_mul_eq_iff_sum_companionTransposeRep_mulVec_coordVecW {J : Type*} [Fintype J]
    (γ ζ : J → Fq) (τ : Fq) :
    ∑ j : J, γ j * ζ j = τ ↔
      ∑ j : J, (companionTransposeRep pb (γ j)).mulVec (coordVecW pb (ζ j)) = coordVecW pb τ := by
  simp_rw [companionTransposeRep_mulVec_coordVecW, ← map_sum (coordVecW pb)]
  exact (coordVecW pb).injective.eq_iff.symm

/-- Bilinear duality identity
$\underline{v}(\xi) \cdot \underline{w}(\zeta) = \underline{v}(\xi \zeta)_0$. -/
@[simp, grind =] theorem coordVecV_dotProduct_coordVecW (ξ ζ : Fq) :
    coordVecV pb ξ ⬝ᵥ coordVecW pb ζ = coordVecV pb (ξ * ζ) ⟨0, pb.dim_pos⟩ := by
  rw [dotProduct]
  have hterm : ∀ r : Fin pb.dim, coordVecV pb ξ r * coordVecW pb ζ r =
      coordVecV pb ((coordVecV pb ξ r • pb.gen ^ (r : ℕ)) * ζ) ⟨0, pb.dim_pos⟩ := fun r ↦ by
    rw [coordVecW_apply, companionTransposeRep_apply, companionRep_apply, mul_comm ζ,
      smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hterm]
  rw [← Finset.sum_apply, ← map_sum (coordVecV pb), ← Finset.sum_mul,
    ← eq_sum_coordVecV_smul_gen_pow pb ξ]

@[simp, grind =] theorem coordVecW_dotProduct_coordVecV (ζ ξ : Fq) :
    coordVecW pb ζ ⬝ᵥ coordVecV pb ξ = coordVecV pb (ξ * ζ) ⟨0, pb.dim_pos⟩ := by
  rw [dotProduct_comm, coordVecV_dotProduct_coordVecW]
theorem forall_coordVecV_mul_zero_eq_zero_iff (η : Fq) :
    (∀ lam : Fq, coordVecV pb (lam * η) ⟨0, pb.dim_pos⟩ = 0) ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h lam ↦ by rw [h, mul_zero, map_zero, Pi.zero_apply]⟩
  by_contra hne; have h1 := h η⁻¹
  rw [inv_mul_cancel₀ hne, coordVecV_one, Pi.single_eq_same] at h1; exact one_ne_zero h1
theorem forall_coordVecV_dotProduct_coordVecW_eq_zero_iff (ζ : Fq) :
    (∀ ξ : Fq, coordVecV pb ξ ⬝ᵥ coordVecW pb ζ = 0) ↔ ζ = 0 := by
  simp_rw [coordVecV_dotProduct_coordVecW]; exact forall_coordVecV_mul_zero_eq_zero_iff pb ζ

/-- Nondegeneracy under field scaling: $\underline{v}(\lambda \xi) \cdot \underline{w}(\zeta) = 0$
for all $\lambda \in F_q$ if and only if $\xi \zeta = 0$. -/
theorem forall_coordVecV_mul_dotProduct_coordVecW_eq_zero_iff (ξ ζ : Fq) :
    (∀ lam : Fq, coordVecV pb (lam * ξ) ⬝ᵥ coordVecW pb ζ = 0) ↔ ξ * ζ = 0 := by
  simp_rw [coordVecV_dotProduct_coordVecW, mul_assoc]
  exact forall_coordVecV_mul_zero_eq_zero_iff pb (ξ * ζ)
end CompanionAndTranspose

/-! ### Concrete $\mathbb{F}_{256}$, $\mathbb{F}_8$, and $\mathbb{F}_4$ Witnesses -/

section ConcreteWitnesses

/-- The degree-$8$ primitive polynomial $X^8 + X^4 + X^3 + X^2 + 1 \in (\mathrm{ZMod}\,2)[X]$. -/
noncomputable def gf256PrimitivePoly : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1
lemma gf256PrimitivePoly_def :
    gf256PrimitivePoly = (X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) := by rfl
theorem monic_gf256PrimitivePoly : gf256PrimitivePoly.Monic := by
  rw [gf256PrimitivePoly_def]; monicity!
@[simp] theorem natDegree_gf256PrimitivePoly : gf256PrimitivePoly.natDegree = 8 := by
  rw [gf256PrimitivePoly_def]; compute_degree!

private lemma gf256_root_rel :
    (AdjoinRoot.root gf256PrimitivePoly) ^ 8 + (AdjoinRoot.root gf256PrimitivePoly) ^ 4 +
      (AdjoinRoot.root gf256PrimitivePoly) ^ 3 + (AdjoinRoot.root gf256PrimitivePoly) ^ 2 +
        1 = 0 := by
  have hm : AdjoinRoot.mk gf256PrimitivePoly (X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1) = 0 :=
    (congrArg (AdjoinRoot.mk gf256PrimitivePoly) gf256PrimitivePoly_def).symm.trans
      AdjoinRoot.mk_self
  simpa only [map_add, map_pow, AdjoinRoot.mk_X, map_one] using hm

/-- The binary polynomial $X^8 + X^4 + X^3 + X^2 + 1 \in (\mathrm{ZMod}\,2)[X]$ is irreducible. -/
theorem irreducible_gf256PrimitivePoly : Irreducible gf256PrimitivePoly := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
    (by simp only [natDegree_gf256PrimitivePoly, Nat.zero_lt_succ]),
    Nat.card_zmod, natDegree_gf256PrimitivePoly]
  set α : AdjoinRoot gf256PrimitivePoly := AdjoinRoot.root gf256PrimitivePoly
  have h2 : (2 : AdjoinRoot gf256PrimitivePoly) = 0 := algebra_zmod_two_eq_zero
  have hroot : α ^ 8 + α ^ 4 + α ^ 3 + α ^ 2 + 1 = 0 := gf256_root_rel
  have hsq : ∀ x y : AdjoinRoot gf256PrimitivePoly, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
    linear_combination x * y * h2
  have hα8 : α ^ 8 = α ^ 4 + α ^ 3 + α ^ 2 + 1 := by
    linear_combination hroot - (α ^ 4 + α ^ 3 + α ^ 2 + 1) * h2
  have hα12 : α ^ 12 = α ^ 7 + α ^ 6 + α ^ 3 + α ^ 2 + 1 := by
    linear_combination (α ^ 4 - 1) * hroot - (α ^ 7 + α ^ 6) * h2
  have hα14 : α ^ 14 = α ^ 4 + α + 1 := by
    linear_combination (α ^ 6 - α ^ 2 - α + 1) * hroot - (α ^ 8 - α ^ 5 + 1) * h2
  have hα16 : α ^ 16 = α ^ 6 + α ^ 3 + α ^ 2 := by
    rw [show α ^ 16 = (α ^ 8) ^ 2 by ring, hα8]
    simp only [hsq, one_pow, ← pow_mul]; linear_combination hroot - (α ^ 3 + α ^ 2) * h2
  have hα32 : α ^ 32 = α ^ 7 + α ^ 4 + α ^ 3 + α ^ 2 + 1 := by
    rw [show α ^ 32 = (α ^ 16) ^ 2 by ring, hα16]
    simp only [hsq, ← pow_mul]; linear_combination hα12 + α ^ 6 * h2
  have hα64 : α ^ 64 = α ^ 6 + α ^ 4 + α ^ 3 + α ^ 2 + α + 1 := by
    rw [show α ^ 64 = (α ^ 32) ^ 2 by ring, hα32]
    simp only [hsq, one_pow, ← pow_mul]; linear_combination hα14 + hα8 + (α ^ 4 + 1) * h2
  have hα128 : α ^ 128 = α ^ 7 + α ^ 2 + 1 := by
    rw [show α ^ 128 = (α ^ 64) ^ 2 by ring, hα64]; simp only [hsq, one_pow, ← pow_mul]
    linear_combination hα12 + hα8 + (α ^ 6 + α ^ 4 + α ^ 3 + α ^ 2 + 1) * h2
  have hα256 : α ^ (2 ^ 8) = α := by
    rw [show α ^ (2 ^ 8) = (α ^ 128) ^ 2 by ring, hα128]
    simp only [hsq, one_pow, ← pow_mul]; linear_combination hα14 + (α ^ 4 + 1) * h2
  refine ⟨by rw [← AdjoinRoot.mk_eq_zero]; change α ^ (2 ^ 8) - α = 0; rw [hα256, sub_self], ?_⟩
  have hcop16 : IsCoprime gf256PrimitivePoly (X ^ 16 - X) := by
    have hinv : AdjoinRoot.mk gf256PrimitivePoly ((X ^ 6 + X ^ 2 + 1) * (X ^ 16 - X) - 1) = 0 := by
      change (α ^ 6 + α ^ 2 + 1) * (α ^ 16 - α) - 1 = 0; rw [hα16]
      linear_combination hα12 + (α + 2) * hα8 +
        (α ^ 6 + α ^ 5 + 2 * α ^ 4 + 2 * α ^ 3 + 2 * α ^ 2 + 1) * h2
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hinv
    exact ⟨-q, X ^ 6 + X ^ 2 + 1, by linear_combination hq⟩
  intro m hm hne
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 4 := by
    have hle : m ≤ 8 := Nat.le_of_dvd (by decide) hm
    interval_cases m <;> simp_all
  rcases hm_cases with rfl | rfl | rfl
  · have hgeom : (X ^ 16 - X : (ZMod 2)[X]) = (X ^ 2 - X) * ∑ k ∈ Finset.range 15, X ^ k := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero]; ring
    rw [pow_one]; exact (hgeom ▸ hcop16).of_mul_right_left
  · have hdiv4 : (X ^ 16 - X : (ZMod 2)[X]) =
        (X ^ (2 ^ 2) - X) * (X ^ 12 + X ^ 9 + X ^ 6 + X ^ 3 + 1) := by ring
    exact (hdiv4 ▸ hcop16).of_mul_right_left
  · exact hcop16

/-- `Fact` instance equipping `AdjoinRoot gf256PrimitivePoly` with its `Field` structure. -/
scoped instance instFactIrreducibleGf256PrimitivePoly : Fact (Irreducible gf256PrimitivePoly) :=
  ⟨irreducible_gf256PrimitivePoly⟩

/-- The canonical $8$-dimensional `ZMod 2`-power basis of
$\mathbb{F}_{256} = \mathrm{AdjoinRoot}(X^8 + X^4 + X^3 + X^2 + 1)$. -/
@[expose] noncomputable def gf256 : PowerBasis (ZMod 2) (AdjoinRoot gf256PrimitivePoly) where
  gen := AdjoinRoot.root gf256PrimitivePoly
  dim := 8
  basis := (AdjoinRoot.powerBasis monic_gf256PrimitivePoly.ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim _).trans natDegree_gf256PrimitivePoly))
  basis_eq_pow i := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl

@[simp] theorem gf256_dim : gf256.dim = 8 := rfl
@[simp] theorem gf256_gen : gf256.gen = AdjoinRoot.root gf256PrimitivePoly := rfl

/-- `Fintype` structure on $\mathbb{F}_{256} = \mathrm{AdjoinRoot}(X^8 + X^4 + X^3 + X^2 + 1)$. -/
noncomputable scoped instance instFintypeAdjoinRootGf256PrimitivePoly :
    Fintype (AdjoinRoot gf256PrimitivePoly) :=
  Fintype.ofEquiv (Fin gf256.dim → ZMod 2) (coordVecV gf256).symm.toEquiv
@[simp] theorem card_adjoinRoot_gf256PrimitivePoly :
    Fintype.card (AdjoinRoot gf256PrimitivePoly) = 256 := by
  rw [Fintype.card_congr (coordVecV gf256).toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    gf256_dim]; rfl

/-- Over $\mathbb{F}_{256}$, $\underline{v}(0) = (0, 0, 0, 0, 0, 0, 0, 0)^\top$. -/
theorem gf256_coordVecV_zero : coordVecV gf256 0 = ![0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [map_zero]; ext i; fin_cases i <;> rfl
/-- Over $\mathbb{F}_{256}$, $\underline{v}(1) = (1, 0, 0, 0, 0, 0, 0, 0)^\top$. -/
theorem gf256_coordVecV_one : coordVecV gf256 1 = ![1, 0, 0, 0, 0, 0, 0, 0] := by
  rw [coordVecV_one]; ext i; fin_cases i <;> rfl
/-- Over $\mathbb{F}_{256}$, $\underline{v}(\alpha) = (0, 1, 0, 0, 0, 0, 0, 0)^\top$. -/
theorem gf256_coordVecV_gen : coordVecV gf256 gf256.gen = ![0, 1, 0, 0, 0, 0, 0, 0] := by
  simpa only [pow_one] using (coordVecV_gen_pow gf256 (i := 1) (by decide : 1 < gf256.dim)).trans
    (by ext i; fin_cases i <;> rfl)
/-- Over $\mathbb{F}_{256}$, $\underline{v}(\alpha^7) = (0, 0, 0, 0, 0, 0, 0, 1)^\top$. -/
theorem gf256_coordVecV_gen_pow_seven :
    coordVecV gf256 (gf256.gen ^ 7) = ![0, 0, 0, 0, 0, 0, 0, 1] := by
  rw [coordVecV_gen_pow gf256 (by decide : 7 < gf256.dim)]; ext i; fin_cases i <;> rfl

/-- Over $\mathbb{F}_{256}$ with primitive polynomial $X^8 + X^4 + X^3 + X^2 + 1$,
$\underline{v}(\alpha^8) = (1, 0, 1, 1, 1, 0, 0, 0)^\top$. -/
theorem gf256_coordVecV_gen_pow_eight :
    coordVecV gf256 (gf256.gen ^ 8) = ![1, 0, 1, 1, 1, 0, 0, 0] := by
  have hroot : gf256.gen ^ 8 + gf256.gen ^ 4 + gf256.gen ^ 3 + gf256.gen ^ 2 + 1 = 0 :=
    gf256_root_rel
  have h2 : (2 : AdjoinRoot gf256PrimitivePoly) = 0 := algebra_zmod_two_eq_zero
  have h8 : gf256.gen ^ 8 = 1 + gf256.gen ^ 2 + gf256.gen ^ 3 + gf256.gen ^ 4 := by
    linear_combination hroot - (1 + gf256.gen ^ 2 + gf256.gen ^ 3 + gf256.gen ^ 4) * h2
  rw [h8, map_add, map_add, map_add, gf256_coordVecV_one,
    coordVecV_gen_pow gf256 (by decide : 2 < gf256.dim),
    coordVecV_gen_pow gf256 (by decide : 3 < gf256.dim),
    coordVecV_gen_pow gf256 (by decide : 4 < gf256.dim)]; ext i; fin_cases i <;> decide

/-- Disproof of $(1, 0, 1, 1, 0, 0, 0, 0)^\top$ for $\underline{v}(\alpha^8)$ under
$X^8 + X^4 + X^3 + X^2 + 1$ (`g_4 = 1`). -/
theorem gf256_coordVecV_gen_pow_eight_ne :
    coordVecV gf256 (gf256.gen ^ 8) ≠ ![1, 0, 1, 1, 0, 0, 0, 0] := by
  rw [gf256_coordVecV_gen_pow_eight]
  intro h; have h4 := congrFun h ⟨4, by decide⟩; revert h4; decide

/-- The degree-$3$ primitive polynomial $X^3 + X + 1 \in (\mathrm{ZMod}\,2)[X]$. -/
noncomputable def gf8PrimitivePoly : (ZMod 2)[X] := X ^ 3 + X + 1
lemma gf8PrimitivePoly_def : gf8PrimitivePoly = (X ^ 3 + X + 1 : (ZMod 2)[X]) := by rfl
theorem monic_gf8PrimitivePoly : gf8PrimitivePoly.Monic := by rw [gf8PrimitivePoly_def]; monicity!
@[simp] theorem natDegree_gf8PrimitivePoly : gf8PrimitivePoly.natDegree = 3 := by
  rw [gf8PrimitivePoly_def]; compute_degree!

/-- The cubic polynomial $X^3 + X + 1 \in (\mathrm{ZMod}\,2)[X]$ is irreducible. -/
theorem irreducible_gf8PrimitivePoly : Irreducible gf8PrimitivePoly := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · rw [natDegree_gf8PrimitivePoly]; decide
  · rw [IsRoot.def, gf8PrimitivePoly_def, eval_add, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- `Fact` instance equipping `AdjoinRoot gf8PrimitivePoly` with its `Field` structure. -/
scoped instance instFactIrreducibleGf8PrimitivePoly : Fact (Irreducible gf8PrimitivePoly) :=
  ⟨irreducible_gf8PrimitivePoly⟩

/-- The canonical $3$-dimensional `ZMod 2`-power basis of
$\mathbb{F}_8 = \mathrm{AdjoinRoot}(X^3 + X + 1)$. -/
@[expose] noncomputable def gf8 : PowerBasis (ZMod 2) (AdjoinRoot gf8PrimitivePoly) where
  gen := AdjoinRoot.root gf8PrimitivePoly
  dim := 3
  basis := (AdjoinRoot.powerBasis monic_gf8PrimitivePoly.ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim _).trans natDegree_gf8PrimitivePoly))
  basis_eq_pow i := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl

@[simp] theorem gf8_dim : gf8.dim = 3 := rfl
@[simp] theorem gf8_gen : gf8.gen = AdjoinRoot.root gf8PrimitivePoly := rfl

/-- `Fintype` structure on $\mathbb{F}_8 = \mathrm{AdjoinRoot}(X^3 + X + 1)$. -/
noncomputable scoped instance instFintypeAdjoinRootGf8PrimitivePoly :
    Fintype (AdjoinRoot gf8PrimitivePoly) :=
  Fintype.ofEquiv (Fin gf8.dim → ZMod 2) (coordVecV gf8).symm.toEquiv
@[simp] theorem card_adjoinRoot_gf8PrimitivePoly :
    Fintype.card (AdjoinRoot gf8PrimitivePoly) = 8 := by
  rw [Fintype.card_congr (coordVecV gf8).toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    gf8_dim]; rfl

/-- Companion matrices $A(\alpha^i)$ for $i = 0, \dots, 6$ in $\mathbb{F}_8$. -/
theorem gf8_companionRep_pow :
    companionRep gf8 (gf8.gen ^ 0) = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ∧
    companionRep gf8 (gf8.gen ^ 1) = Matrix.of ![![0, 0, 1], ![1, 0, 1], ![0, 1, 0]] ∧
    companionRep gf8 (gf8.gen ^ 2) = Matrix.of ![![0, 1, 0], ![0, 1, 1], ![1, 0, 1]] ∧
    companionRep gf8 (gf8.gen ^ 3) = Matrix.of ![![1, 0, 1], ![1, 1, 1], ![0, 1, 1]] ∧
    companionRep gf8 (gf8.gen ^ 4) = Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 1, 1]] ∧
    companionRep gf8 (gf8.gen ^ 5) = Matrix.of ![![1, 1, 1], ![1, 0, 0], ![1, 1, 0]] ∧
    companionRep gf8 (gf8.gen ^ 6) = Matrix.of ![![1, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
  have hroot : gf8.gen ^ 3 + gf8.gen + 1 = 0 := by
    have hm : AdjoinRoot.mk gf8PrimitivePoly (X ^ 3 + X + 1) = 0 :=
      (congrArg (AdjoinRoot.mk gf8PrimitivePoly) gf8PrimitivePoly_def).symm.trans AdjoinRoot.mk_self
    simpa only [gf8_gen, map_add, map_pow, AdjoinRoot.mk_X, map_one] using hm
  have h2 : (2 : AdjoinRoot gf8PrimitivePoly) = 0 := algebra_zmod_two_eq_zero
  have hv3 : coordVecV gf8 (gf8.gen ^ 3) = ![1, 1, 0] := by
    have h3 : gf8.gen ^ 3 = gf8.gen ^ 0 + gf8.gen ^ 1 := by
      linear_combination hroot - (1 + gf8.gen) * h2
    rw [h3, map_add, coordVecV_gen_pow gf8 (by decide : 0 < gf8.dim),
      coordVecV_gen_pow gf8 (by decide : 1 < gf8.dim)]; ext i; fin_cases i <;> decide
  have hA1 : companionRep gf8 gf8.gen = Matrix.of ![![0, 0, 1], ![1, 0, 1], ![0, 1, 0]] := by
    ext i j; rw [congrFun (companionRep_gen_col gf8 j) i]; fin_cases j
    · change coordVecV gf8 (gf8.gen ^ 1) i = _
      rw [coordVecV_gen_pow gf8 (by decide : 1 < gf8.dim)]; fin_cases i <;> rfl
    · change coordVecV gf8 (gf8.gen ^ 2) i = _
      rw [coordVecV_gen_pow gf8 (by decide : 2 < gf8.dim)]; fin_cases i <;> rfl
    · change coordVecV gf8 (gf8.gen ^ 3) i = _; rw [hv3]; fin_cases i <;> rfl
  simp_rw [companionRep_gen_pow gf8, hA1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Coordinate vectors $\underline{v}(\alpha^i)$ for $i = 0, \dots, 6$ in $\mathbb{F}_8$. -/
theorem gf8_coordVecV_pow :
    coordVecV gf8 (gf8.gen ^ 0) = ![1, 0, 0] ∧ coordVecV gf8 (gf8.gen ^ 1) = ![0, 1, 0] ∧
    coordVecV gf8 (gf8.gen ^ 2) = ![0, 0, 1] ∧ coordVecV gf8 (gf8.gen ^ 3) = ![1, 1, 0] ∧
    coordVecV gf8 (gf8.gen ^ 4) = ![0, 1, 1] ∧ coordVecV gf8 (gf8.gen ^ 5) = ![1, 1, 1] ∧
    coordVecV gf8 (gf8.gen ^ 6) = ![1, 0, 1] := by
  obtain ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩ := gf8_companionRep_pow
  simp_rw [coordVecV_gen_pow_eq_companionRep_col_zero gf8, hA0, hA1, hA2, hA3, hA4, hA5, hA6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext r; fin_cases r <;> rfl)

/-- Dual coordinate vectors $\underline{w}(\alpha^i)$ for $i = 0, \dots, 6$ in $\mathbb{F}_8$. -/
theorem gf8_coordVecW_pow :
    coordVecW gf8 (gf8.gen ^ 0) = ![1, 0, 0] ∧ coordVecW gf8 (gf8.gen ^ 1) = ![0, 0, 1] ∧
    coordVecW gf8 (gf8.gen ^ 2) = ![0, 1, 0] ∧ coordVecW gf8 (gf8.gen ^ 3) = ![1, 0, 1] ∧
    coordVecW gf8 (gf8.gen ^ 4) = ![0, 1, 1] ∧ coordVecW gf8 (gf8.gen ^ 5) = ![1, 1, 1] ∧
    coordVecW gf8 (gf8.gen ^ 6) = ![1, 1, 0] := by
  obtain ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩ := gf8_companionRep_pow
  have hw : ∀ γ, coordVecW gf8 γ = fun r ↦ companionRep gf8 γ ⟨0, gf8.dim_pos⟩ r := fun _ ↦ rfl
  simp_rw [hw, hA0, hA1, hA2, hA3, hA4, hA5, hA6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext r; fin_cases r <;> rfl)

/-- Transposed companion matrices $A^\top(\alpha^i)$ for $i = 0, \dots, 6$ in $\mathbb{F}_8$. -/
theorem gf8_companionTransposeRep_pow :
    companionTransposeRep gf8 (gf8.gen ^ 0) = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ∧
    companionTransposeRep gf8 (gf8.gen ^ 1) = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 1, 0]] ∧
    companionTransposeRep gf8 (gf8.gen ^ 2) = Matrix.of ![![0, 0, 1], ![1, 1, 0], ![0, 1, 1]] ∧
    companionTransposeRep gf8 (gf8.gen ^ 3) = Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 1, 1]] ∧
    companionTransposeRep gf8 (gf8.gen ^ 4) = Matrix.of ![![0, 1, 1], ![1, 1, 1], ![1, 0, 1]] ∧
    companionTransposeRep gf8 (gf8.gen ^ 5) = Matrix.of ![![1, 1, 1], ![1, 0, 1], ![1, 0, 0]] ∧
    companionTransposeRep gf8 (gf8.gen ^ 6) = Matrix.of ![![1, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
  obtain ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩ := gf8_companionRep_pow
  simp_rw [companionTransposeRep_eq_transpose gf8, hA0, hA1, hA2, hA3, hA4, hA5, hA6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Non-intertwining witness $A^\top(\alpha) \underline{v}(\alpha) \ne \underline{v}(\alpha^2)$
over $\mathbb{F}_8$. -/
theorem gf8_companionTransposeRep_mulVec_coordVecV_ne :
    (companionTransposeRep gf8 gf8.gen).mulVec (coordVecV gf8 gf8.gen) ≠
      coordVecV gf8 (gf8.gen ^ 2) := by
  obtain ⟨_, hv1, hv2, _⟩ := gf8_coordVecV_pow
  obtain ⟨_, hAT1, _⟩ := gf8_companionTransposeRep_pow
  have hv1' : coordVecV gf8 gf8.gen = ![0, 1, 0] := by simpa only [pow_one] using hv1
  have hAT1' : companionTransposeRep gf8 gf8.gen =
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 1, 0]] := by simpa only [pow_one] using hAT1
  rw [hAT1', hv1', hv2]; intro h; have h0 := congrFun h ⟨0, by decide⟩; revert h0; decide

/-- Symmetric non-intertwining witness $A(\alpha) \underline{w}(\alpha) \ne
\underline{w}(\alpha^2)$ over $\mathbb{F}_8$. -/
theorem gf8_companionRep_mulVec_coordVecW_ne :
    (companionRep gf8 gf8.gen).mulVec (coordVecW gf8 gf8.gen) ≠
      coordVecW gf8 (gf8.gen ^ 2) := by
  obtain ⟨_, hA1, _⟩ := gf8_companionRep_pow
  obtain ⟨_, hw1, hw2, _⟩ := gf8_coordVecW_pow
  have hA1' : companionRep gf8 gf8.gen =
      Matrix.of ![![0, 0, 1], ![1, 0, 1], ![0, 1, 0]] := by simpa only [pow_one] using hA1
  have hw1' : coordVecW gf8 gf8.gen = ![0, 0, 1] := by simpa only [pow_one] using hw1
  rw [hA1', hw1', hw2]; intro h; have h0 := congrFun h ⟨0, by decide⟩; revert h0; decide

/-- The degree-$2$ primitive polynomial $X^2 + X + 1 \in (\mathrm{ZMod}\,2)[X]$. -/
noncomputable def gf4PrimitivePoly : (ZMod 2)[X] := X ^ 2 + X + 1
lemma gf4PrimitivePoly_def : gf4PrimitivePoly = (X ^ 2 + X + 1 : (ZMod 2)[X]) := by rfl
theorem monic_gf4PrimitivePoly : gf4PrimitivePoly.Monic := by rw [gf4PrimitivePoly_def]; monicity!
@[simp] theorem natDegree_gf4PrimitivePoly : gf4PrimitivePoly.natDegree = 2 := by
  rw [gf4PrimitivePoly_def]; compute_degree!

/-- The quadratic polynomial $X^2 + X + 1 \in (\mathrm{ZMod}\,2)[X]$ is irreducible. -/
theorem irreducible_gf4PrimitivePoly : Irreducible gf4PrimitivePoly := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · rw [natDegree_gf4PrimitivePoly]; decide
  · rw [IsRoot.def, gf4PrimitivePoly_def, eval_add, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- `Fact` instance equipping `AdjoinRoot gf4PrimitivePoly` with its `Field` structure. -/
scoped instance instFactIrreducibleGf4PrimitivePoly : Fact (Irreducible gf4PrimitivePoly) :=
  ⟨irreducible_gf4PrimitivePoly⟩

/-- The canonical $2$-dimensional `ZMod 2`-power basis of
$\mathbb{F}_4 = \mathrm{AdjoinRoot}(X^2 + X + 1)$. -/
@[expose] noncomputable def gf4 : PowerBasis (ZMod 2) (AdjoinRoot gf4PrimitivePoly) where
  gen := AdjoinRoot.root gf4PrimitivePoly
  dim := 2
  basis := (AdjoinRoot.powerBasis monic_gf4PrimitivePoly.ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim _).trans natDegree_gf4PrimitivePoly))
  basis_eq_pow i := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl

@[simp] theorem gf4_dim : gf4.dim = 2 := rfl
@[simp] theorem gf4_gen : gf4.gen = AdjoinRoot.root gf4PrimitivePoly := rfl

/-- `Fintype` structure on $\mathbb{F}_4 = \mathrm{AdjoinRoot}(X^2 + X + 1)$. -/
noncomputable scoped instance instFintypeAdjoinRootGf4PrimitivePoly :
    Fintype (AdjoinRoot gf4PrimitivePoly) :=
  Fintype.ofEquiv (Fin gf4.dim → ZMod 2) (coordVecV gf4).symm.toEquiv
@[simp] theorem card_adjoinRoot_gf4PrimitivePoly :
    Fintype.card (AdjoinRoot gf4PrimitivePoly) = 4 := by
  rw [Fintype.card_congr (coordVecV gf4).toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    gf4_dim]; rfl

private lemma gf4_root_rel : gf4.gen ^ 2 + gf4.gen + 1 = 0 := by
  have hm : AdjoinRoot.mk gf4PrimitivePoly (X ^ 2 + X + 1) = 0 :=
    (congrArg (AdjoinRoot.mk gf4PrimitivePoly) gf4PrimitivePoly_def).symm.trans AdjoinRoot.mk_self
  simpa only [gf4_gen, map_add, map_pow, AdjoinRoot.mk_X, map_one] using hm

/-- Defining quadratic relation $\alpha^2 = \alpha + 1$ in $\mathbb{F}_4$. -/
theorem gf4_gen_sq : gf4.gen ^ 2 = gf4.gen + 1 := by
  have h2 : (2 : AdjoinRoot gf4PrimitivePoly) = 0 := algebra_zmod_two_eq_zero
  linear_combination gf4_root_rel - (gf4.gen + 1) * h2

/-- Multiplicative order identity $\alpha^3 = 1$ in $\mathbb{F}_4^\times$. -/
theorem gf4_gen_pow_three : gf4.gen ^ 3 = 1 := by
  linear_combination (gf4.gen - 1) * gf4_root_rel

theorem gf4_gen_ne_zero : gf4.gen ≠ 0 := by
  intro h; have h3 := gf4_gen_pow_three; rw [h, zero_pow (by decide)] at h3; exact zero_ne_one h3
theorem gf4_gen_ne_one : gf4.gen ≠ 1 := by
  intro h; have h2 := gf4_gen_sq; rw [h, one_pow] at h2
  have h0 : (1 : AdjoinRoot gf4PrimitivePoly) + 1 = 0 := by
    simpa only [one_add_one_eq_two] using
      (algebra_zmod_two_eq_zero (R := AdjoinRoot gf4PrimitivePoly))
  rw [h0] at h2; exact one_ne_zero h2

end ConcreteWitnesses
end Papers.arxiv_2506_15636
