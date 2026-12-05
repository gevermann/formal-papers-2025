module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSS
public import PaperLib.InformationTheory.Coding.CSSCode

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Background, CSS Codes, Logical Operators, Rates, Transversality, and Addressability

This module formalizes Sections 1 and 2 of Jérôme Guyot and Samuel Jaques,
*On the Addressability Problem on CSS Codes* (`arXiv:2502.13889`), building on the canonical
`InformationTheory.CSSCode` and `Coding.cssQuantumCode` carriers from `PaperLib`:

## Main definitions

* `UnitaryOp`: unitary operators (`QuditSpace F ι ≃ₗᵢ[ℂ] QuditSpace F ι`) on `n` qudits over `F`,
  together with operator composition `compUnitary`, `stdQuditPauliUnitary`, and `unitaryOfMatrix`.
* `cssCodespace`: the complex CSS codespace `Coding.cssQuantumCode Q.xStabilizer Q.zCode`.
* `IsLogicalOp`, `IsLogicalIdentity`: codespace-preserving and codespace-fixing unitaries.
* `codeRate`, `classicalCodeRate`: quantum and classical code rates.
* `IsTransversal`: transversality with respect to a partition of physical qudits.
* `CSSLogicalBasis`: a symplectic-dual pair of logical `X`/`Z` Pauli representatives inducing an
  isometric encoding `CSSLogicalBasis.encode`.
* `placeUnitary`, `placeDisjointTuples`: placement of a `p`-qudit unitary on an ordered tuple or a
  finite set of pairwise disjoint ordered tuples of logical qudits.
* `IsAddressable`, `IsParallelAddressable`, `IsPartialAddressable`: exact and up-to-phase
  addressability notions (Section 2).

## Main results

* `mem_cssCodespace_iff_stabilized`: exact characterization of `cssCodespace Q` as the common
  `+1`-eigenspace of `X`- and `Z`-stabilizer Pauli operators.
* `stdQuditPauli_acts_as_scalar_on_codespace_iff`: a generalized Pauli operator acts as a nonzero
  scalar on `cssCodespace Q` iff its `X`-part lies in `Q.xStabilizer` and `Z`-part in
  `Q.zStabilizer`.
* `isLogicalOp_iff_conj_logicalIdentity` (Proposition `cond_valid_unitary`): a unitary `L` is a
  logical operator iff `L I(C) L† ⊆ I(C)`.
* `css_codeRate_eq_add_sub_one`, `css_codeRate_bounds` (Proposition `prop:code-rates`):
  `ρ = ρ' + ρ'' - 1` and `2 ρ'' - 1 ≤ ρ ≤ 2 ρ' - 1`.
* `exists_cssLogicalBasis`: every CSS code admits a canonical `CSSLogicalBasis`.
* `isAddressable_iff_isParallelAddressable` (Section 2 Lemma): equivalence of `P`-addressability
  and `P`-parallel addressability when `P` is closed under composition.
-/

public section

namespace Papers.arxiv_2502_13889

open scoped InnerProductSpace Matrix BigOperators
open InformationTheory Coding TauCeti

/-! ### 1. Unitary operators and generalized Pauli unitaries -/

/-- Unitary operators on the `ι`-qudit Hilbert space `Coding.QuditSpace F ι`. -/
abbrev UnitaryOp (F ι : Type*) [Fintype F] [Fintype ι] [DecidableEq ι] : Type _ :=
  QuditSpace F ι ≃ₗᵢ[ℂ] QuditSpace F ι

section UnitaryOps

variable {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι]

/-- Operator composition `U ∘ V` of unitary operators (`(compUnitary U V) ψ = U (V ψ)`). -/
noncomputable def compUnitary (U V : UnitaryOp F ι) : UnitaryOp F ι :=
  V.trans U

@[simp]
theorem compUnitary_apply (U V : UnitaryOp F ι) (ψ : QuditSpace F ι) :
    compUnitary U V ψ = U (V ψ) := by rfl

@[simp]
theorem compUnitary_refl_left (U : UnitaryOp F ι) :
    compUnitary (LinearIsometryEquiv.refl ℂ _) U = U := by
  ext ψ; rfl

@[simp]
theorem compUnitary_refl_right (U : UnitaryOp F ι) :
    compUnitary U (LinearIsometryEquiv.refl ℂ _) = U := by
  ext ψ; rfl

theorem compUnitary_assoc (U V W : UnitaryOp F ι) :
    compUnitary (compUnitary U V) W = compUnitary U (compUnitary V W) := by
  ext ψ; rfl

@[simp]
theorem compUnitary_symm_left (U : UnitaryOp F ι) :
    compUnitary U.symm U = LinearIsometryEquiv.refl ℂ _ := by
  ext ψ; simp [compUnitary]

@[simp]
theorem compUnitary_symm_right (U : UnitaryOp F ι) :
    compUnitary U U.symm = LinearIsometryEquiv.refl ℂ _ := by
  ext ψ; simp [compUnitary]

/-- Conjugation `U ∘ A ∘ U†` of a linear operator `A` by a unitary `U`. -/
noncomputable def conjByUnitary (U : UnitaryOp F ι)
    (A : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :
    QuditSpace F ι →ₗ[ℂ] QuditSpace F ι :=
  U.toLinearMap.comp (A.comp U.symm.toLinearMap)

@[simp]
theorem conjByUnitary_apply (U : UnitaryOp F ι)
    (A : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) (ψ : QuditSpace F ι) :
    conjByUnitary U A ψ = U (A (U.symm ψ)) := by rfl

/-- Conjugation `U V U†` of a unitary operator `V` by a unitary `U`. -/
noncomputable def conjUnitary (U V : UnitaryOp F ι) : UnitaryOp F ι :=
  compUnitary U (compUnitary V U.symm)

@[simp]
theorem conjUnitary_apply (U V : UnitaryOp F ι) (ψ : QuditSpace F ι) :
    conjUnitary U V ψ = U (V (U.symm ψ)) := by rfl

/-- Composition of a list of unitaries from left to right (`[U₁, ..., U_m] ↦ U₁ ∘ ... ∘ U_m`). -/
noncomputable def prodUnitary : List (UnitaryOp F ι) → UnitaryOp F ι
  | [] => LinearIsometryEquiv.refl ℂ _
  | U :: Us => compUnitary U (prodUnitary Us)

@[simp]
theorem prodUnitary_nil :
    prodUnitary ([] : List (UnitaryOp F ι)) = LinearIsometryEquiv.refl ℂ _ := by rfl

@[simp]
theorem prodUnitary_cons (U : UnitaryOp F ι) (Us : List (UnitaryOp F ι)) :
    prodUnitary (U :: Us) = compUnitary U (prodUnitary Us) := by rfl

theorem prodUnitary_append (Us Vs : List (UnitaryOp F ι)) :
    prodUnitary (Us ++ Vs) = compUnitary (prodUnitary Us) (prodUnitary Vs) := by
  induction Us with
  | nil => simp
  | cons U Us ih => simp [ih, compUnitary_assoc]

/-- Scalar multiplication of a unitary operator by a unit-modulus complex phase `c`. -/
noncomputable def smulUnitary (c : ℂ) (hc : ‖c‖ = 1) (U : UnitaryOp F ι) : UnitaryOp F ι where
  toLinearEquiv :=
    { toFun := fun ψ ↦ c • U ψ
      invFun := fun ψ ↦ U.symm (c⁻¹ • ψ)
      map_add' := fun x y ↦ by simp [smul_add]
      map_smul' := fun a x ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact smul_comm c a (U x)
      left_inv := fun ψ ↦ by
        have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
        dsimp only
        rw [inv_smul_smul₀ hc0, LinearIsometryEquiv.symm_apply_apply]
      right_inv := fun ψ ↦ by
        have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
        dsimp only
        rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hc0] }
  norm_map' := fun ψ ↦ by
    change ‖c • U ψ‖ = ‖ψ‖
    simp [norm_smul, hc]

@[simp]
theorem smulUnitary_apply (c : ℂ) (hc : ‖c‖ = 1) (U : UnitaryOp F ι)
    (ψ : QuditSpace F ι) : smulUnitary c hc U ψ = c • U ψ := by rfl

/-- Unitary operator on `QuditSpace F ι` induced by a unitary matrix over `ι → F`. -/
noncomputable def unitaryOfMatrix [DecidableEq F]
    (M : Matrix.unitaryGroup (ι → F) ℂ) : UnitaryOp F ι where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp)
      invFun := fun ψ ↦ WithLp.toLp 2 ((star (M : Matrix (ι → F) (ι → F) ℂ)) *ᵥ ψ.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
      left_inv := fun ψ ↦ by
        ext i
        have hM : star (M : Matrix (ι → F) (ι → F) ℂ) * (M : Matrix (ι → F) (ι → F) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp M.2
        simp [Matrix.mulVec_mulVec, hM]
      right_inv := fun ψ ↦ by
        ext i
        have hM : (M : Matrix (ι → F) (ι → F) ℂ) * star (M : Matrix (ι → F) (ι → F) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff.mp M.2
        simp [Matrix.mulVec_mulVec, hM] }
  norm_map' := fun ψ ↦ by
    change ‖WithLp.toLp 2 ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp)‖ = ‖ψ‖
    have hM : star (M : Matrix (ι → F) (ι → F) ℂ) * (M : Matrix (ι → F) (ι → F) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp M.2
    have hsq : ‖WithLp.toLp 2 ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hinner :
          ⟪WithLp.toLp 2 ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp),
            WithLp.toLp 2 ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp)⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        change (M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp ⬝ᵥ
            star ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp) = ψ.ofLp ⬝ᵥ star ψ.ofLp
        rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        change (star ψ.ofLp ᵥ* (star (M : Matrix (ι → F) (ι → F) ℂ) *
          (M : Matrix (ι → F) (ι → F) ℂ))) ⬝ᵥ ψ.ofLp = ψ.ofLp ⬝ᵥ star ψ.ofLp
        rw [hM, Matrix.vecMul_one, dotProduct_comm]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
      have hre : ((‖WithLp.toLp 2 ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) : ℂ) =
          ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow] using hinner
      exact Complex.ofReal_injective hre
    nlinarith [norm_nonneg (WithLp.toLp 2 ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp)),
      norm_nonneg ψ]

@[simp]
theorem unitaryOfMatrix_apply [DecidableEq F]
    (M : Matrix.unitaryGroup (ι → F) ℂ) (ψ : QuditSpace F ι) (x : ι → F) :
    (unitaryOfMatrix M ψ).ofLp x = ((M : Matrix (ι → F) (ι → F) ℂ) *ᵥ ψ.ofLp) x := by rfl

end UnitaryOps

section StdQuditPauliUnitary

private lemma norm_primitiveChar {F : Type*} [Field F] [Finite F] (x : F) :
    ‖AddChar.FiniteField.primitiveChar_to_Complex F x‖ = 1 := by
  have := Fintype.ofFinite F
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hpow : (ψ x) ^ Fintype.card F = 1 := by
    rw [← ψ.map_nsmul_eq_pow]
    have hx : Fintype.card F • x = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := x))
    rw [hx, ψ.map_zero_eq_one]
  have hnorm_pow : ‖ψ x‖ ^ Fintype.card F = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have hge : 0 ≤ ‖ψ x‖ := norm_nonneg _
  exact (pow_left_inj₀ hge zero_le_one hpos.ne').mp (by rw [hnorm_pow, one_pow])

private lemma exists_primitiveChar_ne_one {F : Type*} [Field F] [Finite F] :
    ∃ t : F, AddChar.FiniteField.primitiveChar_to_Complex F t ≠ 1 := by
  have hprim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hne : (AddChar.FiniteField.primitiveChar_to_Complex F).mulShift (1 : F) ≠ 1 :=
    hprim one_ne_zero
  by_contra hall
  push Not at hall
  apply hne
  ext t
  simpa using hall t

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]

/-- The standard generalized Pauli operator `Coding.stdQuditPauli a b` packaged as a `UnitaryOp`. -/
noncomputable def stdQuditPauliUnitary (a b : ι → F) : UnitaryOp F ι where
  toLinearEquiv :=
    { toFun := stdQuditPauli a b
      invFun := fun u ↦
        AddChar.FiniteField.primitiveChar_to_Complex F (-(b ⬝ᵥ a)) • stdQuditPauli (-a) (-b) u
      map_add' := (stdQuditPauli a b).map_add
      map_smul' := (stdQuditPauli a b).map_smul
      left_inv := fun u ↦ by
        ext x
        dsimp only
        rw [PiLp.smul_apply, smul_eq_mul, stdQuditPauli_apply, stdQuditPauli_apply,
          sub_neg_eq_add, add_sub_cancel_right]
        let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
        have hdot : -(b ⬝ᵥ a) + (-b) ⬝ᵥ x + b ⬝ᵥ (x + a) = 0 := by
          rw [neg_dotProduct, dotProduct_add]; ring
        calc
          ψ (-(b ⬝ᵥ a)) * (ψ ((-b) ⬝ᵥ x) * (ψ (b ⬝ᵥ (x + a)) * u.ofLp x))
              = (ψ (-(b ⬝ᵥ a)) * ψ ((-b) ⬝ᵥ x) * ψ (b ⬝ᵥ (x + a))) * u.ofLp x := by ring
          _ = ψ (-(b ⬝ᵥ a) + (-b) ⬝ᵥ x + b ⬝ᵥ (x + a)) * u.ofLp x := by
                rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
          _ = u.ofLp x := by rw [hdot, ψ.map_zero_eq_one, one_mul]
      right_inv := fun u ↦ by
        ext x
        dsimp only
        rw [stdQuditPauli_apply, PiLp.smul_apply, smul_eq_mul, stdQuditPauli_apply,
          sub_neg_eq_add, sub_add_cancel]
        let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
        have hdot : b ⬝ᵥ x + -(b ⬝ᵥ a) + (-b) ⬝ᵥ (x - a) = 0 := by
          rw [neg_dotProduct, dotProduct_sub]; ring
        calc
          ψ (b ⬝ᵥ x) * (ψ (-(b ⬝ᵥ a)) * (ψ ((-b) ⬝ᵥ (x - a)) * u.ofLp x))
              = (ψ (b ⬝ᵥ x) * ψ (-(b ⬝ᵥ a)) * ψ ((-b) ⬝ᵥ (x - a))) * u.ofLp x := by ring
          _ = ψ (b ⬝ᵥ x + -(b ⬝ᵥ a) + (-b) ⬝ᵥ (x - a)) * u.ofLp x := by
                rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
          _ = u.ofLp x := by rw [hdot, ψ.map_zero_eq_one, one_mul] }
  norm_map' := fun u ↦ by
    change ‖stdQuditPauli a b u‖ = ‖u‖
    have hsq : ‖stdQuditPauli a b u‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, stdQuditPauli_apply, norm_mul, norm_primitiveChar,
        one_mul]
      exact (Equiv.subRight a).sum_comp (fun y ↦ ‖u.ofLp y‖ ^ 2)
    nlinarith [norm_nonneg (stdQuditPauli a b u), norm_nonneg u]

@[simp]
theorem stdQuditPauliUnitary_toLinearMap (a b : ι → F) :
    (stdQuditPauliUnitary a b).toLinearMap = stdQuditPauli a b := by rfl

@[simp]
theorem stdQuditPauliUnitary_apply (a b : ι → F) (u : QuditSpace F ι) :
    stdQuditPauliUnitary a b u = stdQuditPauli a b u := by rfl

end StdQuditPauliUnitary

/-! ### 2. CSS codespace, stabilizer characterization, and Proposition `cond_valid_unitary` -/

section CSSCodespace

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [Fintype mX] [Fintype mZ]

/-- The quantum codespace `CSS(Q.xStabilizer, Q.zStabilizer)` associated with a CSS code `Q`. -/
noncomputable def cssCodespace (Q : CSSCode F mX mZ ι) : Submodule ℂ (QuditSpace F ι) :=
  cssQuantumCode Q.xStabilizer Q.zCode

/-- The dimension of `cssCodespace Q` is `|F| ^ Q.logicalDim`. -/
theorem finrank_cssCodespace [Fintype F] (Q : CSSCode F mX mZ ι) :
    Module.finrank ℂ (cssCodespace Q) = Fintype.card F ^ Q.logicalDim := by
  rw [cssCodespace, finrank_cssQuantumCode Q.xStabilizer_le_zCode, Q.logicalDim_def]

/-- Every CSS codespace is nontrivial (has dimension at least `1`). -/
theorem cssCodespace_ne_bot [Finite F] (Q : CSSCode F mX mZ ι) : cssCodespace Q ≠ ⊥ := by
  have := Fintype.ofFinite F
  intro hbot
  have hfin := finrank_cssCodespace Q
  rw [hbot, finrank_bot] at hfin
  exact (pow_ne_zero _ Fintype.card_ne_zero) hfin.symm

/-- Every `X`-stabilizer operator fixes every vector in `cssCodespace Q`. -/
theorem stdQuditPauli_x_eq_self_of_mem_cssCodespace [Finite F] (Q : CSSCode F mX mZ ι)
    {a : ι → F} (ha : a ∈ Q.xStabilizer) {u : QuditSpace F ι} (hu : u ∈ cssCodespace Q) :
    stdQuditPauli a 0 u = u := by
  rw [cssCodespace, cssQuantumCode_def] at hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy])
    (fun c x _ hx ↦ by rw [map_smul, hx]) hu
  rintro _ ⟨x, -, rfl⟩
  ext y
  simp only [stdQuditPauli_apply, zero_dotProduct, AddChar.map_zero_eq_one, one_mul]
  have hiff : (y - a) - x ∈ Q.xStabilizer ↔ y - x ∈ Q.xStabilizer := by
    have heq : (y - a) - x = (y - x) - a := by abel
    rw [heq]
    exact ⟨fun h ↦ by simpa using Q.xStabilizer.add_mem h ha,
      fun h ↦ Q.xStabilizer.sub_mem h ha⟩
  by_cases hy : y - x ∈ Q.xStabilizer
  · rw [cssCosetVector_apply_of_mem (hiff.mpr hy), cssCosetVector_apply_of_mem hy]
  · rw [cssCosetVector_apply_of_notMem (mt hiff.mp hy), cssCosetVector_apply_of_notMem hy]

/-- Every `Z`-stabilizer operator fixes every vector in `cssCodespace Q`. -/
theorem stdQuditPauli_z_eq_self_of_mem_cssCodespace [Finite F] (Q : CSSCode F mX mZ ι)
    {b : ι → F} (hb : b ∈ Q.zStabilizer) {u : QuditSpace F ι} (hu : u ∈ cssCodespace Q) :
    stdQuditPauli 0 b u = u := by
  rw [cssCodespace, cssQuantumCode_def] at hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy])
    (fun c x _ hx ↦ by rw [map_smul, hx]) hu
  rintro _ ⟨x, hx, rfl⟩
  ext y
  simp only [stdQuditPauli_apply, sub_zero]
  by_cases hy : y - x ∈ Q.xStabilizer
  · have hyz : y ∈ Q.zCode := by
      have hadd := Q.zCode.add_mem (Q.xStabilizer_le_zCode hy) hx
      simpa using hadd
    have hdot : b ⬝ᵥ y = 0 := by
      have hb' : b ∈ Q.zCode.euclideanDual := by rwa [Q.euclideanDual_zCode]
      exact (Submodule.mem_euclideanDual'.mp hb') y hyz
    rw [hdot, AddChar.map_zero_eq_one, one_mul]
  · rw [cssCosetVector_apply_of_notMem hy, mul_zero]

/-- Combined `X`- and `Z`-stabilizers fix every vector in `cssCodespace Q`. -/
theorem stdQuditPauli_eq_self_of_mem_stabilizer [Finite F] (Q : CSSCode F mX mZ ι)
    {a b : ι → F} (ha : a ∈ Q.xStabilizer) (hb : b ∈ Q.zStabilizer)
    {u : QuditSpace F ι} (hu : u ∈ cssCodespace Q) :
    stdQuditPauli a b u = u := by
  have hcomp : stdQuditPauli a b u = stdQuditPauli 0 b (stdQuditPauli a 0 u) := by
    ext x; simp [stdQuditPauli_apply]
  rw [hcomp, stdQuditPauli_x_eq_self_of_mem_cssCodespace Q ha hu,
    stdQuditPauli_z_eq_self_of_mem_cssCodespace Q hb hu]

/-- Section 1.2 characterization: `cssCodespace Q` is the exact common `+1`-eigenspace of all
`X`-stabilizers `stdQuditPauli a 0` (`a ∈ Q.xStabilizer`) and `Z`-stabilizers
`stdQuditPauli 0 b` (`b ∈ Q.zStabilizer`). -/
theorem mem_cssCodespace_iff_stabilized [Finite F] (Q : CSSCode F mX mZ ι) (u : QuditSpace F ι) :
    u ∈ cssCodespace Q ↔
      (∀ a ∈ Q.xStabilizer, stdQuditPauli a 0 u = u) ∧
      (∀ b ∈ Q.zStabilizer, stdQuditPauli 0 b u = u) := by
  classical
  have := Fintype.ofFinite F
  refine ⟨fun hu ↦ ⟨fun a ha ↦ stdQuditPauli_x_eq_self_of_mem_cssCodespace Q ha hu,
    fun b hb ↦ stdQuditPauli_z_eq_self_of_mem_cssCodespace Q hb hu⟩, fun ⟨hX, hZ⟩ ↦ ?_⟩
  have hsupp : ∀ y : ι → F, y ∉ Q.zCode → u.ofLp y = 0 := by
    intro y hy
    have hnot : y ∉ Q.zStabilizer.euclideanDual := by rwa [Q.euclideanDual_zStabilizer]
    rw [Submodule.mem_euclideanDual] at hnot
    push Not at hnot
    obtain ⟨b, hb, hby⟩ := hnot
    obtain ⟨t, ht⟩ := exists_primitiveChar_ne_one (F := F)
    let b' : ι → F := (t * (b ⬝ᵥ y)⁻¹) • b
    have hb' : b' ∈ Q.zStabilizer := Q.zStabilizer.smul_mem _ hb
    have hdot : b' ⬝ᵥ y = t := by
      simp [b', smul_dotProduct, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hby]
    have hfix := congrArg (fun v : QuditSpace F ι ↦ v.ofLp y) (hZ b' hb')
    simp only [stdQuditPauli_apply, sub_zero, hdot] at hfix
    by_contra hu0
    exact ht (mul_right_cancel₀ hu0 (by simpa using hfix))
  have hconst : ∀ y : ι → F, ∀ a ∈ Q.xStabilizer, u.ofLp (y - a) = u.ofLp y := by
    intro y a ha
    have hfix := congrArg (fun v : QuditSpace F ι ↦ v.ofLp y) (hX a ha)
    simpa [stdQuditPauli_apply] using hfix
  let s : Finset (ι → F) := Finset.univ.filter (· ∈ Q.zCode)
  have hcard_pos : (0 : ℝ) < Real.sqrt (Nat.card Q.xStabilizer) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  have hcard_ne : (Nat.card Q.xStabilizer : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have hsqrt_ne : ((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hcard_pos.ne'
  have hu_eq :
      u = ∑ x ∈ s,
        (((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ) / (Nat.card Q.xStabilizer : ℂ) *
          u.ofLp x) • cssCosetVector Q.xStabilizer x := by
    ext y
    change u.ofLp y =
      ((∑ x ∈ s, (((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ) /
          (Nat.card Q.xStabilizer : ℂ) * u.ofLp x) • cssCosetVector Q.xStabilizer x) :
        QuditSpace F ι).ofLp y
    have hsum :
        ((∑ x ∈ s, (((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ) /
            (Nat.card Q.xStabilizer : ℂ) * u.ofLp x) • cssCosetVector Q.xStabilizer x) :
          QuditSpace F ι).ofLp y =
        ∑ x ∈ s, (((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ) /
            (Nat.card Q.xStabilizer : ℂ) * u.ofLp x) * (cssCosetVector Q.xStabilizer x).ofLp y := by
      have h := map_sum (EuclideanSpace.projₗ y : QuditSpace F ι →ₗ[ℂ] ℂ)
        (fun x ↦ (((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ) /
          (Nat.card Q.xStabilizer : ℂ) * u.ofLp x) • cssCosetVector Q.xStabilizer x) s
      simp [EuclideanSpace.projₗ] at h ⊢
    rw [hsum]
    by_cases hy : y ∈ Q.zCode
    · have hterm : ∀ x ∈ s,
          (((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ) / (Nat.card Q.xStabilizer : ℂ) *
              u.ofLp x) * (cssCosetVector Q.xStabilizer x).ofLp y =
          if y - x ∈ Q.xStabilizer then
            ((Nat.card Q.xStabilizer : ℂ)⁻¹) * u.ofLp y
          else 0 := by
        intro x _
        by_cases hyx : y - x ∈ Q.xStabilizer
        · simp only [hyx, ↓reduceIte, cssCosetVector_apply_of_mem hyx]
          have hux : u.ofLp x = u.ofLp y := by
            have := hconst y (y - x) hyx
            simpa using this
          rw [hux]
          field_simp [hsqrt_ne, hcard_ne]
        · simp only [hyx, ↓reduceIte, cssCosetVector_apply_of_notMem hyx, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hfilter_card : (s.filter fun x ↦ y - x ∈ Q.xStabilizer).card =
          Nat.card Q.xStabilizer := by
        let e : Q.xStabilizer ≃ {x // x ∈ s.filter fun x ↦ y - x ∈ Q.xStabilizer} :=
          { toFun := fun a ↦ ⟨y - a.1, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · exact Q.zCode.sub_mem hy (Q.xStabilizer_le_zCode a.2)
              · simp [a.2]⟩
            invFun := fun x ↦ ⟨y - x.1, (Finset.mem_filter.mp x.2).2⟩
            left_inv := fun a ↦ by ext; simp
            right_inv := fun x ↦ by ext; simp }
        rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe]
      rw [hfilter_card, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
    · rw [hsupp y hy]
      symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' : x ∈ Q.zCode := (Finset.mem_filter.mp hx).2
      have hnyx : y - x ∉ Q.xStabilizer := by
        intro hyx
        have : y ∈ Q.zCode := by
          have := Q.zCode.add_mem (Q.xStabilizer_le_zCode hyx) hx'
          simpa using this
        exact hy this
      rw [cssCosetVector_apply_of_notMem hnyx, mul_zero]
  rw [hu_eq]
  exact Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _
    (cssCosetVector_mem_cssQuantumCode (Finset.mem_filter.mp hx).2)

/-- A generalized Pauli `stdQuditPauli a b` acts as a scalar `μ • id` on `cssCodespace Q`
if and only if `a ∈ Q.xStabilizer`, `b ∈ Q.zStabilizer`, and `μ = 1`. -/
theorem stdQuditPauli_acts_as_scalar_on_codespace_iff [Finite F] (Q : CSSCode F mX mZ ι)
    (a b : ι → F) (μ : ℂ) :
    (∀ u ∈ cssCodespace Q, stdQuditPauli a b u = μ • u) ↔
      a ∈ Q.xStabilizer ∧ b ∈ Q.zStabilizer ∧ μ = 1 := by
  have := Fintype.ofFinite F
  refine ⟨fun hact ↦ ?_, fun ⟨ha, hb, hμ1⟩ u hu ↦ by
    rw [hμ1, one_smul]
    exact stdQuditPauli_eq_self_of_mem_stabilizer Q ha hb hu⟩
  have hsqrt_ne : ((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne')
  have h0 : cssCosetVector Q.xStabilizer 0 ∈ cssCodespace Q :=
    cssCosetVector_mem_cssQuantumCode Q.zCode.zero_mem
  have ha : a ∈ Q.xStabilizer := by
    have heq := congrArg (fun v : QuditSpace F ι ↦ v.ofLp a) (hact _ h0)
    simp only [stdQuditPauli_apply, sub_self, PiLp.smul_apply, smul_eq_mul] at heq
    rw [cssCosetVector_apply_of_mem (by simp : (0 : ι → F) - 0 ∈ Q.xStabilizer)] at heq
    by_contra ha_not
    rw [cssCosetVector_apply_of_notMem (by simpa using ha_not), mul_zero] at heq
    have hψ_ne : AddChar.FiniteField.primitiveChar_to_Complex F (b ⬝ᵥ a) ≠ 0 := by
      intro hz; have := norm_primitiveChar (b ⬝ᵥ a); rw [hz, norm_zero] at this; norm_num at this
    exact (mul_ne_zero hψ_ne hsqrt_ne) heq
  have hval : ∀ x ∈ Q.zCode, AddChar.FiniteField.primitiveChar_to_Complex F (b ⬝ᵥ x) = μ := by
    intro x hx
    have hmem : cssCosetVector Q.xStabilizer x ∈ cssCodespace Q :=
      cssCosetVector_mem_cssQuantumCode hx
    have heq := congrArg (fun v : QuditSpace F ι ↦ v.ofLp x) (hact _ hmem)
    simp only [stdQuditPauli_apply, PiLp.smul_apply, smul_eq_mul] at heq
    have hxa : (x - a) - x ∈ Q.xStabilizer := by
      have : (x - a) - x = -a := by abel
      rw [this]; exact Q.xStabilizer.neg_mem ha
    rw [cssCosetVector_apply_of_mem hxa, cssCosetVector_apply_of_mem (by simp)] at heq
    exact mul_right_cancel₀ hsqrt_ne heq
  have hμ1 : μ = 1 := by
    have := hval 0 Q.zCode.zero_mem
    simpa using this.symm
  have hb : b ∈ Q.zStabilizer := by
    rw [← Q.euclideanDual_zCode, Submodule.mem_euclideanDual']
    intro x hx
    by_contra hbx
    obtain ⟨t, ht⟩ := exists_primitiveChar_ne_one (F := F)
    have htx : (t * (b ⬝ᵥ x)⁻¹) • x ∈ Q.zCode := Q.zCode.smul_mem _ hx
    have h1 := hval _ htx
    have hdot : b ⬝ᵥ ((t * (b ⬝ᵥ x)⁻¹) • x) = t := by
      rw [dotProduct_smul, smul_eq_mul]
      field_simp [hbx]
    rw [hdot, hμ1] at h1
    exact ht h1
  exact ⟨ha, hb, hμ1⟩

end CSSCodespace

section LogicalOps

/-- A unitary `L` is a *logical operator* on a quantum codespace `C` if `L(C) ⊆ C`. -/
@[expose] def IsLogicalOp {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : Submodule ℂ (QuditSpace F ι)) (L : UnitaryOp F ι) : Prop :=
  ∀ ψ ∈ C, L ψ ∈ C

/-- A linear operator `S` is a *logical identity* on `C` if it fixes every vector in `C`. -/
@[expose] def IsLogicalIdentity {F ι : Type*} (C : Submodule ℂ (QuditSpace F ι))
    (S : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) : Prop :=
  ∀ ψ ∈ C, S ψ = ψ

/-- A unitary `S` is a *unitary logical identity* on `C` if it fixes every vector in `C`. -/
@[expose] def IsUnitaryLogicalIdentity {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : Submodule ℂ (QuditSpace F ι)) (S : UnitaryOp F ι) : Prop :=
  ∀ ψ ∈ C, S ψ = ψ

/-- On a finite-dimensional Hilbert space, a unitary `L` preserves `C` iff `L†` preserves `C`. -/
theorem isLogicalOp_symm_iff {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : Submodule ℂ (QuditSpace F ι)) (L : UnitaryOp F ι) :
    IsLogicalOp C L.symm ↔ IsLogicalOp C L := by
  have hfwd : ∀ (U : UnitaryOp F ι), IsLogicalOp C U → IsLogicalOp C U.symm := by
    intro U hU
    have hle : C.map U.toLinearMap ≤ C := by
      rintro _ ⟨ψ, hψ, rfl⟩; exact hU ψ hψ
    have heq : C.map U.toLinearMap = C := Submodule.eq_of_le_of_finrank_eq hle
      (Submodule.equivMapOfInjective U.toLinearMap U.injective C).symm.finrank_eq
    intro φ hφ
    rw [← heq] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simpa using hψ
  exact ⟨fun h ↦ hfwd L.symm h, hfwd L⟩

/-- **Proposition `cond_valid_unitary`** (`main.tex:220-229`):
A unitary `L` is a logical operator for a quantum code `C` if and only if
`L I(C) L† ⊆ I(C)` where `I(C)` is the set of logical identities for `C`. -/
theorem isLogicalOp_iff_conj_logicalIdentity {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : Submodule ℂ (QuditSpace F ι)) (L : UnitaryOp F ι) :
    IsLogicalOp C L ↔
      ∀ S : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι,
        IsLogicalIdentity C S → IsLogicalIdentity C (conjByUnitary L S) := by
  constructor
  · intro hL S hS φ hφ
    have hLsymm : L.symm φ ∈ C := (isLogicalOp_symm_iff C L).mpr hL φ hφ
    simp [conjByUnitary, hS (L.symm φ) hLsymm]
  · intro hconj
    let P : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι :=
      C.subtype.comp C.orthogonalProjectionOnto.toLinearMap
    have hP_id : IsLogicalIdentity C P := fun ψ hψ ↦ by
      simp [P, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨ψ, hψ⟩]
    have hconjP : IsLogicalIdentity C (conjByUnitary L P) := hconj P hP_id
    have hLsymm : IsLogicalOp C L.symm := by
      intro φ hφ
      have hfix : L (P (L.symm φ)) = φ := hconjP φ hφ
      have hPeq : P (L.symm φ) = L.symm φ := L.injective (by simpa using hfix)
      rw [← hPeq]
      exact (C.orthogonalProjectionOnto (L.symm φ)).2
    exact (isLogicalOp_symm_iff C L).mp hLsymm

/-- Unitary version of Proposition `cond_valid_unitary`: `L` is a logical operator iff conjugation
by `L` maps unitary logical identities into unitary logical identities. -/
theorem isLogicalOp_iff_conj_unitaryLogicalIdentity {F ι : Type*} [Fintype F] [Fintype ι]
    [DecidableEq ι] (C : Submodule ℂ (QuditSpace F ι)) (L : UnitaryOp F ι) :
    IsLogicalOp C L ↔
      ∀ S : UnitaryOp F ι,
        IsUnitaryLogicalIdentity C S → IsUnitaryLogicalIdentity C (conjUnitary L S) := by
  constructor
  · intro hL S hS φ hφ
    have hLsymm : L.symm φ ∈ C := (isLogicalOp_symm_iff C L).mpr hL φ hφ
    simp [conjUnitary, hS (L.symm φ) hLsymm]
  · intro hconj
    let R : UnitaryOp F ι := C.reflection
    have hR_id : IsUnitaryLogicalIdentity C R := fun ψ hψ ↦
      Submodule.reflection_mem_subspace_eq_self hψ
    have hconjR : IsUnitaryLogicalIdentity C (conjUnitary L R) := hconj R hR_id
    have hLsymm : IsLogicalOp C L.symm := by
      intro φ hφ
      have hfix : L (R (L.symm φ)) = φ := hconjR φ hφ
      have hReq : R (L.symm φ) = L.symm φ := L.injective (by simpa using hfix)
      have hP : (2 : ℂ) • (C.orthogonalProjectionOnto (L.symm φ) : QuditSpace F ι) =
          (2 : ℂ) • L.symm φ := by
        have hdef : R (L.symm φ) =
            (2 : ℂ) • (C.orthogonalProjectionOnto (L.symm φ) : QuditSpace F ι) - L.symm φ := by
          simp [R, Submodule.reflection_apply, two_smul]
        rw [hdef] at hReq
        calc
          (2 : ℂ) • (C.orthogonalProjectionOnto (L.symm φ) : QuditSpace F ι)
              = (2 : ℂ) • (C.orthogonalProjectionOnto (L.symm φ) : QuditSpace F ι) - L.symm φ +
                L.symm φ := by abel
          _ = L.symm φ + L.symm φ := by rw [hReq]
          _ = (2 : ℂ) • L.symm φ := (two_smul ℂ _).symm
      have hproj : (C.orthogonalProjectionOnto (L.symm φ) : QuditSpace F ι) = L.symm φ :=
        smul_right_injective (QuditSpace F ι) (two_ne_zero : (2 : ℂ) ≠ 0) hP
      rw [← hproj]
      exact (C.orthogonalProjectionOnto (L.symm φ)).2
    exact (isLogicalOp_symm_iff C L).mp hLsymm

end LogicalOps

/-! ### 3. Code rates (Section 1.3, Proposition `prop:code-rates`) -/

section CodeRates

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [Fintype mX] [Fintype mZ]

/-- The rate `k / n` of a CSS code `Q`. -/
@[expose] noncomputable def codeRate (Q : CSSCode F mX mZ ι) : ℝ :=
  (Q.logicalDim : ℝ) / (Fintype.card ι : ℝ)

theorem codeRate_eq_div (Q : CSSCode F mX mZ ι) :
    codeRate Q = (Q.logicalDim : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- The rate `dim(C) / n` of a classical linear code `C : LinearCode F ι`. -/
@[expose] noncomputable def classicalCodeRate (C : LinearCode F ι) : ℝ :=
  (Module.finrank F C : ℝ) / (Fintype.card ι : ℝ)

theorem classicalCodeRate_eq_div (C : LinearCode F ι) :
    classicalCodeRate C = (Module.finrank F C : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- **Proposition `prop:code-rates`, part 1** (`main.tex:240-247`):
For any nonempty CSS code `Q`, letting `ρ' = max(ρ_X, ρ_Z)` and `ρ'' = min(ρ_X, ρ_Z)` be the
maximum and minimum of the rates of the two constituent classical codes `Q.xCode` and `Q.zCode`,
the quantum rate satisfies `ρ = ρ' + ρ'' - 1`. -/
theorem css_codeRate_eq_add_sub_one (Q : CSSCode F mX mZ ι) [Nonempty ι] :
    codeRate Q =
      max (classicalCodeRate Q.xCode) (classicalCodeRate Q.zCode) +
      min (classicalCodeRate Q.xCode) (classicalCodeRate Q.zCode) - 1 := by
  rw [max_add_min, codeRate, classicalCodeRate, classicalCodeRate]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hx : Module.finrank F Q.xCode + Q.hX.rank = Fintype.card ι := by
    have hd := Submodule.finrank_add_finrank_euclideanDual Q.xStabilizer
    rw [Q.euclideanDual_xStabilizer, Q.xStabilizer_def, Matrix.finrank_generatedBy] at hd
    omega
  have hz : Module.finrank F Q.zCode + Q.hZ.rank = Fintype.card ι := by
    have hd := Submodule.finrank_add_finrank_euclideanDual Q.zStabilizer
    rw [Q.euclideanDual_zStabilizer, Q.zStabilizer_def, Matrix.finrank_generatedBy] at hd
    omega
  have hk : Q.logicalDim + Fintype.card ι =
      Module.finrank F Q.xCode + Module.finrank F Q.zCode := by
    have hdim := Q.logicalDim_eq_card_sub_rank
    have hle := Q.rank_add_rank_le_card
    omega
  have hkR : (Q.logicalDim : ℝ) + (Fintype.card ι : ℝ) =
      (Module.finrank F Q.xCode : ℝ) + (Module.finrank F Q.zCode : ℝ) := by
    exact_mod_cast hk
  field_simp [hn]
  linarith

/-- **Proposition `prop:code-rates`, part 2** (`main.tex:240-247`):
`2 ρ'' - 1 ≤ ρ ≤ 2 ρ' - 1`. -/
theorem css_codeRate_bounds (Q : CSSCode F mX mZ ι) [Nonempty ι] :
    2 * min (classicalCodeRate Q.xCode) (classicalCodeRate Q.zCode) - 1 ≤ codeRate Q ∧
    codeRate Q ≤ 2 * max (classicalCodeRate Q.xCode) (classicalCodeRate Q.zCode) - 1 := by
  have heq := css_codeRate_eq_add_sub_one Q
  have hle : min (classicalCodeRate Q.xCode) (classicalCodeRate Q.zCode) ≤
      max (classicalCodeRate Q.xCode) (classicalCodeRate Q.zCode) :=
    min_le_max
  constructor <;> linarith

end CodeRates

/-! ### 4. Transversality (Section 1.4, Definition) -/

/-- **Definition (Transversality)** (`main.tex:252-256`):
A unitary `U` on `QuditSpace F ι` is *transversal* with respect to a partition `(Q_i)_{i ∈ I}` of
the physical qudits `ι` if it decomposes as a product of unitaries `U_i` each supported on `Q_i`. -/
@[expose] def IsTransversal {F ι I : Type*} [Fintype F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι] (part : I → Finset ι) (U : UnitaryOp F ι) : Prop :=
  (∀ x : ι, ∃! i : I, x ∈ part i) ∧
  ∃ (l : List I) (factors : I → UnitaryOp F ι),
    l.Nodup ∧ (∀ i : I, i ∈ l) ∧
    (∀ i : I, IsSupportedOnSites (part i) (factors i).toLinearMap) ∧
    U = prodUnitary (l.map factors)

/-! ### 5. CSS logical bases and isometric encoding (Section 2) -/

section LogicalBasis

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [Fintype mX] [Fintype mZ]

/-- A choice of CSS logical Pauli basis for a CSS code `Q`: `k = Q.logicalDim` pairs of
`X`-logical representatives `xLog i ∈ Q.zCode` and `Z`-logical representatives `zLog i ∈ Q.xCode`
satisfying the symplectic duality relation `xLog i ⬝ᵥ zLog j = δ_{ij}`. -/
@[ext]
structure CSSLogicalBasis (Q : CSSCode F mX mZ ι) where
  /-- Logical `X` operator representatives in `Q.zCode`. -/
  xLog : Fin Q.logicalDim → (ι → F)
  /-- Logical `Z` operator representatives in `Q.xCode`. -/
  zLog : Fin Q.logicalDim → (ι → F)
  /-- Each `xLog i` lies in the `Z`-check kernel `Q.zCode`. -/
  xLog_mem : ∀ i, xLog i ∈ Q.zCode
  /-- Each `zLog i` lies in the `X`-check kernel `Q.xCode`. -/
  zLog_mem : ∀ i, zLog i ∈ Q.xCode
  /-- Symplectic duality: `xLog i ⬝ᵥ zLog j = 1` if `i = j` and `0` otherwise. -/
  dot_xLog_zLog : ∀ i j, xLog i ⬝ᵥ zLog j = if i = j then 1 else 0

namespace CSSLogicalBasis

/-- Linear combination `∑ i, v i • xLog i` in `Q.zCode`. -/
@[expose] noncomputable def xComb {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (v : Fin Q.logicalDim → F) : ι → F :=
  ∑ i : Fin Q.logicalDim, v i • B.xLog i

/-- Linear combination `∑ i, w i • zLog i` in `Q.xCode`. -/
@[expose] noncomputable def zComb {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (w : Fin Q.logicalDim → F) : ι → F :=
  ∑ i : Fin Q.logicalDim, w i • B.zLog i

theorem xComb_eq_sum {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (v : Fin Q.logicalDim → F) :
    B.xComb v = ∑ i : Fin Q.logicalDim, v i • B.xLog i := rfl

theorem zComb_eq_sum {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (w : Fin Q.logicalDim → F) :
    B.zComb w = ∑ i : Fin Q.logicalDim, w i • B.zLog i := rfl

theorem xComb_mem {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (v : Fin Q.logicalDim → F) :
    B.xComb v ∈ Q.zCode :=
  Submodule.sum_mem _ fun i _ ↦ Q.zCode.smul_mem (v i) (B.xLog_mem i)

theorem zComb_mem {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (w : Fin Q.logicalDim → F) :
    B.zComb w ∈ Q.xCode :=
  Submodule.sum_mem _ fun i _ ↦ Q.xCode.smul_mem (w i) (B.zLog_mem i)

@[simp]
theorem xComb_zero {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) : B.xComb 0 = 0 := by
  simp [xComb]

@[simp]
theorem zComb_zero {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) : B.zComb 0 = 0 := by
  simp [zComb]

theorem xComb_add {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (u v : Fin Q.logicalDim → F) :
    B.xComb (u + v) = B.xComb u + B.xComb v := by
  simp [xComb, add_smul, Finset.sum_add_distrib]

theorem zComb_add {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (u v : Fin Q.logicalDim → F) :
    B.zComb (u + v) = B.zComb u + B.zComb v := by
  simp [zComb, add_smul, Finset.sum_add_distrib]

theorem xComb_sub {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (u v : Fin Q.logicalDim → F) :
    B.xComb (u - v) = B.xComb u - B.xComb v := by
  simp [xComb, sub_smul, Finset.sum_sub_distrib]

theorem xComb_dot_zLog {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (v : Fin Q.logicalDim → F)
    (j : Fin Q.logicalDim) : B.xComb v ⬝ᵥ B.zLog j = v j := by
  simp only [xComb, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin Q.logicalDim,
      ∑ x : ι, v i * B.xLog i x * B.zLog j x = v i * (B.xLog i ⬝ᵥ B.zLog j) := fun i ↦ by
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  simp_rw [hterm, B.dot_xLog_zLog]
  simp

theorem xLog_dot_zComb {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q) (i : Fin Q.logicalDim)
    (w : Fin Q.logicalDim → F) : B.xLog i ⬝ᵥ B.zComb w = w i := by
  simp only [zComb, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin Q.logicalDim,
      ∑ x : ι, B.xLog i x * (w j * B.zLog j x) = w j * (B.xLog i ⬝ᵥ B.zLog j) := fun j ↦ by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hterm, B.dot_xLog_zLog]
  simp

theorem xComb_dot_zComb {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (v w : Fin Q.logicalDim → F) : B.xComb v ⬝ᵥ B.zComb w = v ⬝ᵥ w := by
  simp only [xComb, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := B.xLog_dot_zComb i w
  simp only [dotProduct] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- `B.xComb v ∈ Q.xStabilizer` if and only if `v = 0`. -/
theorem xComb_mem_xStabilizer_iff {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (v : Fin Q.logicalDim → F) : B.xComb v ∈ Q.xStabilizer ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  ext j
  have hz : B.zLog j ∈ Q.xStabilizer.euclideanDual := by
    rw [Q.euclideanDual_xStabilizer]; exact B.zLog_mem j
  have h0 := (Submodule.mem_euclideanDual.mp hz) (B.xComb v) hv
  simpa [B.xComb_dot_zLog] using h0

/-- `B.zComb w ∈ Q.zStabilizer` if and only if `w = 0`. -/
theorem zComb_mem_zStabilizer_iff {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (w : Fin Q.logicalDim → F) : B.zComb w ∈ Q.zStabilizer ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ by simp [hw]⟩
  ext i
  have hx : B.xLog i ∈ Q.zStabilizer.euclideanDual := by
    rw [Q.euclideanDual_zStabilizer]; exact B.xLog_mem i
  have h0 := (Submodule.mem_euclideanDual'.mp hx) (B.zComb w) hw
  simpa [B.xLog_dot_zComb] using h0

/-- The encoded computational basis state `|v⟩_L = |B.xComb v + Q.xStabilizer⟩`. -/
noncomputable def basisState {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (v : Fin Q.logicalDim → F) : cssCodespace Q :=
  ⟨cssCosetVector Q.xStabilizer (B.xComb v), cssCosetVector_mem_cssQuantumCode (B.xComb_mem v)⟩

/-- The encoded basis states form an orthonormal family in `cssCodespace Q`. -/
theorem orthonormal_basisState [Fintype F] [DecidableEq ι] {Q : CSSCode F mX mZ ι}
    (B : CSSLogicalBasis Q) : Orthonormal ℂ B.basisState := by
  classical
  rw [orthonormal_iff_ite]
  intro u v
  change ⟪cssCosetVector Q.xStabilizer (B.xComb u), cssCosetVector Q.xStabilizer (B.xComb v)⟫_ℂ = _
  rw [inner_cssCosetVector, ← B.xComb_sub, B.xComb_mem_xStabilizer_iff, sub_eq_zero]
  by_cases huv : u = v <;> simp [huv, eq_comm]

/-- Orthonormal basis of `cssCodespace Q` indexed by `Fin Q.logicalDim → F`. -/
noncomputable def orthonormalBasis [Fintype F] [DecidableEq ι] {Q : CSSCode F mX mZ ι}
    (B : CSSLogicalBasis Q) :
    OrthonormalBasis (Fin Q.logicalDim → F) ℂ (cssCodespace Q) :=
  OrthonormalBasis.mkOfOrthogonalEqBot B.orthonormal_basisState (by
    have hli : LinearIndependent ℂ B.basisState := B.orthonormal_basisState.linearIndependent
    have hcard : Fintype.card (Fin Q.logicalDim → F) = Module.finrank ℂ (cssCodespace Q) := by
      rw [Fintype.card_fun, Fintype.card_fin, finrank_cssCodespace]
    have hspan : Submodule.span ℂ (Set.range B.basisState) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, hcard])
    rw [hspan]
    exact Submodule.top_orthogonal_eq_bot)

@[simp]
theorem orthonormalBasis_apply [Fintype F] [DecidableEq ι] {Q : CSSCode F mX mZ ι}
    (B : CSSLogicalBasis Q) (v : Fin Q.logicalDim → F) :
    B.orthonormalBasis v = B.basisState v := by
  simp [orthonormalBasis]

/-- Isometric encoding `QuditSpace F (Fin Q.logicalDim) ≃ₗᵢ[ℂ] cssCodespace Q` for `B`. -/
noncomputable def encode [Fintype F] [DecidableEq ι] {Q : CSSCode F mX mZ ι}
    (B : CSSLogicalBasis Q) :
    QuditSpace F (Fin Q.logicalDim) ≃ₗᵢ[ℂ] cssCodespace Q :=
  B.orthonormalBasis.repr.symm

theorem encode_single [Fintype F] [DecidableEq F] [DecidableEq ι] {Q : CSSCode F mX mZ ι}
    (B : CSSLogicalBasis Q) (v : Fin Q.logicalDim → F) :
    (B.encode (EuclideanSpace.single v (1 : ℂ)) : QuditSpace F ι) =
      cssCosetVector Q.xStabilizer (B.xComb v) := by
  have h : B.encode (EuclideanSpace.single v (1 : ℂ)) = B.basisState v := by
    apply B.orthonormalBasis.repr.injective
    simp [encode]
  exact congrArg Subtype.val h

/-- The logical Pauli `stdQuditPauli u w` on `QuditSpace F (Fin k)` corresponds under `B.encode`
to the physical Pauli `stdQuditPauli (B.xComb u) (B.zComb w)` on `cssCodespace Q`. -/
theorem encode_stdQuditPauli [Fintype F] [DecidableEq ι] {Q : CSSCode F mX mZ ι}
    (B : CSSLogicalBasis Q) (u w : Fin Q.logicalDim → F)
    (ψ : QuditSpace F (Fin Q.logicalDim)) :
    (B.encode (stdQuditPauli u w ψ) : QuditSpace F ι) =
      stdQuditPauli (B.xComb u) (B.zComb w) (B.encode ψ : QuditSpace F ι) := by
  classical
  have hbasis : ∀ v : Fin Q.logicalDim → F,
      (B.encode (stdQuditPauli u w (EuclideanSpace.single v (1 : ℂ))) : QuditSpace F ι) =
        stdQuditPauli (B.xComb u) (B.zComb w)
          (B.encode (EuclideanSpace.single v (1 : ℂ)) : QuditSpace F ι) := by
    intro v
    rw [stdQuditPauli_def, quditPauli_single, map_smul, Submodule.coe_smul_of_tower,
      B.encode_single, B.encode_single]
    ext y
    simp only [PiLp.smul_apply, smul_eq_mul, stdQuditPauli_apply]
    have hiff : y - B.xComb (v + u) ∈ Q.xStabilizer ↔
        (y - B.xComb u) - B.xComb v ∈ Q.xStabilizer := by
      have heq : y - B.xComb (v + u) = (y - B.xComb u) - B.xComb v := by
        rw [B.xComb_add]; abel
      rw [heq]
    by_cases hy : y - B.xComb (v + u) ∈ Q.xStabilizer
    · rw [cssCosetVector_apply_of_mem hy, cssCosetVector_apply_of_mem (hiff.mp hy)]
      have hz_orth : B.zComb w ⬝ᵥ (y - B.xComb (v + u)) = 0 := by
        have hz : B.zComb w ∈ Q.xStabilizer.euclideanDual := by
          rw [Q.euclideanDual_xStabilizer]; exact B.zComb_mem w
        exact (Submodule.mem_euclideanDual'.mp hz) _ hy
      have hdot : B.zComb w ⬝ᵥ y = w ⬝ᵥ (v + u) := by
        have h1 : B.zComb w ⬝ᵥ y = B.zComb w ⬝ᵥ B.xComb (v + u) :=
          sub_eq_zero.mp (by rwa [← dotProduct_sub])
        rw [h1, dotProduct_comm, B.xComb_dot_zComb, dotProduct_comm]
      rw [hdot]
    · rw [cssCosetVector_apply_of_notMem hy, cssCosetVector_apply_of_notMem (mt hiff.mpr hy),
        mul_zero, mul_zero]
  have hψ : ψ = ∑ v : Fin Q.logicalDim → F, ψ.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
    ext v
    have h := map_sum (EuclideanSpace.projₗ v : QuditSpace F (Fin Q.logicalDim) →ₗ[ℂ] ℂ)
      (fun x ↦ ψ.ofLp x • EuclideanSpace.single x (1 : ℂ)) Finset.univ
    change ψ.ofLp v = (EuclideanSpace.projₗ v) _
    rw [h]
    simp [EuclideanSpace.projₗ]
  conv_lhs => rw [hψ]
  conv_rhs => rw [hψ]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  exact Finset.sum_congr rfl fun v _ ↦ congrArg (ψ.ofLp v • ·) (hbasis v)

end CSSLogicalBasis

/-- Every CSS code `Q` admits a canonical `CSSLogicalBasis`. -/
theorem exists_cssLogicalBasis (Q : CSSCode F mX mZ ι) : Nonempty (CSSLogicalBasis Q) := by
  let qX := Q.zCode ⧸ Q.xStabilizer.comap Q.zCode.subtype
  let qZ := Q.xCode ⧸ Q.zStabilizer.comap Q.xCode.subtype
  have hdimX : Module.finrank F qX = Q.logicalDim := Q.logicalDim_eq_finrank_quotient.symm
  have hdimZ : Module.finrank F qZ = Q.logicalDim := by
    have hq := Submodule.finrank_quotient_add_finrank (Q.zStabilizer.comap Q.xCode.subtype)
    have hmap : (Q.zStabilizer.comap Q.xCode.subtype).map Q.xCode.subtype = Q.zStabilizer := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr Q.zStabilizer_le_xCode]
    have heq : Module.finrank F (Q.zStabilizer.comap Q.xCode.subtype) =
        Module.finrank F Q.zStabilizer :=
      ((Submodule.equivMapOfInjective Q.xCode.subtype (Submodule.injective_subtype Q.xCode)
        (Q.zStabilizer.comap Q.xCode.subtype)).trans (LinearEquiv.ofEq _ _ hmap)).finrank_eq
    have hadd :
        Module.finrank F qZ + Module.finrank F Q.zStabilizer = Module.finrank F Q.xCode := by
      rw [← heq]; exact hq
    have hside := Q.logicalDim_eq_zSide
    omega
  let pairInner : Q.zCode → (qZ →ₗ[F] F) := fun x ↦
    Submodule.liftQ (Q.zStabilizer.comap Q.xCode.subtype)
      { toFun := fun z ↦ x.1 ⬝ᵥ z.1
        map_add' := fun z₁ z₂ ↦ dotProduct_add _ _ _
        map_smul' := fun c z ↦ by simp [dotProduct_smul] }
      (by
        intro z hz
        have hz' : z.1 ∈ Q.zCode.euclideanDual := by
          rw [Q.euclideanDual_zCode]; exact hz
        exact (Submodule.mem_euclideanDual.mp hz') x.1 x.2)
  let pairMap : Q.zCode →ₗ[F] Module.Dual F qZ :=
    { toFun := pairInner
      map_add' := fun x₁ x₂ ↦ by
        apply Submodule.linearMap_qext
        ext z
        exact add_dotProduct x₁.1 x₂.1 z.1
      map_smul' := fun c x ↦ by
        apply Submodule.linearMap_qext
        ext z
        change (c • x.1) ⬝ᵥ z.1 = c * (x.1 ⬝ᵥ z.1)
        rw [smul_dotProduct, smul_eq_mul] }
  let pairQ : qX →ₗ[F] Module.Dual F qZ :=
    Submodule.liftQ (Q.xStabilizer.comap Q.zCode.subtype) pairMap (by
      intro x hx
      apply Submodule.linearMap_qext
      ext z
      have hz' : z.1 ∈ Q.xStabilizer.euclideanDual := by
        rw [Q.euclideanDual_xStabilizer]; exact z.2
      exact (Submodule.mem_euclideanDual.mp hz') x.1 hx)
  have hinj : Function.Injective pairQ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ Q.xStabilizer
    rw [← Q.euclideanDual_xCode, Submodule.mem_euclideanDual']
    intro z hz
    have h0 := LinearMap.congr_fun hu (Submodule.Quotient.mk ⟨z, hz⟩)
    exact h0
  have hfin : Module.finrank F qX = Module.finrank F (Module.Dual F qZ) := by
    rw [Subspace.dual_finrank_eq, hdimX, hdimZ]
  have hbij : Function.Bijective pairQ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  let e : qX ≃ₗ[F] Module.Dual F qZ := LinearEquiv.ofBijective pairQ hbij
  let bZ : Module.Basis (Fin Q.logicalDim) F qZ :=
    (Module.finBasis F qZ).reindex (finCongr hdimZ)
  let bX : Module.Basis (Fin Q.logicalDim) F qX := bZ.dualBasis.map e.symm
  have hrepX : ∀ i : Fin Q.logicalDim, ∃ x : Q.zCode, Submodule.Quotient.mk x = bX i :=
    fun i ↦ Submodule.Quotient.mk_surjective _ (bX i)
  have hrepZ : ∀ j : Fin Q.logicalDim, ∃ z : Q.xCode, Submodule.Quotient.mk z = bZ j :=
    fun j ↦ Submodule.Quotient.mk_surjective _ (bZ j)
  choose xRep hxRep using hrepX
  choose zRep hzRep using hrepZ
  refine ⟨⟨fun i ↦ (xRep i).1, fun j ↦ (zRep j).1, fun i ↦ (xRep i).2, fun j ↦ (zRep j).2, ?_⟩⟩
  intro i j
  have hval : (xRep i).1 ⬝ᵥ (zRep j).1 = e (bX i) (bZ j) := by
    rw [← hxRep i, ← hzRep j]; rfl
  rw [hval]
  simp [bX, Finsupp.single_apply, eq_comm]

end LogicalBasis

/-! ### 6. Placing gates on tuples of logical qudits and Addressability (Section 2) -/

section PlacementAndAddressability

/-- Merge an assignment `a : Fin p → F` on the sites `Set.range t` with a background vector
`y : Fin k → F` outside `Set.range t`. -/
noncomputable def mergeTuple {F : Type*} {p k : ℕ} (t : Fin p ↪ Fin k) (a : Fin p → F)
    (y : Fin k → F) : Fin k → F := by
  classical
  exact fun j ↦ if h : ∃ i : Fin p, t i = j then a h.choose else y j

@[simp]
theorem mergeTuple_apply_emb {F : Type*} {p k : ℕ} (t : Fin p ↪ Fin k) (a : Fin p → F)
    (y : Fin k → F) (i : Fin p) : mergeTuple t a y (t i) = a i := by
  classical
  have hex : ∃ i' : Fin p, t i' = t i := ⟨i, rfl⟩
  simp only [mergeTuple, hex, ↓reduceDIte]
  exact congrArg a (t.injective hex.choose_spec)

theorem mergeTuple_apply_not_mem {F : Type*} {p k : ℕ} (t : Fin p ↪ Fin k) (a : Fin p → F)
    (y : Fin k → F) {j : Fin k} (hj : j ∉ Finset.univ.image t) : mergeTuple t a y j = y j := by
  classical
  have hnex : ¬ ∃ i : Fin p, t i = j := by
    rintro ⟨i, rfl⟩; exact hj (Finset.mem_image_of_mem t (Finset.mem_univ i))
  simp [mergeTuple, hnex]

@[simp]
theorem mergeTuple_comp_emb {F : Type*} {p k : ℕ} (t : Fin p ↪ Fin k) (a : Fin p → F)
    (y : Fin k → F) : mergeTuple t a y ∘ t = a := by
  ext i; exact mergeTuple_apply_emb t a y i

@[simp]
theorem mergeTuple_self {F : Type*} {p k : ℕ} (t : Fin p ↪ Fin k) (y : Fin k → F) :
    mergeTuple t (y ∘ t) y = y := by
  classical
  ext j
  by_cases h : ∃ i : Fin p, t i = j
  · obtain ⟨i, rfl⟩ := h; simp
  · simp [mergeTuple, h]

theorem mergeTuple_mergeTuple_same {F : Type*} {p k : ℕ} (t : Fin p ↪ Fin k) (a b : Fin p → F)
    (y : Fin k → F) : mergeTuple t a (mergeTuple t b y) = mergeTuple t a y := by
  classical
  ext j
  by_cases h : ∃ i : Fin p, t i = j
  · obtain ⟨i, rfl⟩ := h; simp
  · simp [mergeTuple, h]

theorem mergeTuple_comm {F : Type*} {p₁ p₂ k : ℕ} {t₁ : Fin p₁ ↪ Fin k} {t₂ : Fin p₂ ↪ Fin k}
    (hdisj : Disjoint (Finset.univ.image t₁) (Finset.univ.image t₂))
    (a₁ : Fin p₁ → F) (a₂ : Fin p₂ → F) (y : Fin k → F) :
    mergeTuple t₁ a₁ (mergeTuple t₂ a₂ y) = mergeTuple t₂ a₂ (mergeTuple t₁ a₁ y) := by
  ext j
  by_cases h₁ : j ∈ Finset.univ.image t₁
  · obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp h₁
    have h₂ : t₁ i₁ ∉ Finset.univ.image t₂ := Finset.disjoint_left.mp hdisj h₁
    rw [mergeTuple_apply_emb, mergeTuple_apply_not_mem t₂ a₂ _ h₂, mergeTuple_apply_emb]
  · rw [mergeTuple_apply_not_mem t₁ a₁ _ h₁]
    by_cases h₂ : j ∈ Finset.univ.image t₂
    · obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp h₂
      rw [mergeTuple_apply_emb, mergeTuple_apply_emb]
    · rw [mergeTuple_apply_not_mem t₂ a₂ _ h₂, mergeTuple_apply_not_mem t₂ a₂ _ h₂,
        mergeTuple_apply_not_mem t₁ a₁ _ h₁]

/-- Slice of a `k`-qudit state `ψ` along the tuple `t` with background assignment `y`. -/
noncomputable def sliceTuple {F : Type*} {p k : ℕ} (t : Fin p ↪ Fin k) (y : Fin k → F)
    (ψ : QuditSpace F (Fin k)) : QuditSpace F (Fin p) :=
  WithLp.toLp 2 (fun a : Fin p → F ↦ ψ.ofLp (mergeTuple t a y))

variable {F : Type*} [Fintype F]

private noncomputable def placeFun {p k : ℕ} (t : Fin p ↪ Fin k) (U : UnitaryOp F (Fin p))
    (ψ : QuditSpace F (Fin k)) : QuditSpace F (Fin k) :=
  WithLp.toLp 2 (fun y : Fin k → F ↦ (U (sliceTuple t y ψ)).ofLp (y ∘ t))

private lemma sliceTuple_placeFun {p k : ℕ} (t : Fin p ↪ Fin k) (U : UnitaryOp F (Fin p))
    (ψ : QuditSpace F (Fin k)) (y : Fin k → F) :
    sliceTuple t y (placeFun t U ψ) = U (sliceTuple t y ψ) := by
  ext a
  change (U (sliceTuple t (mergeTuple t a y) ψ)).ofLp (mergeTuple t a y ∘ t) =
    (U (sliceTuple t y ψ)).ofLp a
  rw [mergeTuple_comp_emb]
  have hslice : sliceTuple t (mergeTuple t a y) ψ = sliceTuple t y ψ := by
    ext b; exact congrArg ψ.ofLp (mergeTuple_mergeTuple_same t b a y)
  rw [hslice]

private noncomputable def splitTupleEquiv {p k : ℕ} (t : Fin p ↪ Fin k) :
    (Fin k → F) ≃ (Fin p → F) × ({j : Fin k // j ∉ Finset.univ.image t} → F) where
  toFun y := (y ∘ t, fun j ↦ y j.1)
  invFun p_r j := by
    classical
    exact if h : ∃ i : Fin p, t i = j then p_r.1 h.choose
    else p_r.2 ⟨j, by
      rintro hj; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj; exact h ⟨i, rfl⟩⟩
  left_inv y := by
    classical
    ext j
    by_cases h : ∃ i : Fin p, t i = j
    · obtain ⟨i, rfl⟩ := h
      have hex : ∃ i' : Fin p, t i' = t i := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte, Function.comp_apply]
      exact congrArg y hex.choose_spec
    · simp [h]
  right_inv p_r := by
    classical
    ext j
    · have hex : ∃ i' : Fin p, t i' = t j := ⟨j, rfl⟩
      simp only [Function.comp_apply, hex, ↓reduceDIte]
      exact congrArg p_r.1 (t.injective hex.choose_spec)
    · have hnex : ¬ ∃ i : Fin p, t i = j.1 := by
        rintro ⟨i, hi⟩; exact j.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      simp [hnex]

/-- Place a `p`-qudit unitary `U` on the ordered tuple `t : Fin p ↪ Fin k` of `k` qudits, acting
as identity on all remaining qudits. -/
noncomputable def placeUnitary {p k : ℕ} (t : Fin p ↪ Fin k) (U : UnitaryOp F (Fin p)) :
    UnitaryOp F (Fin k) where
  toLinearEquiv :=
    { toFun := placeFun t U
      invFun := placeFun t U.symm
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext y
        have hslice : sliceTuple t y (ψ₁ + ψ₂) = sliceTuple t y ψ₁ + sliceTuple t y ψ₂ := by
          ext a; rfl
        simp [placeFun, hslice, map_add]
      map_smul' := fun c ψ ↦ by
        ext y
        have hslice : sliceTuple t y (c • ψ) = c • sliceTuple t y ψ := by
          ext a; rfl
        simp [placeFun, hslice, map_smul]
      left_inv := fun ψ ↦ by
        ext y
        change (U.symm (sliceTuple t y (placeFun t U ψ))).ofLp (y ∘ t) = ψ.ofLp y
        rw [sliceTuple_placeFun, LinearIsometryEquiv.symm_apply_apply]
        exact congrArg ψ.ofLp (mergeTuple_self t y)
      right_inv := fun ψ ↦ by
        ext y
        change (U (sliceTuple t y (placeFun t U.symm ψ))).ofLp (y ∘ t) = ψ.ofLp y
        rw [sliceTuple_placeFun, LinearIsometryEquiv.apply_symm_apply]
        exact congrArg ψ.ofLp (mergeTuple_self t y) }
  norm_map' := fun ψ ↦ by
    classical
    change ‖placeFun t U ψ‖ = ‖ψ‖
    have hsq : ‖placeFun t U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← (splitTupleEquiv (F := F) t).symm.sum_comp,
        ← (splitTupleEquiv (F := F) t).symm.sum_comp]
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hne : Nonempty (Fin p → F)
      · obtain ⟨a0⟩ := hne
        let y0 : Fin k → F := (splitTupleEquiv (F := F) t).symm (a0, r)
        have hmerge : ∀ a : Fin p → F,
            (splitTupleEquiv (F := F) t).symm (a, r) = mergeTuple t a y0 := by
          intro a; ext j
          by_cases h : ∃ i : Fin p, t i = j
          · obtain ⟨i, rfl⟩ := h
            have hex : ∃ i' : Fin p, t i' = t i := ⟨i, rfl⟩
            simp only [splitTupleEquiv, Equiv.coe_fn_symm_mk, hex, ↓reduceDIte,
              mergeTuple_apply_emb]
            exact congrArg a (t.injective hex.choose_spec)
          · simp [splitTupleEquiv, y0, mergeTuple, h]
        have hlhs :
            ∑ a : Fin p → F, ‖(placeFun t U ψ).ofLp ((splitTupleEquiv t).symm (a, r))‖ ^ 2 =
              ‖U (sliceTuple t y0 ψ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hmerge a]
          change ‖(U (sliceTuple t (mergeTuple t a y0) ψ)).ofLp (mergeTuple t a y0 ∘ t)‖ ^ 2 =
            ‖(U (sliceTuple t y0 ψ)).ofLp a‖ ^ 2
          rw [mergeTuple_comp_emb]
          have hslice : sliceTuple t (mergeTuple t a y0) ψ = sliceTuple t y0 ψ := by
            ext b; exact congrArg ψ.ofLp (mergeTuple_mergeTuple_same t b a y0)
          rw [hslice]
        have hrhs : ∑ a : Fin p → F, ‖ψ.ofLp ((splitTupleEquiv t).symm (a, r))‖ ^ 2 =
            ‖sliceTuple t y0 ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hmerge a]; rfl
        rw [hlhs, hrhs, U.norm_map]
      · have : IsEmpty (Fin p → F) := not_nonempty_iff.mp hne
        simp
    nlinarith [norm_nonneg (placeFun t U ψ), norm_nonneg ψ]

theorem placeUnitary_apply {p k : ℕ} (t : Fin p ↪ Fin k) (U : UnitaryOp F (Fin p))
    (ψ : QuditSpace F (Fin k)) (y : Fin k → F) :
    (placeUnitary t U ψ).ofLp y = (U (sliceTuple t y ψ)).ofLp (y ∘ t) := by rfl

theorem placeUnitary_apply_sum [DecidableEq F] {p k : ℕ} (t : Fin p ↪ Fin k)
    (U : UnitaryOp F (Fin p)) (ψ : QuditSpace F (Fin k)) (y : Fin k → F) :
    (placeUnitary t U ψ).ofLp y =
      ∑ a : Fin p → F,
        (U (EuclideanSpace.single a (1 : ℂ))).ofLp (y ∘ t) * ψ.ofLp (mergeTuple t a y) := by
  have hs : sliceTuple t y ψ =
      ∑ a : Fin p → F, ψ.ofLp (mergeTuple t a y) • EuclideanSpace.single a (1 : ℂ) := by
    ext b
    have h := map_sum (EuclideanSpace.projₗ b : QuditSpace F (Fin p) →ₗ[ℂ] ℂ)
      (fun a ↦ ψ.ofLp (mergeTuple t a y) • EuclideanSpace.single a (1 : ℂ)) Finset.univ
    change (sliceTuple t y ψ).ofLp b = (EuclideanSpace.projₗ b) _
    rw [h]
    simp [EuclideanSpace.projₗ, sliceTuple]
  rw [placeUnitary_apply, hs, map_sum]
  have h := map_sum (EuclideanSpace.projₗ (y ∘ t) : QuditSpace F (Fin p) →ₗ[ℂ] ℂ)
    (fun a ↦ U (ψ.ofLp (mergeTuple t a y) • EuclideanSpace.single a (1 : ℂ))) Finset.univ
  change (EuclideanSpace.projₗ (y ∘ t) _) = _
  rw [h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [EuclideanSpace.projₗ, map_smul, mul_comm]

@[simp]
theorem placeUnitary_refl {p k : ℕ} (t : Fin p ↪ Fin k) :
    placeUnitary (F := F) t (LinearIsometryEquiv.refl ℂ _) = LinearIsometryEquiv.refl ℂ _ := by
  ext ψ y
  change (sliceTuple t y ψ).ofLp (y ∘ t) = ψ.ofLp y
  exact congrArg ψ.ofLp (mergeTuple_self t y)

theorem placeUnitary_comp {p k : ℕ} (t : Fin p ↪ Fin k) (U V : UnitaryOp F (Fin p)) :
    placeUnitary t (compUnitary U V) = compUnitary (placeUnitary t U) (placeUnitary t V) := by
  ext ψ y
  change (U (V (sliceTuple t y ψ))).ofLp (y ∘ t) =
    (U (sliceTuple t y (placeFun t V ψ))).ofLp (y ∘ t)
  rw [sliceTuple_placeFun]

/-- Placements on disjoint tuples of qudits commute. -/
theorem placeUnitary_comm_of_disjoint {p₁ p₂ k : ℕ} {t₁ : Fin p₁ ↪ Fin k} {t₂ : Fin p₂ ↪ Fin k}
    (hdisj : Disjoint (Finset.univ.image t₁) (Finset.univ.image t₂))
    (U₁ : UnitaryOp F (Fin p₁)) (U₂ : UnitaryOp F (Fin p₂)) :
    compUnitary (placeUnitary t₁ U₁) (placeUnitary t₂ U₂) =
      compUnitary (placeUnitary t₂ U₂) (placeUnitary t₁ U₁) := by
  classical
  ext ψ y
  simp only [compUnitary_apply, placeUnitary_apply_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  have hcomp₁ : mergeTuple t₂ a₂ y ∘ t₁ = y ∘ t₁ := by
    ext i
    exact mergeTuple_apply_not_mem t₂ a₂ y
      (Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem t₁ (Finset.mem_univ i)))
  have hcomp₂ : mergeTuple t₁ a₁ y ∘ t₂ = y ∘ t₂ := by
    ext i
    exact mergeTuple_apply_not_mem t₁ a₁ y
      (Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem t₂ (Finset.mem_univ i)))
  rw [hcomp₁, hcomp₂, mergeTuple_comm hdisj]
  ring

theorem prodUnitary_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {l₁ l₂ : List (UnitaryOp F ι)}
    (hperm : l₁.Perm l₂)
    (hcomm : ∀ U ∈ l₁, ∀ V ∈ l₁, compUnitary U V = compUnitary V U) :
    prodUnitary l₁ = prodUnitary l₂ := by
  induction hperm with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    simp only [prodUnitary_cons]
    rw [ih (fun U hU V hV ↦ hcomm U (List.mem_cons_of_mem x hU) V (List.mem_cons_of_mem x hV))]
  | @swap x y l =>
    simp only [prodUnitary_cons, ← compUnitary_assoc]
    have hxy : compUnitary y x = compUnitary x y :=
      hcomm y List.mem_cons_self x (List.mem_cons_of_mem y List.mem_cons_self)
    rw [hxy]
  | @trans l₁ l₂ l₃ hp₁₂ _ ih₁ ih₂ =>
    have hcomm₂ : ∀ U ∈ l₂, ∀ V ∈ l₂, compUnitary U V = compUnitary V U :=
      fun U hU V hV ↦ hcomm U (hp₁₂.symm.subset hU) V (hp₁₂.symm.subset hV)
    exact (ih₁ hcomm).trans (ih₂ hcomm₂)

/-- A finite set of ordered `p`-tuples of qudits in `Fin k` is *pairwise disjoint* if distinct
tuples cover disjoint sets of qudits. -/
@[expose] def PairwiseDisjointTuples {p k : ℕ} (I : Finset (Fin p ↪ Fin k)) : Prop :=
  ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≠ t₂ → Disjoint (Finset.univ.image t₁) (Finset.univ.image t₂)

/-- The set of qudits covered by a finite set of `p`-tuples `I`. -/
@[expose] def coveredQudits {p k : ℕ} (I : Finset (Fin p ↪ Fin k)) : Finset (Fin k) :=
  I.biUnion (fun t ↦ Finset.univ.image t)

theorem coveredQudits_empty {p k : ℕ} :
    coveredQudits (∅ : Finset (Fin p ↪ Fin k)) = ∅ := by
  simp [coveredQudits]

theorem coveredQudits_insert {p k : ℕ} (t : Fin p ↪ Fin k) (I : Finset (Fin p ↪ Fin k)) :
    coveredQudits (insert t I) = Finset.univ.image t ∪ coveredQudits I := by
  simp [coveredQudits]

theorem mem_coveredQudits_iff {p k : ℕ} {I : Finset (Fin p ↪ Fin k)} {j : Fin k} :
    j ∈ coveredQudits I ↔ ∃ t ∈ I, ∃ a : Fin p, t a = j := by
  simp [coveredQudits]

theorem disjoint_coveredQudits_right {p k : ℕ} {s : Finset (Fin k)}
    {I : Finset (Fin p ↪ Fin k)} :
    Disjoint s (coveredQudits I) ↔ ∀ t ∈ I, Disjoint s (Finset.univ.image t) := by
  rw [coveredQudits, Finset.disjoint_biUnion_right]

/-- Apply a `p`-qudit unitary `U` in parallel to all tuples in a pairwise disjoint set `I`. -/
noncomputable def placeDisjointTuples {p k : ℕ} (I : Finset (Fin p ↪ Fin k))
    (U : UnitaryOp F (Fin p)) : UnitaryOp F (Fin k) :=
  prodUnitary (I.toList.map (fun t ↦ placeUnitary t U))

theorem placeDisjointTuples_eq_prodUnitary {p k : ℕ} {I : Finset (Fin p ↪ Fin k)}
    (hdisj : PairwiseDisjointTuples I) (U : UnitaryOp F (Fin p))
    {l : List (Fin p ↪ Fin k)} (hnodup : l.Nodup) (hset : ∀ t, t ∈ l ↔ t ∈ I) :
    placeDisjointTuples I U = prodUnitary (l.map (fun t ↦ placeUnitary t U)) := by
  have hperm : I.toList.Perm l :=
    (List.perm_ext_iff_of_nodup I.nodup_toList hnodup).mpr (fun t ↦ by simp [hset])
  refine prodUnitary_perm (hperm.map _) ?_
  intro A hA B hB
  obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hA
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hB
  by_cases heq : t₁ = t₂
  · subst heq; rfl
  · exact placeUnitary_comm_of_disjoint
      (hdisj t₁ (Finset.mem_toList.mp ht₁) t₂ (Finset.mem_toList.mp ht₂) heq) U U

@[simp]
theorem placeDisjointTuples_empty {p k : ℕ} (U : UnitaryOp F (Fin p)) :
    placeDisjointTuples (∅ : Finset (Fin p ↪ Fin k)) U = LinearIsometryEquiv.refl ℂ _ := by
  simp [placeDisjointTuples]

theorem placeDisjointTuples_singleton {p k : ℕ} (t : Fin p ↪ Fin k) (U : UnitaryOp F (Fin p)) :
    placeDisjointTuples ({t} : Finset (Fin p ↪ Fin k)) U = placeUnitary t U := by
  have hdisj : PairwiseDisjointTuples ({t} : Finset (Fin p ↪ Fin k)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [Finset.mem_singleton] at ht₁ ht₂
    exact absurd (ht₁.trans ht₂.symm) hne
  rw [placeDisjointTuples_eq_prodUnitary hdisj U (List.nodup_singleton t)
    (fun s ↦ by simp)]
  simp

theorem placeDisjointTuples_insert {p k : ℕ} {I : Finset (Fin p ↪ Fin k)} {t : Fin p ↪ Fin k}
    (ht : t ∉ I) (hdisj : PairwiseDisjointTuples (insert t I)) (U : UnitaryOp F (Fin p)) :
    placeDisjointTuples (insert t I) U =
      compUnitary (placeUnitary t U) (placeDisjointTuples I U) := by
  have hnodup : (t :: I.toList).Nodup :=
    List.nodup_cons.mpr ⟨by simpa using ht, I.nodup_toList⟩
  have hset : ∀ s, s ∈ t :: I.toList ↔ s ∈ insert t I := by simp
  rw [placeDisjointTuples_eq_prodUnitary hdisj U hnodup hset]
  rfl

/-- A physical unitary `G` has the exact logical action of `U` on `(Q, B)` if `G` preserves
`cssCodespace Q` and `G (B.encode ψ) = B.encode (U ψ)` for all logical states `ψ`. -/
@[expose] def HasLogicalAction {mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype mX]
    [Fintype mZ] {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (G : UnitaryOp F ι) (U : UnitaryOp F (Fin Q.logicalDim)) : Prop :=
  IsLogicalOp (cssCodespace Q) G ∧
  ∀ ψ : QuditSpace F (Fin Q.logicalDim),
    G (B.encode ψ : QuditSpace F ι) = (B.encode (U ψ) : QuditSpace F ι)

/-- A physical unitary `G` has the logical action of `U` *up to global phase* on `(Q, B)`. -/
@[expose] def HasLogicalActionUpToPhase {mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Fintype mX] [Fintype mZ] {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (G : UnitaryOp F ι) (U : UnitaryOp F (Fin Q.logicalDim)) : Prop :=
  IsLogicalOp (cssCodespace Q) G ∧
  ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ ψ : QuditSpace F (Fin Q.logicalDim),
      G (B.encode ψ : QuditSpace F ι) = c • (B.encode (U ψ) : QuditSpace F ι)

theorem HasLogicalAction.toUpToPhase {mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Fintype mX] [Fintype mZ] {Q : CSSCode F mX mZ ι} {B : CSSLogicalBasis Q}
    {G : UnitaryOp F ι} {U : UnitaryOp F (Fin Q.logicalDim)}
    (h : HasLogicalAction B G U) : HasLogicalActionUpToPhase B G U :=
  ⟨h.1, 1, norm_one, fun ψ ↦ by simpa using h.2 ψ⟩

theorem HasLogicalAction.comp {mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Fintype mX] [Fintype mZ] {Q : CSSCode F mX mZ ι} {B : CSSLogicalBasis Q}
    {G₁ G₂ : UnitaryOp F ι} {U₁ U₂ : UnitaryOp F (Fin Q.logicalDim)}
    (h₁ : HasLogicalAction B G₁ U₁) (h₂ : HasLogicalAction B G₂ U₂) :
    HasLogicalAction B (compUnitary G₁ G₂) (compUnitary U₁ U₂) := by
  refine ⟨fun ψ hψ ↦ h₁.1 _ (h₂.1 ψ hψ), fun ψ ↦ ?_⟩
  simp only [compUnitary_apply, h₂.2, h₁.2]

theorem HasLogicalActionUpToPhase.comp {mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Fintype mX] [Fintype mZ] {Q : CSSCode F mX mZ ι} {B : CSSLogicalBasis Q}
    {G₁ G₂ : UnitaryOp F ι} {U₁ U₂ : UnitaryOp F (Fin Q.logicalDim)}
    (h₁ : HasLogicalActionUpToPhase B G₁ U₁) (h₂ : HasLogicalActionUpToPhase B G₂ U₂) :
    HasLogicalActionUpToPhase B (compUnitary G₁ G₂) (compUnitary U₁ U₂) := by
  obtain ⟨hL₁, c₁, hc₁, hact₁⟩ := h₁
  obtain ⟨hL₂, c₂, hc₂, hact₂⟩ := h₂
  refine ⟨fun ψ hψ ↦ hL₁ _ (hL₂ ψ hψ), c₁ * c₂, by rw [norm_mul, hc₁, hc₂, mul_one], fun ψ ↦ ?_⟩
  simp only [compUnitary_apply, hact₂, map_smul, hact₁, smul_smul, mul_comm c₂ c₁]

/-- **Definition (Addressability)** (`main.tex:279-283`):
A `p`-qudit unitary `U` is `P`-addressable on `(Q, B)` if for every ordered tuple `t` of `p`
distinct logical qudits, there exists a circuit `G ∈ P` implementing `U` on `t`. -/
@[expose] def IsAddressable {mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype mX]
    [Fintype mZ] {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (P : Set (UnitaryOp F ι)) {p : ℕ} (U : UnitaryOp F (Fin p)) : Prop :=
  ∀ t : Fin p ↪ Fin Q.logicalDim, ∃ G ∈ P, HasLogicalAction B G (placeUnitary t U)

/-- **Definition (Parallel Addressability)** (`main.tex:306-308`):
A `p`-qudit unitary `U` is `P`-parallel addressable on `(Q, B)` if for every nonempty finite set `I`
of pairwise disjoint ordered `p`-tuples of logical qudits, there exists `G ∈ P` implementing `U`
simultaneously on all tuples in `I`. -/
@[expose] def IsParallelAddressable {mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Fintype mX] [Fintype mZ] {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (P : Set (UnitaryOp F ι)) {p : ℕ} (U : UnitaryOp F (Fin p)) : Prop :=
  ∀ I : Finset (Fin p ↪ Fin Q.logicalDim), I.Nonempty → PairwiseDisjointTuples I →
    ∃ G ∈ P, HasLogicalAction B G (placeDisjointTuples I U)

/-- **Definition (Partial Addressability)** (`main.tex:322-324`):
A `p`-qudit unitary `U` is `P`-partially addressable on `(Q, B)` if there exists a nonempty set `I`
of pairwise disjoint ordered `p`-tuples covering strictly fewer than all logical qudits (so some
logical qudit is untouched) and a circuit `G ∈ P` implementing `U` on `I` (up to global phase). -/
@[expose] def IsPartialAddressable {mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Fintype mX] [Fintype mZ] {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    (P : Set (UnitaryOp F ι)) {p : ℕ} (U : UnitaryOp F (Fin p)) : Prop :=
  ∃ I : Finset (Fin p ↪ Fin Q.logicalDim),
    I.Nonempty ∧ PairwiseDisjointTuples I ∧
    (∃ j : Fin Q.logicalDim, j ∉ coveredQudits I) ∧
    ∃ G ∈ P, HasLogicalActionUpToPhase B G (placeDisjointTuples I U)

/-- **Section 2 Lemma** (`main.tex:311-317`):
If `P` is a family of circuits closed under composition, then a `p`-qudit unitary `U` is
`P`-addressable if and only if it is `P`-parallel addressable. -/
theorem isAddressable_iff_isParallelAddressable {mX mZ ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] [Fintype mX] [Fintype mZ] {Q : CSSCode F mX mZ ι} (B : CSSLogicalBasis Q)
    {P : Set (UnitaryOp F ι)} (hP : ∀ G₁ ∈ P, ∀ G₂ ∈ P, compUnitary G₁ G₂ ∈ P)
    {p : ℕ} (U : UnitaryOp F (Fin p)) :
    IsAddressable B P U ↔ IsParallelAddressable B P U := by
  constructor
  · intro haddr I hne hdisj
    induction I using Finset.induction_on with
    | empty => exact absurd hne Finset.not_nonempty_empty
    | @insert t s ht ih =>
      by_cases hs : s.Nonempty
      · have hdisj_s : PairwiseDisjointTuples s :=
          fun t₁ ht₁ t₂ ht₂ hne ↦
            hdisj t₁ (Finset.mem_insert_of_mem ht₁) t₂ (Finset.mem_insert_of_mem ht₂) hne
        obtain ⟨G₁, hG₁P, hG₁⟩ := haddr t
        obtain ⟨G₂, hG₂P, hG₂⟩ := ih hs hdisj_s
        refine ⟨compUnitary G₁ G₂, hP G₁ hG₁P G₂ hG₂P, ?_⟩
        rw [placeDisjointTuples_insert ht hdisj U]
        exact hG₁.comp hG₂
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        obtain ⟨G, hGP, hG⟩ := haddr t
        refine ⟨G, hGP, ?_⟩
        simpa [placeDisjointTuples_singleton] using hG
  · intro hpar t
    have hdisj : PairwiseDisjointTuples ({t} : Finset (Fin p ↪ Fin Q.logicalDim)) := by
      intro t₁ ht₁ t₂ ht₂ hne
      simp only [Finset.mem_singleton] at ht₁ ht₂
      exact absurd (ht₁.trans ht₂.symm) hne
    obtain ⟨G, hGP, hG⟩ := hpar {t} (Finset.singleton_nonempty t) hdisj
    rw [placeDisjointTuples_singleton] at hG
    exact ⟨G, hGP, hG⟩

end PlacementAndAddressability

end Papers.arxiv_2502_13889
