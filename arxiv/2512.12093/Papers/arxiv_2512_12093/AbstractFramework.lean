module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Homogeneous Rota--Baxter Operators of Weight~0 on $B(q)$", arXiv:2512.12093 (v1),
   https://arxiv.org/abs/2512.12093. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2512_12093.Defs
public import Papers.arxiv_2512_12093.HomogeneousOperators

/-!
# Abstract Block-Type Framework, Functional Equations, and Universal Constraint

Formalization of the generalized Block-type bracket framework from Section 2 and the functional
equation and universal constraint comparisons from Sections 1–3 of `arXiv:2512.12093v1`.

## Main declarations

- `Papers.arxiv_2512_12093.affineBlockBracket`, `Papers.arxiv_2512_12093.genBlockBracket`,
  `Papers.arxiv_2512_12093.toFinsuppLinearEquiv_lie_eq_genBlockBracket`: affine and generalized
  Block-type brackets on `ℤ × ℤ →₀ R`.
- `Papers.arxiv_2512_12093.isAlternating_genBlockBracket_iff`,
  `Papers.arxiv_2512_12093.isLieBracket_genBlockBracket_iff`,
  `Papers.arxiv_2512_12093.not_alternating_genBlockBracket_of_ne`,
  `Papers.arxiv_2512_12093.not_alternating_affineBlockBracket_twoMul`: characterization of when
  `genBlockBracket` is alternating / a Lie bracket (`α = β`) and refutations of the non-symmetric
  claims at `main.tex:94-106`.
- `Papers.arxiv_2512_12093.eq_of_lie_basis_genBlockBracket`,
  `Papers.arxiv_2512_12093.blockWittLieEquivOfBasis`: basis symmetry forcing and Lie algebra
  isomorphism `BlockWitt ℂ q ≃ₗ⁅ℂ⁆ L` specializing Corollary 2.3 (`main.tex:187-189`).
- `Papers.arxiv_2512_12093.isLieRotaBaxterOp_zero_and_not_isPaperRBEq_witness`,
  `Papers.arxiv_2512_12093.isPaperRBEq_and_not_isLieRotaBaxterOp_zero_zmod2_witness`:
  bidirectional separation between `RotaBaxter.IsLieRotaBaxterOp 0` and literal
  `BlockWitt.IsPaperRBEq` (`main.tex:116-123`, `main.tex:214-224`).
- `Papers.arxiv_2512_12093.IsPaperUniversalConstraint`,
  `Papers.arxiv_2512_12093.not_paperUniversalConstraint`,
  `Papers.arxiv_2512_12093.not_paperUniversalConstraint_of_isPaperRBEq`: refutations of the
  universal constraint Eq. (1) (`main.tex:63`) and Eq. (5) (`main.tex:128`).

## Source correspondence

- `main.tex` (`arXiv:2512.12093v1`):
  - Section 2.1 (Eqs. (3), (4), (5)), Section 2.2 (Corollary 2.3), Section 1 (Eq. (1)),
    and Section 3 (Eq. (7)).
-/

namespace Papers.arxiv_2512_12093

public section

/-! ### 1. Affine and Generalized Block-Type Brackets -/

section GeneralizedBlockBracket

/-- Bilinear Block-type bracket on `ℤ × ℤ →₀ R` attached to sequences `a b : ℤ → R`, sending
`(single (m, i) 1, single (n, j) 1)` to `(n * a i - m * b j) • single (m + n, i + j) 1`. -/
@[expose] noncomputable def affineBlockBracket {R : Type*} [CommRing R] (a b : ℤ → R) :
    (ℤ × ℤ →₀ R) →ₗ[R] (ℤ × ℤ →₀ R) →ₗ[R] (ℤ × ℤ →₀ R) :=
  Finsupp.lift ((ℤ × ℤ →₀ R) →ₗ[R] (ℤ × ℤ →₀ R)) R (ℤ × ℤ) fun p ↦
    Finsupp.lift (ℤ × ℤ →₀ R) R (ℤ × ℤ) fun q ↦
      ((q.1 : R) * a p.2 - (p.1 : R) * b q.2) • Finsupp.single (p.1 + q.1, p.2 + q.2) 1

/-- Definitional unfolding of `affineBlockBracket`. -/
theorem affineBlockBracket_def {R : Type*} [CommRing R] (a b : ℤ → R) :
    affineBlockBracket a b =
      Finsupp.lift ((ℤ × ℤ →₀ R) →ₗ[R] (ℤ × ℤ →₀ R)) R (ℤ × ℤ) fun p ↦
        Finsupp.lift (ℤ × ℤ →₀ R) R (ℤ × ℤ) fun q ↦
          ((q.1 : R) * a p.2 - (p.1 : R) * b q.2) • Finsupp.single (p.1 + q.1, p.2 + q.2) 1 :=
  rfl

@[simp, grind =] theorem affineBlockBracket_single_single {R : Type*} [CommRing R] (a b : ℤ → R)
    (m i n j : ℤ) :
    affineBlockBracket a b (Finsupp.single (m, i) 1) (Finsupp.single (n, j) 1) =
      ((n : R) * a i - (m : R) * b j) • Finsupp.single (m + n, i + j) 1 := by
  simp [affineBlockBracket_def]

/-- Generalized Block-type bracket with affine coefficient sequences `a_i = i + α` and
`b_j = j + β` (`main.tex:94-103`, `eq:block_abstract`). -/
@[expose] noncomputable def genBlockBracket (R : Type*) [CommRing R] (α β : R) :
    (ℤ × ℤ →₀ R) →ₗ[R] (ℤ × ℤ →₀ R) →ₗ[R] (ℤ × ℤ →₀ R) :=
  affineBlockBracket (fun i ↦ (i : R) + α) (fun j ↦ (j : R) + β)

/-- Definitional unfolding of `genBlockBracket`. -/
theorem genBlockBracket_def (R : Type*) [CommRing R] (α β : R) :
    genBlockBracket R α β =
      affineBlockBracket (fun i ↦ (i : R) + α) (fun j ↦ (j : R) + β) := rfl

@[simp, grind =] theorem genBlockBracket_single_single {R : Type*} [CommRing R] (α β : R)
    (m i n j : ℤ) :
    genBlockBracket R α β (Finsupp.single (m, i) 1) (Finsupp.single (n, j) 1) =
      ((n : R) * ((i : R) + α) - (m : R) * ((j : R) + β)) •
        Finsupp.single (m + n, i + j) 1 := by
  simp [genBlockBracket_def]

/-- Transporting the Lie bracket of `BlockWitt R q` across `BlockWitt.toFinsuppLinearEquiv R q`
recovers `genBlockBracket R q q`. -/
theorem toFinsuppLinearEquiv_lie_eq_genBlockBracket {R : Type*} [CommRing R] {q : R}
    (x y : BlockWitt R q) :
    BlockWitt.toFinsuppLinearEquiv R q ⁅x, y⁆ =
      genBlockBracket R q q (BlockWitt.toFinsuppLinearEquiv R q x)
        (BlockWitt.toFinsuppLinearEquiv R q y) := by
  let lhs : BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] (ℤ × ℤ →₀ R) :=
    LinearMap.mk₂ R (fun u v ↦ BlockWitt.toFinsuppLinearEquiv R q ⁅u, v⁆)
      (fun _ _ _ ↦ by simp only [add_lie, map_add])
      (fun _ _ _ ↦ by simp only [smul_lie, map_smul])
      (fun _ _ _ ↦ by simp only [lie_add, map_add])
      (fun _ _ _ ↦ by simp only [lie_smul, map_smul])
  let rhs : BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] (ℤ × ℤ →₀ R) :=
    LinearMap.mk₂ R
      (fun u v ↦ genBlockBracket R q q (BlockWitt.toFinsuppLinearEquiv R q u)
        (BlockWitt.toFinsuppLinearEquiv R q v))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by simp only [map_add])
      (fun _ _ _ ↦ by simp only [map_smul])
  have heq : lhs = rhs := BlockWitt.bilinearMap_ext_L fun m i n j ↦ by
    simp only [lhs, rhs, LinearMap.mk₂_apply, BlockWitt.lie_L_L,
      BlockWitt.toFinsuppLinearEquiv_apply, BlockWitt.smul_coeff, BlockWitt.coeff_L,
      genBlockBracket_single_single]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

end GeneralizedBlockBracket

/-! ### 2. Alternating / Lie Bracket Characterization and `Cor. 2.3` Specialization -/

section AlternatingAndLieEquiv

/-- `genBlockBracket R α β` is alternating on `ℤ × ℤ →₀ R` iff `α = β`. -/
theorem isAlternating_genBlockBracket_iff {R : Type*} [CommRing R] {α β : R} :
    (∀ x : ℤ × ℤ →₀ R, genBlockBracket R α β x x = 0) ↔ α = β := by
  constructor
  · intro halt
    have h0 := congrArg (fun f : ℤ × ℤ →₀ R ↦ f (2, 0)) (halt (Finsupp.single (1, 0) 1))
    simp only [genBlockBracket_single_single, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply, Int.cast_one, one_mul, Int.cast_zero, zero_add] at h0
    rw [show ((1 : ℤ) + 1, (0 : ℤ)) = (2, 0) from rfl, Finsupp.single_eq_same, mul_one] at h0
    exact sub_eq_zero.mp h0
  · rintro rfl x
    let e := BlockWitt.toFinsuppLinearEquiv R α
    have hxy := toFinsuppLinearEquiv_lie_eq_genBlockBracket (e.symm x) (e.symm x)
    rw [lie_self, map_zero, LinearEquiv.apply_symm_apply] at hxy
    exact hxy.symm

/-- `genBlockBracket R α β` satisfies the Lie algebra axioms (alternating + Jacobi) iff `α = β`. -/
theorem isLieBracket_genBlockBracket_iff {R : Type*} [CommRing R] {α β : R} :
    ((∀ x : ℤ × ℤ →₀ R, genBlockBracket R α β x x = 0) ∧
      (∀ x y z : ℤ × ℤ →₀ R,
        genBlockBracket R α β x (genBlockBracket R α β y z) +
          genBlockBracket R α β y (genBlockBracket R α β z x) +
          genBlockBracket R α β z (genBlockBracket R α β x y) = 0)) ↔ α = β := by
  refine ⟨fun ⟨halt, _⟩ ↦ isAlternating_genBlockBracket_iff.mp halt, ?_⟩
  rintro rfl
  refine ⟨isAlternating_genBlockBracket_iff.mpr rfl, fun x y z ↦ ?_⟩
  let e := BlockWitt.toFinsuppLinearEquiv R α
  have h1 : genBlockBracket R α α x (genBlockBracket R α α y z) =
      e ⁅e.symm x, ⁅e.symm y, e.symm z⁆⁆ := by
    rw [toFinsuppLinearEquiv_lie_eq_genBlockBracket (e.symm x) ⁅e.symm y, e.symm z⁆,
      toFinsuppLinearEquiv_lie_eq_genBlockBracket (e.symm y) (e.symm z),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have h2 : genBlockBracket R α α y (genBlockBracket R α α z x) =
      e ⁅e.symm y, ⁅e.symm z, e.symm x⁆⁆ := by
    rw [toFinsuppLinearEquiv_lie_eq_genBlockBracket (e.symm y) ⁅e.symm z, e.symm x⁆,
      toFinsuppLinearEquiv_lie_eq_genBlockBracket (e.symm z) (e.symm x),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have h3 : genBlockBracket R α α z (genBlockBracket R α α x y) =
      e ⁅e.symm z, ⁅e.symm x, e.symm y⁆⁆ := by
    rw [toFinsuppLinearEquiv_lie_eq_genBlockBracket (e.symm z) ⁅e.symm x, e.symm y⁆,
      toFinsuppLinearEquiv_lie_eq_genBlockBracket (e.symm x) (e.symm y),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [h1, h2, h3, ← map_add, ← map_add, lie_jacobi, map_zero]

/-- Disproof of `main.tex:94-106` (`eq:block_abstract`): whenever `α ≠ β`, `genBlockBracket ℂ α β`
is not alternating. -/
theorem not_alternating_genBlockBracket_of_ne {α β : ℂ} (h : α ≠ β) :
    ¬ ∀ x : ℤ × ℤ →₀ ℂ, genBlockBracket ℂ α β x x = 0 :=
  mt isAlternating_genBlockBracket_iff.mp h

/-- Disproof of the non-symmetric deformation `a_i = 2i + q, b_j = j + q` at `main.tex:105`:
`affineBlockBracket` fails to be alternating at `Finsupp.single (1, 1) 1`. -/
theorem not_alternating_affineBlockBracket_twoMul (q : ℂ) :
    ¬ ∀ x : ℤ × ℤ →₀ ℂ,
      affineBlockBracket (fun i : ℤ ↦ 2 * (i : ℂ) + q) (fun j : ℤ ↦ (j : ℂ) + q) x x = 0 := by
  intro halt
  have h0 := congrArg (fun f : ℤ × ℤ →₀ ℂ ↦ f (2, 2)) (halt (Finsupp.single (1, 1) 1))
  simp only [affineBlockBracket_single_single, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply, Int.cast_one, one_mul] at h0
  rw [show ((1 : ℤ) + 1, (1 : ℤ) + 1) = (2, 2) from rfl, Finsupp.single_eq_same, mul_one] at h0
  norm_num at h0

/-- Any `ℂ`-Lie algebra `L` with nonzero `ℤ²`-indexed generators satisfying the `genBlockBracket`
commutation relations must have `α = β`. -/
theorem eq_of_lie_basis_genBlockBracket {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (x : ℤ → ℤ → L) (hx : ∀ m i, x m i ≠ 0) (α β : ℂ)
    (hbr : ∀ m i n j, ⁅x m i, x n j⁆ =
      ((n : ℂ) * ((i : ℂ) + α) - (m : ℂ) * ((j : ℂ) + β)) • x (m + n) (i + j)) :
    α = β := by
  have h0 : ⁅x 1 0, x 1 0⁆ = 0 := lie_self (x 1 0)
  rw [hbr 1 0 1 0] at h0
  simp only [Int.cast_one, Int.cast_zero, zero_add, one_mul] at h0
  rcases smul_eq_zero.mp h0 with hcoeff | hx20
  · exact sub_eq_zero.mp hcoeff
  · exact absurd hx20 (hx 2 0)

/-- Specialization of `Cor. 2.3` (`main.tex:187-189`): any `ℂ`-Lie algebra `L` with a basis
`x : ℤ → ℤ → L` satisfying the `BlockWitt ℂ q` bracket relations is Lie-isomorphic to
`BlockWitt ℂ q`. -/
noncomputable def blockWittLieEquivOfBasis {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (x : ℤ → ℤ → L) (hlin : LinearIndependent ℂ (Function.uncurry x))
    (hspan : Submodule.span ℂ (Set.range (Function.uncurry x)) = ⊤) (q : ℂ)
    (hbr : ∀ m i n j, ⁅x m i, x n j⁆ =
      ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) • x (m + n) (i + j)) :
    BlockWitt ℂ q ≃ₗ⁅ℂ⁆ L :=
  let b : Module.Basis (ℤ × ℤ) ℂ L := Module.Basis.mk hlin (le_of_eq hspan.symm)
  let e : BlockWitt ℂ q ≃ₗ[ℂ] L := (BlockWitt.toFinsuppLinearEquiv ℂ q).trans b.repr.symm
  { e with
    map_lie' := by
      intro u v
      have he_L : ∀ m i : ℤ, e (BlockWitt.L ℂ q m i) = x m i := fun m i ↦ by
        simp only [e, LinearEquiv.trans_apply, BlockWitt.toFinsuppLinearEquiv_apply,
          BlockWitt.coeff_L, Module.Basis.repr_symm_single_one]
        exact Module.Basis.mk_apply hlin (le_of_eq hspan.symm) (m, i)
      let lhs : BlockWitt ℂ q →ₗ[ℂ] BlockWitt ℂ q →ₗ[ℂ] L :=
        { toFun := fun a ↦
            e.toLinearMap.comp ((LieAlgebra.lieBracket ℂ (BlockWitt ℂ q)) a)
          map_add' := fun a b ↦ LinearMap.ext fun c ↦ by
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
              LinearMap.add_apply, map_add, LieAlgebra.lieBracket_apply]
          map_smul' := fun r a ↦ LinearMap.ext fun c ↦ by
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
              LinearMap.smul_apply, map_smul, LieAlgebra.lieBracket_apply, RingHom.id_apply] }
      let rhs : BlockWitt ℂ q →ₗ[ℂ] BlockWitt ℂ q →ₗ[ℂ] L :=
        { toFun := fun a ↦
            ((LieAlgebra.lieBracket ℂ L) (e a)).comp e.toLinearMap
          map_add' := fun a b ↦ LinearMap.ext fun c ↦ by
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
              LinearMap.add_apply, map_add, LieAlgebra.lieBracket_apply]
          map_smul' := fun r a ↦ LinearMap.ext fun c ↦ by
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
              LinearMap.smul_apply, map_smul, LieAlgebra.lieBracket_apply, RingHom.id_apply] }
      have heq : lhs = rhs := BlockWitt.bilinearMap_ext_L fun m i n j ↦ by
        simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
          Function.comp_apply, LinearEquiv.coe_coe, LieAlgebra.lieBracket_apply,
          BlockWitt.lie_L_L, map_smul, he_L, hbr]
      exact DFunLike.congr_fun (DFunLike.congr_fun heq u) v }

/-- Image of a basis generator `BlockWitt.L ℂ q m i` under `blockWittLieEquivOfBasis`. -/
@[simp] theorem blockWittLieEquivOfBasis_apply_L {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (x : ℤ → ℤ → L) (hlin : LinearIndependent ℂ (Function.uncurry x))
    (hspan : Submodule.span ℂ (Set.range (Function.uncurry x)) = ⊤) (q : ℂ)
    (hbr : ∀ m i n j, ⁅x m i, x n j⁆ =
      ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) • x (m + n) (i + j))
    (m i : ℤ) :
    blockWittLieEquivOfBasis x hlin hspan q hbr (BlockWitt.L ℂ q m i) = x m i := by
  change ((BlockWitt.toFinsuppLinearEquiv ℂ q).trans
      (Module.Basis.mk hlin (le_of_eq hspan.symm)).repr.symm) (BlockWitt.L ℂ q m i) = x m i
  simp only [LinearEquiv.trans_apply, BlockWitt.toFinsuppLinearEquiv_apply, BlockWitt.coeff_L,
    Module.Basis.repr_symm_single_one]
  exact Module.Basis.mk_apply hlin (le_of_eq hspan.symm) (m, i)

end AlternatingAndLieEquiv

/-! ### 3. Bidirectional Refutation of `eq:RB` and `eq:RB_abstract` -/

section RefutePaperRBEq

/-- First direction (`main.tex:116-123`, `main.tex:214-224`): over `ℂ` at `q = 1/2, k = 1, k' = 0`,
the critical-line operator `BlockWitt.lineOp 1 0 (fun i ↦ 1 / ((i : ℂ) + 1/2))` is a genuine
weight-zero Lie Rota--Baxter operator on `BlockWitt ℂ (1/2)`, yet its profile fails
`BlockWitt.IsPaperRBEq` at `m = -1, i = 2, n = -1, j = 0`. -/
theorem isLieRotaBaxterOp_zero_and_not_isPaperRBEq_witness :
    let g : ℤ → ℂ := fun i ↦ 1 / ((i : ℂ) + 1 / 2)
    RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) (BlockWitt.lineOp (q := (1 / 2 : ℂ)) 1 0 g) ∧
      ¬ BlockWitt.IsPaperRBEq (1 / 2 : ℂ) 1 0 (BlockWitt.lineProfile 1 g) := by
  intro g
  have hmul : ∀ i : ℤ, ((i : ℂ) + 1 / 2) * g i = 1 := fun i ↦ by
    have hne : (i : ℂ) + 1 / 2 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
      have hi : (2 : ℤ) * i + 1 = 0 := by
        exact_mod_cast (by linarith : (2 : ℝ) * (i : ℝ) + 1 = 0)
      omega
    exact mul_one_div_cancel hne
  refine ⟨?_, ?_⟩
  · rw [BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff (by omega), BlockWitt.isLineRBEq_iff]
    intro i j
    simp only [add_zero]
    rw [hmul i, hmul j, sub_self, mul_zero]
  · intro hp
    rw [BlockWitt.isPaperRBEq_iff] at hp
    have h := hp (-1) 2 (-1) 0
    simp only [BlockWitt.lineProfile_apply, reduceIte, show (-1 : ℤ) + -1 + 1 = -1 by omega,
      show (-1 + 1 : ℤ) = 0 by omega, Int.cast_zero, zero_mul, sub_zero, add_zero,
      Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
    norm_num [g] at h

/-- Second direction (`main.tex:116-123`, `main.tex:214-224`): over `ZMod 2` at
`q = 1, k = 1, k' = 0`, the two-point profile supported at `(-1, 0)` and `(1, 1)` satisfies
`BlockWitt.IsPaperRBEq` everywhere, yet `BlockWitt.homOp 1 0 f` fails to be a weight-zero
Lie Rota--Baxter operator (violating `IsShiftedRBEq` at `m = -1, i = 0, n = 1, j = 1`). -/
theorem isPaperRBEq_and_not_isLieRotaBaxterOp_zero_zmod2_witness :
    let f : ℤ × ℤ → ZMod 2 := fun p ↦ if p = (-1, 0) ∨ p = (1, 1) then 1 else 0
    BlockWitt.IsPaperRBEq (1 : ZMod 2) 1 0 f ∧
      ¬ RotaBaxter.IsLieRotaBaxterOp (0 : ZMod 2)
          (BlockWitt.homOp (R := ZMod 2) (q := 1) 1 0 f) := by
  intro f
  refine ⟨?_, ?_⟩
  · rw [BlockWitt.isPaperRBEq_iff]
    intro m i n j
    have hf_a : f (-1, 0) = 1 := by simp [f]
    have hf_b : f (1, 1) = 1 := by simp [f]
    by_cases hm : (m, i) = (-1, 0) ∨ (m, i) = (1, 1) <;>
      by_cases hn : (n, j) = (-1, 0) ∨ (n, j) = (1, 1)
    · rcases hm with hm | hm <;> rcases hn with hn | hn
      · rw [Prod.ext_iff] at hm hn; obtain ⟨rfl, rfl⟩ := hm; obtain ⟨rfl, rfl⟩ := hn
        simp [f]
      · rw [Prod.ext_iff] at hm hn; obtain ⟨rfl, rfl⟩ := hm; obtain ⟨rfl, rfl⟩ := hn
        have hf_ab : f (-1 + 1 + 1, 0 + 1 + 0) = 1 := by simp [f]
        rw [hf_a, hf_b, hf_ab]
        decide
      · rw [Prod.ext_iff] at hm hn; obtain ⟨rfl, rfl⟩ := hm; obtain ⟨rfl, rfl⟩ := hn
        have hf_ba : f (1 + -1 + 1, 1 + 0 + 0) = 1 := by simp [f]
        rw [hf_b, hf_a, hf_ba]
        decide
      · rw [Prod.ext_iff] at hm hn; obtain ⟨rfl, rfl⟩ := hm; obtain ⟨rfl, rfl⟩ := hn
        simp [f]
    · have hfn : f (n, j) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)
      rcases hm with hm | hm
      · rw [Prod.ext_iff] at hm; obtain ⟨rfl, rfl⟩ := hm
        by_cases hsum : ((-1 : ℤ) + n + 1, (0 : ℤ) + j + 0) = (-1, 0) ∨
            ((-1 : ℤ) + n + 1, (0 : ℤ) + j + 0) = (1, 1)
        · rcases hsum with h1 | h1 <;> rw [Prod.ext_iff] at h1
          · obtain ⟨hn_eq, hj_eq⟩ := h1
            have hn' : n = -1 := by omega
            have hj' : j = 0 := by omega
            subst hn'; subst hj'; exact absurd (Or.inl rfl) hn
          · obtain ⟨hn_eq, hj_eq⟩ := h1
            have hn' : n = 1 := by omega
            have hj' : j = 1 := by omega
            subst hn'; subst hj'; exact absurd (Or.inr rfl) hn
        · simp [f, hfn]
      · rw [Prod.ext_iff] at hm; obtain ⟨rfl, rfl⟩ := hm
        by_cases hsum : ((1 : ℤ) + n + 1, (1 : ℤ) + j + 0) = (-1, 0) ∨
            ((1 : ℤ) + n + 1, (1 : ℤ) + j + 0) = (1, 1)
        · rcases hsum with h1 | h1 <;> rw [Prod.ext_iff] at h1
          · obtain ⟨hn_eq, hj_eq⟩ := h1
            have hn' : n = -3 := by omega
            have hj' : j = -1 := by omega
            subst hn'; subst hj'
            have hf_s : f (1 + -3 + 1, 1 + -1 + 0) = 1 := by simp [f]
            rw [hf_b, hfn, hf_s]
            decide
          · obtain ⟨hn_eq, hj_eq⟩ := h1
            have hn' : n = -1 := by omega
            have hj' : j = 0 := by omega
            subst hn'; subst hj'; exact absurd (Or.inl rfl) hn
        · have hfsum : f (1 + n + 1, 1 + j) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (hsum (by simpa using h))
          simp [hfn, hfsum]
    · have hfm : f (m, i) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)
      rcases hn with hn | hn
      · rw [Prod.ext_iff] at hn; obtain ⟨rfl, rfl⟩ := hn
        by_cases hsum : (m + -1 + 1, i + 0 + 0) = (-1, 0) ∨
            (m + -1 + 1, i + 0 + 0) = (1, 1)
        · rcases hsum with h1 | h1 <;> rw [Prod.ext_iff] at h1
          · obtain ⟨hm_eq, hi_eq⟩ := h1
            have hm' : m = -1 := by omega
            have hi' : i = 0 := by omega
            subst hm'; subst hi'; exact absurd (Or.inl rfl) hm
          · obtain ⟨hm_eq, hi_eq⟩ := h1
            have hm' : m = 1 := by omega
            have hi' : i = 1 := by omega
            subst hm'; subst hi'; exact absurd (Or.inr rfl) hm
        · simp [f, hfm]
      · rw [Prod.ext_iff] at hn; obtain ⟨rfl, rfl⟩ := hn
        by_cases hsum : (m + 1 + 1, i + 1 + 0) = (-1, 0) ∨
            (m + 1 + 1, i + 1 + 0) = (1, 1)
        · rcases hsum with h1 | h1 <;> rw [Prod.ext_iff] at h1
          · obtain ⟨hm_eq, hi_eq⟩ := h1
            have hm' : m = -3 := by omega
            have hi' : i = -1 := by omega
            subst hm'; subst hi'
            have hf_s : f (-3 + 1 + 1, -1 + 1 + 0) = 1 := by simp [f]
            rw [hfm, hf_b, hf_s]
            decide
          · obtain ⟨hm_eq, hi_eq⟩ := h1
            have hm' : m = -1 := by omega
            have hi' : i = 0 := by omega
            subst hm'; subst hi'; exact absurd (Or.inl rfl) hm
        · have hfsum : f (m + 1 + 1, i + 1) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (hsum (by simpa using h))
          simp [hfm, hfsum]
    · have hfm : f (m, i) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)
      have hfn : f (n, j) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)
      simp [hfm, hfn]
  · rw [BlockWitt.isLieRotaBaxterOp_zero_homOp_iff, BlockWitt.isShiftedRBEq_iff]
    intro hs
    have h := hs (-1) 0 1 1
    have hf_a : f (-1, 0) = 1 := by simp [f]
    have hf_b : f (1, 1) = 1 := by simp [f]
    have hf_ab : f (-1 + 1 + 1, 0 + 1 + 0) = 1 := by simp [f]
    rw [hf_a, hf_b, hf_ab] at h
    exact absurd h (by decide)

end RefutePaperRBEq

/-! ### 4. Refutation of the Universal Constraint `eq:constraint` and `eq:resonance_abstract` -/

section RefuteUniversalConstraint

/-- Literal universal algebraic constraint `(q - k')(m + k) f(m, i)^2 = 0` asserted in
`main.tex:63` (`eq:constraint`) and `main.tex:128` (`eq:resonance_abstract`). -/
@[expose] def IsPaperUniversalConstraint {R : Type*} [CommRing R] (q : R) (k k' : ℤ)
    (f : ℤ × ℤ → R) : Prop :=
  ∀ m i : ℤ, (q - (k' : R)) * ((m + k : ℤ) : R) * f (m, i) ^ 2 = 0

/-- Definitional unfolding of `IsPaperUniversalConstraint`. -/
theorem isPaperUniversalConstraint_def {R : Type*} [CommRing R] (q : R) (k k' : ℤ)
    (f : ℤ × ℤ → R) :
    IsPaperUniversalConstraint q k k' f =
      ∀ m i : ℤ, (q - (k' : R)) * ((m + k : ℤ) : R) * f (m, i) ^ 2 = 0 := rfl

@[simp, grind =] theorem isPaperUniversalConstraint_iff {R : Type*} [CommRing R] {q : R}
    {k k' : ℤ} {f : ℤ × ℤ → R} :
    IsPaperUniversalConstraint q k k' f ↔
      ∀ m i : ℤ, (q - (k' : R)) * ((m + k : ℤ) : R) * f (m, i) ^ 2 = 0 := Iff.rfl

private def offLineDelta02 (R : Type*) [Zero R] [One R] : ℤ × ℤ → R :=
  fun p ↦ if p = (0, -2) then 1 else 0

private lemma offLineDelta02_shifted :
    BlockWitt.IsShiftedRBEq (1 : ℂ) 1 0 (offLineDelta02 ℂ) := by
  rw [BlockWitt.isShiftedRBEq_iff]
  intro m i n j
  by_cases hm : (m, i) = (0, -2) <;> by_cases hn : (n, j) = (0, -2)
  · rw [Prod.ext_iff] at hm hn; obtain ⟨rfl, rfl⟩ := hm; obtain ⟨rfl, rfl⟩ := hn
    simp [offLineDelta02]
  · rw [Prod.ext_iff] at hm; obtain ⟨rfl, rfl⟩ := hm
    have hfn : offLineDelta02 ℂ (n, j) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)
    by_cases hsum : ((0 : ℤ) + n + 1, (-2 : ℤ) + j + 0) = (0, -2)
    · rw [Prod.ext_iff] at hsum; obtain ⟨hn_eq, hj_eq⟩ := hsum
      have hn' : n = -1 := by omega
      have hj' : j = 0 := by omega
      subst hn'; subst hj'
      simp [offLineDelta02]; norm_num
    · have hfsum : offLineDelta02 ℂ (0 + n + 1, -2 + j + 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hsum h)
      have hn' : ¬(n = 0 ∧ j = -2) := fun ⟨h1, h2⟩ ↦ hn (by simp [h1, h2])
      have hs' : ¬(n + 1 = 0 ∧ j = 0) := fun ⟨h1, h2⟩ ↦ hsum (by simp [Prod.ext_iff]; omega)
      simp [offLineDelta02, hn', hs']
  · rw [Prod.ext_iff] at hn; obtain ⟨rfl, rfl⟩ := hn
    have hfm : offLineDelta02 ℂ (m, i) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)
    by_cases hsum : (m + 0 + 1, i + -2 + 0) = (0, -2)
    · rw [Prod.ext_iff] at hsum; obtain ⟨hm_eq, hi_eq⟩ := hsum
      have hm' : m = -1 := by omega
      have hi' : i = 0 := by omega
      subst hm'; subst hi'
      simp [offLineDelta02]; norm_num
    · have hm' : ¬(m = 0 ∧ i = -2) := fun ⟨h1, h2⟩ ↦ hm (by simp [h1, h2])
      have hs' : ¬(m + 1 = 0 ∧ i = 0) := fun ⟨h1, h2⟩ ↦ hsum (by simp [Prod.ext_iff]; omega)
      simp [offLineDelta02, hm', hs']
  · have hfm : offLineDelta02 ℂ (m, i) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)
    have hfn : offLineDelta02 ℂ (n, j) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)
    simp [hfm, hfn]

private lemma offLineDelta02_paper :
    BlockWitt.IsPaperRBEq (1 : ℂ) 1 0 (offLineDelta02 ℂ) := by
  rw [BlockWitt.isPaperRBEq_iff]
  intro m i n j
  by_cases hm : (m, i) = (0, -2) <;> by_cases hn : (n, j) = (0, -2)
  · rw [Prod.ext_iff] at hm hn; obtain ⟨rfl, rfl⟩ := hm; obtain ⟨rfl, rfl⟩ := hn
    simp [offLineDelta02]
  · rw [Prod.ext_iff] at hm; obtain ⟨rfl, rfl⟩ := hm
    have hfn : offLineDelta02 ℂ (n, j) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)
    by_cases hsum : ((0 : ℤ) + n + 1, (-2 : ℤ) + j + 0) = (0, -2)
    · rw [Prod.ext_iff] at hsum; obtain ⟨hn_eq, hj_eq⟩ := hsum
      have hn' : n = -1 := by omega
      have hj' : j = 0 := by omega
      subst hn'; subst hj'
      simp [offLineDelta02]; norm_num
    · have hn' : ¬(n = 0 ∧ j = -2) := fun ⟨h1, h2⟩ ↦ hn (by simp [h1, h2])
      have hs' : ¬(n + 1 = 0 ∧ j = 0) := fun ⟨h1, h2⟩ ↦ hsum (by simp [Prod.ext_iff]; omega)
      simp [offLineDelta02, hn', hs']
  · rw [Prod.ext_iff] at hn; obtain ⟨rfl, rfl⟩ := hn
    have hfm : offLineDelta02 ℂ (m, i) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)
    by_cases hsum : (m + 0 + 1, i + -2 + 0) = (0, -2)
    · rw [Prod.ext_iff] at hsum; obtain ⟨hm_eq, hi_eq⟩ := hsum
      have hm' : m = -1 := by omega
      have hi' : i = 0 := by omega
      subst hm'; subst hi'
      simp [offLineDelta02]; norm_num
    · have hm' : ¬(m = 0 ∧ i = -2) := fun ⟨h1, h2⟩ ↦ hm (by simp [h1, h2])
      have hs' : ¬(m + 1 = 0 ∧ i = 0) := fun ⟨h1, h2⟩ ↦ hsum (by simp [Prod.ext_iff]; omega)
      simp [offLineDelta02, hm', hs']
  · have hfm : offLineDelta02 ℂ (m, i) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)
    have hfn : offLineDelta02 ℂ (n, j) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)
    simp [hfm, hfn]

/-- Disproof of `eq:constraint` (`main.tex:63`) and `eq:resonance_abstract` (`main.tex:128`) for
genuine weight-zero Lie Rota--Baxter operators: at `q = 1, k = 1, k' = 0`, the single-point
operator with `f(0, -2) = 1` satisfies `RotaBaxter.IsLieRotaBaxterOp 0`, yet
`(1 - 0)(0 + 1) f(0, -2)^2 = 1 ≠ 0`. -/
theorem not_paperUniversalConstraint :
    ¬ ∀ (q : ℂ) (k k' : ℤ) (f : ℤ × ℤ → ℂ),
      RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) (BlockWitt.homOp (R := ℂ) (q := q) k k' f) →
        IsPaperUniversalConstraint q k k' f := by
  intro h
  have huc := h 1 1 0 (offLineDelta02 ℂ)
    (BlockWitt.isLieRotaBaxterOp_zero_homOp_iff.mpr offLineDelta02_shifted)
  rw [isPaperUniversalConstraint_iff] at huc
  have hval := huc 0 (-2)
  simp [offLineDelta02] at hval

/-- Disproof of `eq:constraint` (`main.tex:63`) and `eq:resonance_abstract` (`main.tex:128`) even
under the literal paper equation `IsPaperRBEq`: at `q = 1, k = 1, k' = 0`, the same single-point
profile `f(0, -2) = 1` satisfies `IsPaperRBEq 1 1 0 f`, yet `(1 - 0)(0 + 1) f(0, -2)^2 = 1 ≠ 0`. -/
theorem not_paperUniversalConstraint_of_isPaperRBEq :
    ¬ ∀ (q : ℂ) (k k' : ℤ) (f : ℤ × ℤ → ℂ),
      BlockWitt.IsPaperRBEq q k k' f → IsPaperUniversalConstraint q k k' f := by
  intro h
  have huc := h 1 1 0 (offLineDelta02 ℂ) offLineDelta02_paper
  rw [isPaperUniversalConstraint_iff] at huc
  have hval := huc 0 (-2)
  simp [offLineDelta02] at hval

end RefuteUniversalConstraint

end

end Papers.arxiv_2512_12093
