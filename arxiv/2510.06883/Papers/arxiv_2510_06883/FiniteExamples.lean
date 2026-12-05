module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messaoud Guesba, Ismail Lakehal, Sid Ahmed
   Ould Ahmed Mahmoud, "Structural properties of 2-C-normal operators", arXiv:2510.06883,
   https://arxiv.org/abs/2510.06883. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_06883/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_06883.Basic
import Papers.arxiv_2510_06883.Structure

/-!
# Finite-Dimensional Matrix Examples and Families for $2$-$C$-Normality

This module formalizes the finite-dimensional concrete examples, matrix families, and Example 2.3
erratum disproof and repair from `arXiv:2510.06883` (*Structural properties of $2$-$C$-normal
operators*):

1. **Conjugations on `EuclideanSpace ℂ (Fin n)`**: reversed conjugation `revConj`, flip
   conjugation `flipConjTwo`, $3$-dimensional reversal `revConjThree`, and standard coordinate
   conjugation `coordConjTwo`.
2. **Two-dimensional examples and Example 2.3 erratum**:
   - Disproof of the claim that $\begin{pmatrix} 3 & 5 \\ 1 & 3 \end{pmatrix}$ fails
     $C$-normality for `flipConjTwo`: it is `flipConjTwo`-symmetric, hence $C$-normal and
     $2$-$C$-normal (`isCNormal_flipConjTwo_exampleOneClaimedOp`).
   - Repaired separating witness $\mathrm{diag}(1, 2)$ (`diagTwoOneTwoOp`), which is
     $2$-`flipConjTwo`-normal yet fails `flipConjTwo`-normality
     (`exists_twoCNormalWith_not_isCNormal_finTwo`).
   - Self-adjoint $2 \times 2$ example $\begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix}$ with
     standard coordinate conjugation, illustrating commutation of $S$ with $C S^2 C$
     (`commute_symmTwoTwoOneThreeOp_conjOp_sq`).
3. **Finite-dimensional matrix families**:
   - Upper-triangular $3 \times 3$ real matrices $\begin{pmatrix} 0 & a & b \\ 0 & 0 & c \\
     0 & 0 & 0 \end{pmatrix}$ under `revConjThree` are $2$-$C$-normal iff $b = 0$ or $a = c$
     (`isTwoCNormalWith_revConjThree_upperTriThreeOp_iff`).
   - Nilpotent weighted shifts on $\mathbb{C}^{2n+1}$ under `revConj (2 * n + 1)` are always
     $2$-$C$-normal (`isTwoCNormalWith_revConj_finOddShiftOp`).
   - Hermitian tridiagonal bisymmetric $(2k+1) \times (2k+1)$ matrices are self-adjoint,
     $2$-normal, invariant under `revConj (2 * k + 1)`, and hence $2$-$C$-normal via
     `isTwoCNormalWith_iff_isTwoNormal_of_conjOp_eq` (`isTwoCNormalWith_revConj_tridiagBisymOp`).

## Main declarations

- `Papers.arxiv_2510_06883.revConj`, `Papers.arxiv_2510_06883.flipConjTwo`,
  `Papers.arxiv_2510_06883.revConjThree`, `Papers.arxiv_2510_06883.coordConjTwo`.
- `Papers.arxiv_2510_06883.isCSymmetric_flipConjTwo_exampleOneClaimedOp`,
  `Papers.arxiv_2510_06883.isCNormal_flipConjTwo_exampleOneClaimedOp`,
  `Papers.arxiv_2510_06883.exists_twoCNormalWith_not_isCNormal_finTwo`,
  `Papers.arxiv_2510_06883.commute_symmTwoTwoOneThreeOp_conjOp_sq`.
- `Papers.arxiv_2510_06883.upperTriThreeOp`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_revConjThree_upperTriThreeOp_iff`.
- `Papers.arxiv_2510_06883.finOddShiftOp`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_revConj_finOddShiftOp`.
- `Papers.arxiv_2510_06883.tridiagBisymOp`,
  `Papers.arxiv_2510_06883.isSelfAdjoint_tridiagBisymOp`,
  `Papers.arxiv_2510_06883.conjOp_revConj_tridiagBisymOp`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_revConj_tridiagBisymOp`.

## Source correspondence

- `example.tex` (`arXiv:2510.06883`), Section 2:
  - Example 2.3 (L221–240): `exampleOneClaimedOp`, `diagTwoOneTwoOp`,
    `isCSymmetric_flipConjTwo_exampleOneClaimedOp`,
    `isCNormal_flipConjTwo_exampleOneClaimedOp`,
    `exists_twoCNormalWith_not_isCNormal_finTwo`.
  - Proposition 2.10 (L408–584): `finOddShiftOp`, `isTwoCNormalWith_revConj_finOddShiftOp`.
  - Example 2.12 (L605–618): `symmTwoTwoOneThreeOp`,
    `commute_symmTwoTwoOneThreeOp_conjOp_sq`.
  - Proposition 2.17 (L732–876): `upperTriThreeOp`,
    `isTwoCNormalWith_revConjThree_upperTriThreeOp_iff_or`,
    `isTwoCNormalWith_revConjThree_upperTriThreeOp_iff`.
  - Remark 2.19 (L911–952): `tridiagBisymOp`, `isSelfAdjoint_tridiagBisymOp`,
    `conjOp_revConj_tridiagBisymOp`, `isTwoCNormalWith_revConj_tridiagBisymOp`.

## Formalization Notes

1. `example.tex` (`arXiv:2510.06883`), Example 2.3 (L221–240): claims that
   $S = \begin{pmatrix} 3 & 5 \\ 1 & 3 \end{pmatrix}$ with $C(z_1, z_2) = (\overline{z_2},
   \overline{z_1})$ is $2$-$C$-normal without being $C$-normal. In fact $C S^* C = S$, so $S$ is
   $C$-symmetric and hence $C$-normal (`isCNormal_flipConjTwo_exampleOneClaimedOp`). The diagonal
   operator $\mathrm{diag}(1, 2)$ (`diagTwoOneTwoOp`) provides a valid separating witness
   (`exists_twoCNormalWith_not_isCNormal_finTwo`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_06883

open InnerProductSpace ContinuousLinearMap PaperLib.InnerProductSpace PaperLib.ContinuousLinearMap

section FiniteConjugations

/-- Reversed coordinatewise conjugation on `EuclideanSpace ℂ (Fin n)`:
`x ↦ (starRingEnd ℂ (x n.rev), ...)`. -/
def revConj (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ starRingEnd ℂ (x i.rev)
  invFun x := WithLp.toLp 2 fun i ↦ starRingEnd ℂ (x i.rev)
  map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by simp
  map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by simp
  left_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by simp
  right_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Coordinate evaluation of `revConj`. -/
@[simp, grind =]
theorem revConj_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    revConj n x i = starRingEnd ℂ (x i.rev) := by rfl

/-- `revConj n` is its own inverse. -/
@[simp]
theorem revConj_symm (n : ℕ) : (revConj n).symm = revConj n := by rfl

/-- `revConj n` is a conjugation on `EuclideanSpace ℂ (Fin n)`. -/
theorem isConjugation_revConj (n : ℕ) : IsConjugation (revConj n) := fun x ↦
  WithLp.ofLp_injective 2 <| funext fun i ↦ by simp

/-- Flip conjugation `C (z₁, z₂) = (conj z₂, conj z₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
def flipConjTwo : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) := revConj 2

/-- Definitional expansion of `flipConjTwo`. -/
theorem flipConjTwo_def : flipConjTwo = revConj 2 := by rfl

/-- Coordinate evaluation of `flipConjTwo`. -/
@[simp, grind =]
theorem flipConjTwo_apply (x : EuclideanSpace ℂ (Fin 2)) :
    flipConjTwo x = WithLp.toLp 2 ![starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)] :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> rfl

/-- `flipConjTwo` is a conjugation. -/
theorem isConjugation_flipConjTwo : IsConjugation flipConjTwo := isConjugation_revConj 2

/-- Reversed conjugation `C (z₁, z₂, z₃) = (conj z₃, conj z₂, conj z₁)` on
`EuclideanSpace ℂ (Fin 3)`. -/
def revConjThree : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 3) := revConj 3

/-- Definitional expansion of `revConjThree`. -/
theorem revConjThree_def : revConjThree = revConj 3 := by rfl

/-- Coordinate evaluation of `revConjThree`. -/
@[simp, grind =]
theorem revConjThree_apply (x : EuclideanSpace ℂ (Fin 3)) :
    revConjThree x =
      WithLp.toLp 2 ![starRingEnd ℂ (x 2), starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)] :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> rfl

/-- `revConjThree` is a conjugation. -/
theorem isConjugation_revConjThree : IsConjugation revConjThree := isConjugation_revConj 3

/-- Standard coordinatewise conjugation on `EuclideanSpace ℂ (Fin 2)`. -/
def coordConjTwo : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).conjugation

/-- Definitional expansion of `coordConjTwo`. -/
theorem coordConjTwo_def :
    coordConjTwo = (EuclideanSpace.basisFun (Fin 2) ℂ).conjugation := by rfl

/-- Coordinate evaluation of `coordConjTwo`. -/
@[simp, grind =]
theorem coordConjTwo_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    coordConjTwo x i = starRingEnd ℂ (x i) := by
  rw [← EuclideanSpace.basisFun_inner (Fin 2) ℂ x i,
    ← EuclideanSpace.basisFun_inner (Fin 2) ℂ (coordConjTwo x) i]
  exact (EuclideanSpace.basisFun (Fin 2) ℂ).inner_conjugation x i

/-- `coordConjTwo` is a conjugation. -/
theorem isConjugation_coordConjTwo : IsConjugation coordConjTwo :=
  isConjugation_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℂ)

end FiniteConjugations

section FinTwoExamples

/-- The $2 \times 2$ operator `[[3, 5], [1, 3]]` on `EuclideanSpace ℂ (Fin 2)`. -/
def exampleOneClaimedOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![3 * x 0 + 5 * x 1, x 0 + 3 * x 1]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp <;> ring }

/-- Coordinate formula for `exampleOneClaimedOp`. -/
@[simp, grind =]
theorem exampleOneClaimedOp_apply (x : EuclideanSpace ℂ (Fin 2)) :
    exampleOneClaimedOp x = WithLp.toLp 2 ![3 * x 0 + 5 * x 1, x 0 + 3 * x 1] := by rfl

/-- Adjoint of `exampleOneClaimedOp`: the transpose operator `[[3, 1], [5, 3]]`. -/
theorem adjoint_exampleOneClaimedOp_apply (x : EuclideanSpace ℂ (Fin 2)) :
    exampleOneClaimedOp.adjoint x = WithLp.toLp 2 ![3 * x 0 + x 1, 5 * x 0 + 3 * x 1] := by
  let adj : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun y := WithLp.toLp 2 fun i ↦ match i with
          | 0 => 3 * y 0 + y 1
          | 1 => 5 * y 0 + 3 * y 1
        map_add' y₁ y₂ := WithLp.ofLp_injective 2 <| funext fun i ↦ by
          fin_cases i <;> simp only [PiLp.add_apply] <;> ring
        map_smul' c y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
          fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
  have hadj (y : EuclideanSpace ℂ (Fin 2)) :
      adj y = WithLp.toLp 2 ![3 * y 0 + y 1, 5 * y 0 + 3 * y 1] :=
    WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> rfl
  have h : exampleOneClaimedOp.adjoint = adj := by
    refine ((eq_adjoint_iff adj exampleOneClaimedOp).2 fun u v ↦ ?_).symm
    simp only [PiLp.inner_apply, Fin.sum_univ_two, exampleOneClaimedOp_apply, hadj,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply,
      star_add, star_mul, star_ofNat]
    ring
  rw [h, hadj]

/-- Disproof of the non-$C$-normality claim: `[[3, 5], [1, 3]]` is in fact
`flipConjTwo`-symmetric. -/
theorem isCSymmetric_flipConjTwo_exampleOneClaimedOp :
    IsCSymmetric flipConjTwo exampleOneClaimedOp := by
  rw [isCSymmetric_iff]; intro x
  refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
  fin_cases i <;> simp [adjoint_exampleOneClaimedOp_apply, map_ofNat] <;> ring

/-- Consequently `[[3, 5], [1, 3]]` is `flipConjTwo`-normal (refuting the claim that it is not
$C$-normal). -/
theorem isCNormal_flipConjTwo_exampleOneClaimedOp :
    IsCNormal flipConjTwo exampleOneClaimedOp :=
  isCSymmetric_flipConjTwo_exampleOneClaimedOp.isCNormal isConjugation_flipConjTwo

/-- In particular `[[3, 5], [1, 3]]` is $2$-`flipConjTwo`-normal. -/
theorem isTwoCNormalWith_flipConjTwo_exampleOneClaimedOp :
    IsTwoCNormalWith flipConjTwo exampleOneClaimedOp :=
  isTwoCNormalWith_of_isCNormal isConjugation_flipConjTwo
    isCNormal_flipConjTwo_exampleOneClaimedOp

/-- Diagonal operator `diag(1, 2)` on `EuclideanSpace ℂ (Fin 2)`. -/
def diagTwoOneTwoOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![x 0, 2 * x 1]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp [mul_add]
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp [mul_left_comm] }

/-- Coordinate formula for `diagTwoOneTwoOp`. -/
@[simp, grind =]
theorem diagTwoOneTwoOp_apply (x : EuclideanSpace ℂ (Fin 2)) :
    diagTwoOneTwoOp x = WithLp.toLp 2 ![x 0, 2 * x 1] := by rfl

/-- `diagTwoOneTwoOp` is self-adjoint. -/
theorem isSelfAdjoint_diagTwoOneTwoOp : IsSelfAdjoint diagTwoOneTwoOp := by
  rw [isSelfAdjoint_iff, star_eq_adjoint]
  refine ((eq_adjoint_iff diagTwoOneTwoOp diagTwoOneTwoOp).2 fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, Fin.sum_univ_two, diagTwoOneTwoOp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_mul, star_ofNat]
  ring

/-- `diag(1, 2)` is $2$-`flipConjTwo`-normal. -/
theorem isTwoCNormalWith_flipConjTwo_diagTwoOneTwoOp :
    IsTwoCNormalWith flipConjTwo diagTwoOneTwoOp := by
  rw [isTwoCNormalWith_iff_adjoint_apply isConjugation_flipConjTwo]; intro x
  rw [isSelfAdjoint_diagTwoOneTwoOp.adjoint_eq]
  exact WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp

/-- `diag(1, 2)` fails `flipConjTwo`-normality. -/
theorem not_isCNormal_flipConjTwo_diagTwoOneTwoOp :
    ¬ IsCNormal flipConjTwo diagTwoOneTwoOp := by
  intro hC; rw [isCNormal_iff] at hC
  have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
    (hC (EuclideanSpace.basisFun (Fin 2) ℂ 0))
  rw [isSelfAdjoint_diagTwoOneTwoOp.adjoint_eq] at hval
  simp only [flipConjTwo_apply, diagTwoOneTwoOp_apply, EuclideanSpace.basisFun_apply] at hval
  norm_num [map_ofNat] at hval

/-- Repaired separating witness on `EuclideanSpace ℂ (Fin 2)`: `diag(1, 2)` is
$2$-`flipConjTwo`-normal without being `flipConjTwo`-normal. -/
theorem exists_twoCNormalWith_not_isCNormal_finTwo :
    ∃ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsTwoCNormalWith flipConjTwo S ∧ ¬ IsCNormal flipConjTwo S :=
  ⟨diagTwoOneTwoOp, isTwoCNormalWith_flipConjTwo_diagTwoOneTwoOp,
    not_isCNormal_flipConjTwo_diagTwoOneTwoOp⟩

/-- The symmetric $2 \times 2$ operator `[[2, 1], [1, 3]]` on `EuclideanSpace ℂ (Fin 2)`. -/
def symmTwoTwoOneThreeOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 3 * x 1]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp <;> ring }

/-- Coordinate formula for `symmTwoTwoOneThreeOp`. -/
@[simp, grind =]
theorem symmTwoTwoOneThreeOp_apply (x : EuclideanSpace ℂ (Fin 2)) :
    symmTwoTwoOneThreeOp x = WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 3 * x 1] := by rfl

/-- `symmTwoTwoOneThreeOp` is self-adjoint. -/
theorem isSelfAdjoint_symmTwoTwoOneThreeOp : IsSelfAdjoint symmTwoTwoOneThreeOp := by
  rw [isSelfAdjoint_iff, star_eq_adjoint]
  refine ((eq_adjoint_iff symmTwoTwoOneThreeOp symmTwoTwoOneThreeOp).2 fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, Fin.sum_univ_two, symmTwoTwoOneThreeOp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply,
    star_add, star_mul, star_ofNat]
  ring

/-- `symmTwoTwoOneThreeOp` is `coordConjTwo`-symmetric. -/
theorem isCSymmetric_coordConjTwo_symmTwoTwoOneThreeOp :
    IsCSymmetric coordConjTwo symmTwoTwoOneThreeOp := by
  rw [isCSymmetric_iff]; intro x; rw [isSelfAdjoint_symmTwoTwoOneThreeOp.adjoint_eq]
  exact WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp [map_ofNat]

/-- `symmTwoTwoOneThreeOp` is $2$-`coordConjTwo`-normal. -/
theorem isTwoCNormalWith_coordConjTwo_symmTwoTwoOneThreeOp :
    IsTwoCNormalWith coordConjTwo symmTwoTwoOneThreeOp :=
  isTwoCNormalWith_of_isCNormal isConjugation_coordConjTwo
    (isCSymmetric_coordConjTwo_symmTwoTwoOneThreeOp.isCNormal isConjugation_coordConjTwo)

/-- Being self-adjoint and $2$-`coordConjTwo`-normal, `symmTwoTwoOneThreeOp` commutes with
`conjOp coordConjTwo (symmTwoTwoOneThreeOp ^ 2)`. -/
theorem commute_symmTwoTwoOneThreeOp_conjOp_sq :
    Commute symmTwoTwoOneThreeOp (conjOp coordConjTwo (symmTwoTwoOneThreeOp ^ 2)) :=
  commute_conjOp_sq_of_isSelfAdjoint isConjugation_coordConjTwo
    isSelfAdjoint_symmTwoTwoOneThreeOp isTwoCNormalWith_coordConjTwo_symmTwoTwoOneThreeOp

end FinTwoExamples

section UpperTriThree

/-- Upper-triangular $3 \times 3$ operator `[[0, a, b], [0, 0, c], [0, 0, 0]]` with real entries
`a, b, c : ℝ` on `EuclideanSpace ℂ (Fin 3)`. -/
def upperTriThreeOp (a b c : ℝ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![(a : ℂ) * x 1 + (b : ℂ) * x 2, (c : ℂ) * x 2, 0]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' r x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp <;> ring }

/-- Coordinate formula for `upperTriThreeOp`. -/
@[simp, grind =]
theorem upperTriThreeOp_apply (a b c : ℝ) (x : EuclideanSpace ℂ (Fin 3)) :
    upperTriThreeOp a b c x =
      WithLp.toLp 2 ![(a : ℂ) * x 1 + (b : ℂ) * x 2, (c : ℂ) * x 2, 0] := by rfl

/-- Adjoint of `upperTriThreeOp a b c` for real parameters `a, b, c : ℝ`. -/
theorem adjoint_upperTriThreeOp_apply (a b c : ℝ) (x : EuclideanSpace ℂ (Fin 3)) :
    (upperTriThreeOp a b c).adjoint x =
      WithLp.toLp 2 ![0, (a : ℂ) * x 0, (b : ℂ) * x 0 + (c : ℂ) * x 1] := by
  let adj : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun y := WithLp.toLp 2 fun i ↦ match i with
          | 0 => 0
          | 1 => (a : ℂ) * y 0
          | 2 => (b : ℂ) * y 0 + (c : ℂ) * y 1
        map_add' y₁ y₂ := WithLp.ofLp_injective 2 <| funext fun i ↦ by
          fin_cases i <;> simp only [PiLp.add_apply] <;> ring
        map_smul' r y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
          fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
  have hadj (y : EuclideanSpace ℂ (Fin 3)) :
      adj y = WithLp.toLp 2 ![0, (a : ℂ) * y 0, (b : ℂ) * y 0 + (c : ℂ) * y 1] :=
    WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> rfl
  have h : (upperTriThreeOp a b c).adjoint = adj := by
    refine ((eq_adjoint_iff adj (upperTriThreeOp a b c)).2 fun u v ↦ ?_).symm
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    have ha0 : adj u 0 = 0 := rfl
    have ha1 : adj u 1 = (a : ℂ) * u 0 := rfl
    have ha2 : adj u 2 = (b : ℂ) * u 0 + (c : ℂ) * u 1 := rfl
    have hs0 : upperTriThreeOp a b c v 0 = (a : ℂ) * v 1 + (b : ℂ) * v 2 := rfl
    have hs1 : upperTriThreeOp a b c v 1 = (c : ℂ) * v 2 := rfl
    have hs2 : upperTriThreeOp a b c v 2 = 0 := rfl
    simp only [Fin.isValue, ha0, ha1, ha2, hs0, hs1, hs2, RCLike.inner_apply,
      map_zero, map_add, map_mul, Complex.conj_ofReal]
    ring
  rw [h, hadj]

/-- Exact characterization of $2$-`revConjThree`-normality for `upperTriThreeOp a b c` (`a, b, c
: ℝ`): it holds if and only if `b = 0` or `a = c`. -/
theorem isTwoCNormalWith_revConjThree_upperTriThreeOp_iff_or (a b c : ℝ) :
    IsTwoCNormalWith revConjThree (upperTriThreeOp a b c) ↔ b = 0 ∨ a = c := by
  rw [isTwoCNormalWith_iff_adjoint_apply isConjugation_revConjThree]
  constructor
  · intro h
    have he1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1)
      (h (EuclideanSpace.basisFun (Fin 3) ℂ 0))
    simp only [revConjThree_apply, upperTriThreeOp_apply, adjoint_upperTriThreeOp_apply,
      EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, map_zero, map_add, map_mul,
      map_one, Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one] at he1
    have h1c : ((a * c ^ 2 + b ^ 2 * c : ℝ) : ℂ) = ((a * b ^ 2 + a * c ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination he1
    have h1r : a * c ^ 2 + b ^ 2 * c = a * b ^ 2 + a * c ^ 2 := by exact_mod_cast h1c
    by_cases hb : b = 0
    · exact Or.inl hb
    · refine Or.inr ?_
      have hsq : b ^ 2 * (c - a) = 0 := by linarith
      have hca : c - a = 0 := (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hb)
      linarith
  · intro hab x
    have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    rcases hfin i with rfl | rfl | rfl
    · simp [adjoint_upperTriThreeOp_apply]
    all_goals
      simp only [WithLp.ofLp_toLp, revConjThree_apply, upperTriThreeOp_apply,
        adjoint_upperTriThreeOp_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, map_zero, map_add,
        map_mul, Complex.conj_ofReal]
      rcases hab with rfl | rfl
      · simp only [Complex.ofReal_zero]; ring
      · ring

/-- Equivalent form matching the case split `b = 0 ∨ (b ≠ 0 ∧ a = c)`. -/
theorem isTwoCNormalWith_revConjThree_upperTriThreeOp_iff (a b c : ℝ) :
    IsTwoCNormalWith revConjThree (upperTriThreeOp a b c) ↔ b = 0 ∨ (b ≠ 0 ∧ a = c) := by
  rw [isTwoCNormalWith_revConjThree_upperTriThreeOp_iff_or]; tauto

/-- Sufficiency form for `upperTriThreeOp a b c`. -/
theorem isTwoCNormalWith_revConjThree_upperTriThreeOp (a b c : ℝ) (h : b = 0 ∨ (b ≠ 0 ∧ a = c)) :
    IsTwoCNormalWith revConjThree (upperTriThreeOp a b c) :=
  (isTwoCNormalWith_revConjThree_upperTriThreeOp_iff a b c).mpr h

end UpperTriThree

section FinOddShift

/-- Nilpotent weighted forward shift on `EuclideanSpace ℂ (Fin (2 * n + 1))`, mapping
`e i.castSucc ↦ α i • e i.succ` and `e (Fin.last (2 * n)) ↦ 0`. -/
def finOddShiftOp {n : ℕ} (α : Fin (2 * n) → ℂ) :
    EuclideanSpace ℂ (Fin (2 * n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 (Fin.cases 0 fun k ↦ α k * x k.castSucc)
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        cases i using Fin.cases with
        | zero => simp
        | succ k => simp [mul_add]
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        cases i using Fin.cases with
        | zero => simp
        | succ k => simp; ring }

/-- Value of `finOddShiftOp α x` at index `0`. -/
@[simp, grind =]
theorem finOddShiftOp_apply_zero {n : ℕ} (α : Fin (2 * n) → ℂ)
    (x : EuclideanSpace ℂ (Fin (2 * n + 1))) :
    finOddShiftOp α x 0 = 0 := by rfl

/-- Value of `finOddShiftOp α x` at successor index `k.succ`. -/
@[simp, grind =]
theorem finOddShiftOp_apply_succ {n : ℕ} (α : Fin (2 * n) → ℂ)
    (x : EuclideanSpace ℂ (Fin (2 * n + 1))) (k : Fin (2 * n)) :
    finOddShiftOp α x k.succ = α k * x k.castSucc := by rfl

/-- Action of `finOddShiftOp α` on a non-terminal standard basis vector. -/
theorem finOddShiftOp_basis_castSucc {n : ℕ} (α : Fin (2 * n) → ℂ) (k : Fin (2 * n)) :
    finOddShiftOp α (EuclideanSpace.basisFun (Fin (2 * n + 1)) ℂ k.castSucc) =
      α k • EuclideanSpace.basisFun (Fin (2 * n + 1)) ℂ k.succ := by
  refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp [EuclideanSpace.basisFun_apply]
  | succ j =>
    simp only [finOddShiftOp_apply_succ, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.succ_inj, Fin.castSucc_inj]
    by_cases h : j = k <;> simp [h]

/-- Action of `finOddShiftOp α` on the last standard basis vector. -/
theorem finOddShiftOp_basis_last {n : ℕ} (α : Fin (2 * n) → ℂ) :
    finOddShiftOp α (EuclideanSpace.basisFun (Fin (2 * n + 1)) ℂ (Fin.last (2 * n))) = 0 := by
  refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
  cases i using Fin.cases with
  | zero => rfl
  | succ k => simp [EuclideanSpace.basisFun_apply, Fin.castSucc_ne_last]

private theorem adjoint_finOddShiftOp_eq {n : ℕ} (α : Fin (2 * n) → ℂ) :
    (finOddShiftOp α).adjoint =
      LinearMap.toContinuousLinearMap
        { toFun y := WithLp.toLp 2 (Fin.lastCases 0 fun k ↦ starRingEnd ℂ (α k) * y k.succ)
          map_add' y₁ y₂ := WithLp.ofLp_injective 2 <| funext fun i ↦ by
            cases i using Fin.lastCases with
            | last => simp
            | cast k => simp [mul_add]
          map_smul' c y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
            cases i using Fin.lastCases with
            | last => simp
            | cast k => simp; ring } := by
  refine ((eq_adjoint_iff _ (finOddShiftOp α)).2 fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, finOddShiftOp_apply_zero,
    finOddShiftOp_apply_succ, starRingEnd_apply, star_zero, zero_mul, zero_add, mul_zero,
    add_zero, star_mul, star_star]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Value of `(finOddShiftOp α).adjoint x` at `k.castSucc`. -/
@[simp]
theorem adjoint_finOddShiftOp_apply_castSucc {n : ℕ} (α : Fin (2 * n) → ℂ)
    (x : EuclideanSpace ℂ (Fin (2 * n + 1))) (k : Fin (2 * n)) :
    (finOddShiftOp α).adjoint x k.castSucc = starRingEnd ℂ (α k) * x k.succ := by
  rw [adjoint_finOddShiftOp_eq]; simp

/-- Value of `(finOddShiftOp α).adjoint x` at `Fin.last (2 * n)`. -/
@[simp]
theorem adjoint_finOddShiftOp_apply_last {n : ℕ} (α : Fin (2 * n) → ℂ)
    (x : EuclideanSpace ℂ (Fin (2 * n + 1))) :
    (finOddShiftOp α).adjoint x (Fin.last (2 * n)) = 0 := by
  rw [adjoint_finOddShiftOp_eq]; simp

private lemma fin_rev_castSucc {m : ℕ} (k : Fin m) :
    (Fin.castSucc k).rev = (Fin.rev k).succ := by ext; simp [Fin.val_rev]; omega

private lemma fin_rev_succ {m : ℕ} (k : Fin m) :
    (Fin.succ k).rev = Fin.castSucc (Fin.rev k) := by ext; simp [Fin.val_rev]

/-- Every nilpotent weighted shift `finOddShiftOp α` on `EuclideanSpace ℂ (Fin (2 * n + 1))`
is $2$-`revConj`-normal for all `α : Fin (2 * n) → ℂ`. -/
theorem isTwoCNormalWith_revConj_finOddShiftOp {n : ℕ} (α : Fin (2 * n) → ℂ) :
    IsTwoCNormalWith (revConj (2 * n + 1)) (finOddShiftOp α) := by
  rw [isTwoCNormalWith_iff_adjoint_apply (isConjugation_revConj (2 * n + 1))]
  intro x
  refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
  cases i using Fin.lastCases with
  | last => simp
  | cast k =>
    simp only [revConj_apply, adjoint_finOddShiftOp_apply_castSucc, fin_rev_castSucc,
      finOddShiftOp_apply_succ, fin_rev_succ, map_mul, Complex.conj_conj, Fin.rev_rev]
    ring

end FinOddShift

section TridiagBisym

/-- Symmetric tridiagonal weight vector of length `2 * k` built from `α : Fin k → ℂ`:
`(α 0, ..., α (k - 1), α (k - 1), ..., α 0)`. -/
def tridiagBisymWeight {k : ℕ} (α : Fin k → ℂ) (j : Fin (2 * k)) : ℂ :=
  if h : j.val < k then α ⟨j.val, h⟩ else α ⟨2 * k - 1 - j.val, by omega⟩

/-- `tridiagBisymWeight α` is invariant under index reversal `Fin.rev`. -/
@[simp]
theorem tridiagBisymWeight_rev {k : ℕ} (α : Fin k → ℂ) (j : Fin (2 * k)) :
    tridiagBisymWeight α j.rev = tridiagBisymWeight α j := by
  simp only [tridiagBisymWeight, Fin.val_rev]
  split_ifs with h1 h2 h2 <;> first | omega | (congr 1; ext; dsimp only; omega)

/-- Hermitian tridiagonal bisymmetric $(2k+1) \times (2k+1)$ matrix operator on
`EuclideanSpace ℂ (Fin (2 * k + 1))`. -/
def tridiagBisymOp {k : ℕ} (α : Fin k → ℂ) :
    EuclideanSpace ℂ (Fin (2 * k + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * k + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun i ↦
        (if h1 : 0 < i.val then
          tridiagBisymWeight α ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩
        else 0) +
        (if h2 : i.val < 2 * k then
          starRingEnd ℂ (tridiagBisymWeight α ⟨i.val, h2⟩) * x ⟨i.val + 1, by omega⟩
        else 0)
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

/-- Coordinate evaluation of `tridiagBisymOp α`. -/
theorem tridiagBisymOp_apply {k : ℕ} (α : Fin k → ℂ)
    (x : EuclideanSpace ℂ (Fin (2 * k + 1))) (i : Fin (2 * k + 1)) :
    tridiagBisymOp α x i =
      (if h1 : 0 < i.val then
        tridiagBisymWeight α ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩
      else 0) +
      (if h2 : i.val < 2 * k then
        starRingEnd ℂ (tridiagBisymWeight α ⟨i.val, h2⟩) * x ⟨i.val + 1, by omega⟩
      else 0) := by rfl

private lemma tridiagBisymOp_apply_succ_sub {k : ℕ} (α : Fin k → ℂ)
    (x : EuclideanSpace ℂ (Fin (2 * k + 1))) (j : Fin (2 * k)) :
    (if h1 : 0 < (Fin.succ j).val then
      tridiagBisymWeight α ⟨(Fin.succ j).val - 1, by omega⟩ * x ⟨(Fin.succ j).val - 1, by omega⟩
    else 0) = tridiagBisymWeight α j * x j.castSucc := by
  split_ifs with h <;> first | rfl | exact absurd (Nat.succ_pos j.val) h

private lemma tridiagBisymOp_apply_castSucc_sup {k : ℕ} (α : Fin k → ℂ)
    (x : EuclideanSpace ℂ (Fin (2 * k + 1))) (j : Fin (2 * k)) :
    (if h2 : (Fin.castSucc j).val < 2 * k then
      starRingEnd ℂ (tridiagBisymWeight α ⟨(Fin.castSucc j).val, h2⟩) *
        x ⟨(Fin.castSucc j).val + 1, by omega⟩
    else 0) = starRingEnd ℂ (tridiagBisymWeight α j) * x j.succ := by
  split_ifs with h <;> first | rfl | exact absurd j.isLt h

/-- `tridiagBisymOp α` is self-adjoint. -/
theorem isSelfAdjoint_tridiagBisymOp {k : ℕ} (α : Fin k → ℂ) :
    IsSelfAdjoint (tridiagBisymOp α) := by
  have inner_eval (z w : EuclideanSpace ℂ (Fin (2 * k + 1))) :
      ⟪tridiagBisymOp α z, w⟫_ℂ =
        (∑ j : Fin (2 * k),
          w j.succ * starRingEnd ℂ (tridiagBisymWeight α j * z j.castSucc)) +
        (∑ j : Fin (2 * k),
          w j.castSucc * (tridiagBisymWeight α j * starRingEnd ℂ (z j.succ))) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    have hs : ∑ i : Fin (2 * k + 1), w i * starRingEnd ℂ (tridiagBisymOp α z i) =
        (∑ i : Fin (2 * k + 1), w i * starRingEnd ℂ (if h1 : 0 < i.val then
          tridiagBisymWeight α ⟨i.val - 1, by omega⟩ * z ⟨i.val - 1, by omega⟩ else 0)) +
        (∑ i : Fin (2 * k + 1), w i * starRingEnd ℂ (if h2 : i.val < 2 * k then
          starRingEnd ℂ (tridiagBisymWeight α ⟨i.val, h2⟩) * z ⟨i.val + 1, by omega⟩
          else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [tridiagBisymOp_apply, map_add, mul_add]
    rw [hs]; congr 1
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, map_zero, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [tridiagBisymOp_apply_succ_sub]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, map_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tridiagBisymOp_apply_castSucc_sup, map_mul, Complex.conj_conj]
  rw [isSelfAdjoint_iff, star_eq_adjoint]
  refine ((eq_adjoint_iff (tridiagBisymOp α) (tridiagBisymOp α)).2 fun x y ↦ ?_).symm
  rw [inner_eval x y, ← inner_conj_symm x (tridiagBisymOp α y), inner_eval y x,
    map_add, map_sum, map_sum, add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
    simp only [map_mul, Complex.conj_conj] <;> ring

/-- Consequently `tridiagBisymOp α` is $2$-normal. -/
theorem isTwoNormal_tridiagBisymOp {k : ℕ} (α : Fin k → ℂ) : IsTwoNormal (tridiagBisymOp α) :=
  PaperLib.IsStarNormal.isTwoNormal (isSelfAdjoint_tridiagBisymOp α).isStarNormal

/-- `tridiagBisymOp α` commutes with `revConj (2 * k + 1)`: `conjOp (revConj (2 * k + 1)) S = S`. -/
theorem conjOp_revConj_tridiagBisymOp {k : ℕ} (α : Fin k → ℂ) :
    conjOp (revConj (2 * k + 1)) (tridiagBisymOp α) = tridiagBisymOp α := by
  ext x i
  simp only [conjOp_apply, revConj_apply, tridiagBisymOp_apply, map_add]
  have h1 : starRingEnd ℂ (if h1 : 0 < i.rev.val then
      tridiagBisymWeight α ⟨i.rev.val - 1, by omega⟩ *
        starRingEnd ℂ (x (⟨i.rev.val - 1, by omega⟩ : Fin (2 * k + 1)).rev) else 0) =
      if h2 : i.val < 2 * k then
        starRingEnd ℂ (tridiagBisymWeight α ⟨i.val, h2⟩) * x ⟨i.val + 1, by omega⟩ else 0 := by
    have hiff : 0 < i.rev.val ↔ i.val < 2 * k := by simp [Fin.val_rev]
    split_ifs with ha hb hb
    · have hidx : (⟨i.rev.val - 1, by omega⟩ : Fin (2 * k)) =
          (⟨i.val, hb⟩ : Fin (2 * k)).rev := by ext; simp [Fin.val_rev]; omega
      have hxidx : (⟨i.rev.val - 1, by omega⟩ : Fin (2 * k + 1)).rev =
          ⟨i.val + 1, by omega⟩ := by ext; simp [Fin.val_rev]; omega
      rw [hidx, hxidx, tridiagBisymWeight_rev, map_mul, Complex.conj_conj]
    · exact absurd (hiff.mp ha) hb
    · exact absurd (hiff.mpr hb) ha
    · simp
  have h2 : starRingEnd ℂ (if h2 : i.rev.val < 2 * k then
      starRingEnd ℂ (tridiagBisymWeight α ⟨i.rev.val, h2⟩) *
        starRingEnd ℂ (x (⟨i.rev.val + 1, by omega⟩ : Fin (2 * k + 1)).rev) else 0) =
      if h1 : 0 < i.val then
        tridiagBisymWeight α ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0 := by
    have hiff : i.rev.val < 2 * k ↔ 0 < i.val := by simp [Fin.val_rev]; omega
    split_ifs with ha hb hb
    · have hidx : (⟨i.rev.val, ha⟩ : Fin (2 * k)) =
          (⟨i.val - 1, by omega⟩ : Fin (2 * k)).rev := by ext; simp [Fin.val_rev]; omega
      have hxidx : (⟨i.rev.val + 1, by omega⟩ : Fin (2 * k + 1)).rev =
          ⟨i.val - 1, by omega⟩ := by ext; simp [Fin.val_rev]; omega
      rw [hidx, hxidx, tridiagBisymWeight_rev, map_mul, Complex.conj_conj, Complex.conj_conj]
    · exact absurd (hiff.mp ha) hb
    · exact absurd (hiff.mpr hb) ha
    · simp
  rw [h1, h2, add_comm]

/-- Every Hermitian tridiagonal bisymmetric matrix `tridiagBisymOp α` is $2$-`revConj`-normal. -/
theorem isTwoCNormalWith_revConj_tridiagBisymOp {k : ℕ} (α : Fin k → ℂ) :
    IsTwoCNormalWith (revConj (2 * k + 1)) (tridiagBisymOp α) :=
  (isTwoCNormalWith_iff_isTwoNormal_of_conjOp_eq (isConjugation_revConj (2 * k + 1))
    (conjOp_revConj_tridiagBisymOp α)).mpr (isTwoNormal_tridiagBisymOp α)

end TridiagBisym

end Papers.arxiv_2510_06883
