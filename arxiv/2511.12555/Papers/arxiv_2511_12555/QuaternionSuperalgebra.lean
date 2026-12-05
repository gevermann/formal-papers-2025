module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Oubba, "Local superderivation and
   super-biderivation on generalized quaternion algebra", arXiv:2511.12555,
   https://arxiv.org/abs/2511.12555v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_12555/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Generalized Quaternion Superalgebra Carrier and Superderivations

This module sets up the canonical $\mathbb{Z}_2$-graded generalized quaternion algebra
$\mathcal{H}^{a,b}$ over a commutative ring $R$ with units $a, b \in R^\times$ and
$2 \in R^\times$, realized directly on Mathlib's `QuaternionAlgebra R (-a) 0 (-b)` and
PaperLib's `Superalgebra` and `LieSuperalgebra` infrastructure.

## Main declarations

- `GenQuat`: abbreviation for `QuaternionAlgebra R (-(a : R)) 0 (-(b : R))`.
- `qi`, `qj`, `qk`: the standard quaternion generators $i, j, k \in \mathcal{H}^{a,b}$ and their
  multiplication table.
- `quatGrading`, `instGradedAlgebraQuatGrading`, `quatLieSuperalgebra`: the canonical
  $\mathbb{Z}_2$-grading $\mathcal{H}^{a,b} = (R \oplus R i) \oplus (R j \oplus R k)$ and
  induced Lie superalgebra structure.
- `jordanSuperproduct`: the bilinear Jordan superproduct $x \circ_s y$ when `Invertible (2 : R)`.
- `totalSuperderivationSubmodule`, `totalInnerSuperderivationSubmodule`,
  `outerSuperderivationSubmodule`: the $R$-submodules of superderivations $\mathrm{Der}_s$, inner
  superderivations $\mathrm{Inn}_s$, and the outer superderivation quotient $\mathrm{Out}_s$.
- `toQuatMatrix`, `ofQuatMatrix`: the $4 \times 4$ matrix representation of $R$-linear
  endomorphisms of $\mathcal{H}^{a,b}$ in the ordered basis $\{1, i, j, k\}$.

## Source correspondence

- `main.tex` (Section 2, lines 234–273): definition of
  $\mathcal{H}^{a,b}$, its $\mathbb{Z}_2$-grading, Lie and Jordan superproducts,
  $\mathrm{Der}_s(\mathcal{H}^{a,b})$, $\mathrm{Inn}_s(\mathcal{H}^{a,b})$,
  $\mathrm{Out}_s(\mathcal{H}^{a,b})$, and coordinate/matrix representations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12555

open Superalgebra Matrix

/-! ### Generalized quaternion algebra carrier and basis -/

/-- The generalized quaternion algebra $\mathcal{H}^{a,b}$ over a commutative ring `R` with
unit parameters `a, b : Rˣ`, realized as `QuaternionAlgebra R (-a) 0 (-b)` so that
$i^2 = -a$, $j^2 = -b$, and $ij = -ji = k$. -/
abbrev GenQuat (R : Type*) [CommRing R] (a b : Rˣ) : Type _ :=
  QuaternionAlgebra R (-(a : R)) 0 (-(b : R))

section GenQuatBasis

/-- The first imaginary generator $i = \langle 0, 1, 0, 0 \rangle \in \mathcal{H}^{a,b}$. -/
def qi (R : Type*) [CommRing R] (a b : Rˣ) : GenQuat R a b := ⟨0, 1, 0, 0⟩

/-- The second imaginary generator $j = \langle 0, 0, 1, 0 \rangle \in \mathcal{H}^{a,b}$. -/
def qj (R : Type*) [CommRing R] (a b : Rˣ) : GenQuat R a b := ⟨0, 0, 1, 0⟩

/-- The third imaginary generator $k = \langle 0, 0, 0, 1 \rangle \in \mathcal{H}^{a,b}$. -/
def qk (R : Type*) [CommRing R] (a b : Rˣ) : GenQuat R a b := ⟨0, 0, 0, 1⟩

/-- The ordered basis $\{1, i, j, k\}$ of $\mathcal{H}^{a,b}$ indexed by `Fin 4`. -/
noncomputable def quatBasis (R : Type*) [CommRing R] (a b : Rˣ) :
    Module.Basis (Fin 4) R (GenQuat R a b) :=
  QuaternionAlgebra.basisOneIJK (-(a : R)) 0 (-(b : R))

/-- Coordinate vector $\overline{x} = (x_1, x_2, x_3, x_4)^T$ and reconstruction $\widehat{v}$. -/
def coordEquiv (R : Type*) [CommRing R] (a b : Rˣ) : GenQuat R a b ≃ₗ[R] (Fin 4 → R) :=
  QuaternionAlgebra.linearEquivTuple (-(a : R)) 0 (-(b : R))

variable {R : Type*} [CommRing R] {a b : Rˣ}

@[simp, grind =] theorem re_qi : (qi R a b).re = 0 := by rfl
@[simp, grind =] theorem imI_qi : (qi R a b).imI = 1 := by rfl
@[simp, grind =] theorem imJ_qi : (qi R a b).imJ = 0 := by rfl
@[simp, grind =] theorem imK_qi : (qi R a b).imK = 0 := by rfl

@[simp, grind =] theorem re_qj : (qj R a b).re = 0 := by rfl
@[simp, grind =] theorem imI_qj : (qj R a b).imI = 0 := by rfl
@[simp, grind =] theorem imJ_qj : (qj R a b).imJ = 1 := by rfl
@[simp, grind =] theorem imK_qj : (qj R a b).imK = 0 := by rfl

@[simp, grind =] theorem re_qk : (qk R a b).re = 0 := by rfl
@[simp, grind =] theorem imI_qk : (qk R a b).imI = 0 := by rfl
@[simp, grind =] theorem imJ_qk : (qk R a b).imJ = 0 := by rfl
@[simp, grind =] theorem imK_qk : (qk R a b).imK = 1 := by rfl

/-- Decomposition of any element $x \in \mathcal{H}^{a,b}$ in the basis $\{1, i, j, k\}$. -/
theorem genQuat_eq_sum (x : GenQuat R a b) :
    x = x.re • (1 : GenQuat R a b) + x.imI • qi R a b + x.imJ • qj R a b + x.imK • qk R a b := by
  ext <;> simp [qi, qj, qk]

/-- Fundamental relation $i^2 = -a \cdot 1$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qi_mul_qi : qi R a b * qi R a b = (-(a : R)) • (1 : GenQuat R a b) := by
  ext <;> simp [qi]

/-- Fundamental relation $j^2 = -b \cdot 1$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qj_mul_qj : qj R a b * qj R a b = (-(b : R)) • (1 : GenQuat R a b) := by
  ext <;> simp [qj]

/-- Fundamental relation $k^2 = -ab \cdot 1$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qk_mul_qk :
    qk R a b * qk R a b = (-((a : R) * (b : R))) • (1 : GenQuat R a b) := by
  ext <;> simp [qk]

/-- Fundamental relation $ij = k$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qi_mul_qj : qi R a b * qj R a b = qk R a b := by
  ext <;> simp [qi, qj, qk]

/-- Fundamental relation $ji = -k$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qj_mul_qi : qj R a b * qi R a b = -qk R a b := by
  ext <;> simp [qi, qj, qk]

/-- Fundamental relation $jk = b \cdot i$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qj_mul_qk : qj R a b * qk R a b = (b : R) • qi R a b := by
  ext <;> simp [qi, qj, qk]

/-- Fundamental relation $kj = -b \cdot i$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qk_mul_qj : qk R a b * qj R a b = (-(b : R)) • qi R a b := by
  ext <;> simp [qi, qj, qk]

/-- Fundamental relation $ki = a \cdot j$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qk_mul_qi : qk R a b * qi R a b = (a : R) • qj R a b := by
  ext <;> simp [qi, qj, qk]

/-- Fundamental relation $ik = -a \cdot j$ in $\mathcal{H}^{a,b}$. -/
@[simp, grind =] theorem qi_mul_qk : qi R a b * qk R a b = (-(a : R)) • qj R a b := by
  ext <;> simp [qi, qj, qk]

@[simp, grind =] theorem quatBasis_zero : quatBasis R a b 0 = 1 := by
  ext <;> simp [quatBasis, QuaternionAlgebra.basisOneIJK]

@[simp, grind =] theorem quatBasis_one : quatBasis R a b 1 = qi R a b := by
  ext <;> simp [quatBasis, QuaternionAlgebra.basisOneIJK, qi]

@[simp, grind =] theorem quatBasis_two : quatBasis R a b 2 = qj R a b := by
  ext <;> simp [quatBasis, QuaternionAlgebra.basisOneIJK, qj]

@[simp, grind =] theorem quatBasis_three : quatBasis R a b 3 = qk R a b := by
  ext <;> simp [quatBasis, QuaternionAlgebra.basisOneIJK, qk]

@[simp, grind =] theorem coordEquiv_apply (x : GenQuat R a b) :
    coordEquiv R a b x = ![x.re, x.imI, x.imJ, x.imK] := by rfl

@[simp, grind =] theorem coordEquiv_symm_apply (v : Fin 4 → R) :
    (coordEquiv R a b).symm v = ⟨v 0, v 1, v 2, v 3⟩ := by rfl

end GenQuatBasis

/-! ### Canonical $\mathbb{Z}_2$-grading and Lie superalgebra structure -/

section Grading

variable (R : Type*) [CommRing R] (a b : Rˣ)

/-- Linear equivalence $\mathcal{H}^{a,b} \simeq_R (R \times R) \times (R \times R)$ splitting
even coordinates `(re, imI)` from odd coordinates `(imJ, imK)`. -/
def evenOddSplitEquiv : GenQuat R a b ≃ₗ[R] (R × R) × (R × R) where
  toFun x := ((x.re, x.imI), (x.imJ, x.imK))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem evenOddSplitEquiv_apply (x : GenQuat R a b) :
    evenOddSplitEquiv R a b x = ((x.re, x.imI), (x.imJ, x.imK)) := by rfl

@[simp, grind =] theorem evenOddSplitEquiv_symm_apply (p : (R × R) × (R × R)) :
    (evenOddSplitEquiv R a b).symm p = ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ := by rfl

/-- The canonical $\mathbb{Z}_2$-grading on $\mathcal{H}^{a,b}$ with even submodule
$\mathcal{A}_0 = R \oplus R i$ (`imJ = 0 ∧ imK = 0`) and odd submodule
$\mathcal{A}_1 = R j \oplus R k$ (`re = 0 ∧ imI = 0`). -/
abbrev quatGrading : ZMod 2 → Submodule R (GenQuat R a b) :=
  comapGrading (prodGrading R (R × R) (R × R)) (evenOddSplitEquiv R a b)

/-- Definitional unfolding of `quatGrading R a b`. -/
theorem quatGrading_def (i : ZMod 2) :
    quatGrading R a b i =
      comapGrading (prodGrading R (R × R) (R × R)) (evenOddSplitEquiv R a b) i := by rfl

/-- Membership in the even piece $\mathcal{A}_0$ is equivalent to `x.imJ = 0 ∧ x.imK = 0`. -/
@[grind =] theorem mem_quatGrading_zero_iff {x : GenQuat R a b} :
    x ∈ quatGrading R a b 0 ↔ x.imJ = 0 ∧ x.imK = 0 := by
  simp [quatGrading, evenOddSplitEquiv, Prod.ext_iff]

/-- Membership in the odd piece $\mathcal{A}_1$ is equivalent to `x.re = 0 ∧ x.imI = 0`. -/
@[grind =] theorem mem_quatGrading_one_iff {x : GenQuat R a b} :
    x ∈ quatGrading R a b 1 ↔ x.re = 0 ∧ x.imI = 0 := by
  simp [quatGrading, evenOddSplitEquiv, Prod.ext_iff]

/-- Computable internal $\mathbb{Z}_2$-direct-sum decomposition of $\mathcal{H}^{a,b}$. -/
instance instDecompositionQuatGrading : DirectSum.Decomposition (quatGrading R a b) :=
  instDecompositionComapGrading (prodGrading R (R × R) (R × R)) (evenOddSplitEquiv R a b)

/-- Even homogeneous projection on $\mathcal{H}^{a,b}$ is `⟨x.re, x.imI, 0, 0⟩`. -/
@[grind =] theorem proj_quatGrading_zero (x : GenQuat R a b) :
    proj (quatGrading R a b) 0 x = ⟨x.re, x.imI, 0, 0⟩ := by
  rw [proj_comapGrading_apply]
  simp

/-- Odd homogeneous projection on $\mathcal{H}^{a,b}$ is `⟨0, 0, x.imJ, x.imK⟩`. -/
@[grind =] theorem proj_quatGrading_one (x : GenQuat R a b) :
    proj (quatGrading R a b) 1 x = ⟨0, 0, x.imJ, x.imK⟩ := by
  rw [proj_comapGrading_apply]
  simp

/-- Associative $\mathbb{Z}_2$-graded algebra (`Superalgebra`) instance on $\mathcal{H}^{a,b}$. -/
instance instGradedAlgebraQuatGrading : GradedAlgebra (quatGrading R a b) where
  one_mem := by simp
  mul_mem {i j x y} hx hy := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all

/-- Canonical Lie superalgebra structure on $\mathcal{H}^{a,b}$ induced by the Lie superbracket
$[x, y]_s = xy - (-1)^{|x||y|} yx$. -/
@[instance_reducible] def quatLieSuperalgebra : LieSuperalgebra R (quatGrading R a b) :=
  LieSuperalgebra.ofGradedAlgebra (quatGrading R a b)

/-- Explicit coordinate formula for the Lie superbracket $[x, y]_s$ on $\mathcal{H}^{a,b}$:
$[x, y]_s = -2b(x_3 y_3 + a x_4 y_4) + 2a(x_4 y_2 - x_2 y_4)j + 2(x_2 y_3 - x_3 y_2)k$. -/
theorem quatLieSuperalgebra_bracket_apply (x y : GenQuat R a b) :
    (quatLieSuperalgebra R a b).bracket x y =
      ⟨-(2 : R) * (b : R) * (x.imJ * y.imJ + (a : R) * x.imK * y.imK),
        0,
        (2 : R) * (a : R) * (x.imK * y.imI - x.imI * y.imK),
        (2 : R) * (x.imI * y.imJ - x.imJ * y.imI)⟩ := by
  have hbr : (quatLieSuperalgebra R a b).bracket x y =
      supercommutator 0 0 (proj (quatGrading R a b) 0 x) (proj (quatGrading R a b) 0 y) +
      supercommutator 0 1 (proj (quatGrading R a b) 0 x) (proj (quatGrading R a b) 1 y) +
      supercommutator 1 0 (proj (quatGrading R a b) 1 x) (proj (quatGrading R a b) 0 y) +
      supercommutator 1 1 (proj (quatGrading R a b) 1 x) (proj (quatGrading R a b) 1 y) := rfl
  rw [hbr]
  ext <;> simp [supercommutator] <;> ring

private def jordanTerm {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [Invertible (2 : R)]
    (i j : ZMod 2) (x y : A) : A :=
  (⅟(2 : R)) • (proj 𝒜 i x * proj 𝒜 j y + koszulSign i j • (proj 𝒜 j y * proj 𝒜 i x))

private lemma jordanTerm_add_left {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [Invertible (2 : R)]
    (i j : ZMod 2) (x₁ x₂ y : A) :
    jordanTerm R 𝒜 i j (x₁ + x₂) y = jordanTerm R 𝒜 i j x₁ y + jordanTerm R 𝒜 i j x₂ y := by
  simp only [jordanTerm, map_add, add_mul, mul_add, smul_add]
  abel

private lemma jordanTerm_smul_left {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [Invertible (2 : R)]
    (i j : ZMod 2) (r : R) (x y : A) :
    jordanTerm R 𝒜 i j (r • x) y = r • jordanTerm R 𝒜 i j x y := by
  have hcomm : Commute (⅟(2 : R)) r := Commute.all _ _
  simp only [jordanTerm, map_smul, smul_mul_assoc, mul_smul_comm, smul_add]
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, smul_smul, hcomm.eq]

private lemma jordanTerm_add_right {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [Invertible (2 : R)]
    (i j : ZMod 2) (x y₁ y₂ : A) :
    jordanTerm R 𝒜 i j x (y₁ + y₂) = jordanTerm R 𝒜 i j x y₁ + jordanTerm R 𝒜 i j x y₂ := by
  simp only [jordanTerm, map_add, mul_add, add_mul, smul_add]
  abel

private lemma jordanTerm_smul_right {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [Invertible (2 : R)]
    (i j : ZMod 2) (r : R) (x y : A) :
    jordanTerm R 𝒜 i j x (r • y) = r • jordanTerm R 𝒜 i j x y := by
  have hcomm : Commute (⅟(2 : R)) r := Commute.all _ _
  simp only [jordanTerm, map_smul, mul_smul_comm, smul_mul_assoc, smul_add]
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, smul_smul, hcomm.eq]

/-- Bilinear Jordan superproduct $x \circ_s y = \frac{1}{2}(xy + (-1)^{|x||y|} yx)$ on a
$\mathbb{Z}_2$-graded $R$-algebra when `2` is invertible in `R`. -/
def jordanSuperproduct {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [Invertible (2 : R)] :
    A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun x y ↦
      jordanTerm R 𝒜 0 0 x y + jordanTerm R 𝒜 0 1 x y +
      jordanTerm R 𝒜 1 0 x y + jordanTerm R 𝒜 1 1 x y)
    (fun x₁ x₂ y ↦ by simp only [jordanTerm_add_left]; abel)
    (fun r x y ↦ by simp only [jordanTerm_smul_left, smul_add])
    (fun x y₁ y₂ ↦ by simp only [jordanTerm_add_right]; abel)
    (fun r x y ↦ by simp only [jordanTerm_smul_right, smul_add])

/-- On homogeneous elements $x \in \mathcal{A}_i$ and $y \in \mathcal{A}_j$, the Jordan
superproduct evaluates to $\frac{1}{2}(xy + (-1)^{ij} yx)$. -/
theorem jordanSuperproduct_apply_of_mem {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [Invertible (2 : R)]
    {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    jordanSuperproduct R 𝒜 x y = ((⅟(2 : R)) • (x * y + koszulSign i j • (y * x)) : A) := by
  have hx' : proj 𝒜 (i + 1) x = 0 :=
    proj_of_mem_ne 𝒜 hx (by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide)
  have hy' : proj 𝒜 (j + 1) y = 0 :=
    proj_of_mem_ne 𝒜 hy (by rcases eq_zero_or_eq_one j with rfl | rfl <;> decide)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  change jordanTerm R 𝒜 0 0 x y + jordanTerm R 𝒜 0 1 x y +
    jordanTerm R 𝒜 1 0 x y + jordanTerm R 𝒜 1 1 x y = _
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all [jordanTerm, proj_of_mem_same 𝒜 hx, proj_of_mem_same 𝒜 hy]

end Grading

/-! ### Total, inner, and outer superderivations -/

section SuperderivationsSubmodules

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A)

/-- The $R$-submodule $\mathrm{Der}_s(\mathcal{A}) = \mathrm{Der}_0(\mathcal{A}) \sqcup
\mathrm{Der}_1(\mathcal{A})$ of all superderivations of $\mathcal{A}$. -/
def totalSuperderivationSubmodule : Submodule R (A →ₗ[R] A) :=
  superderivationSubmodule 𝒜 0 ⊔ superderivationSubmodule 𝒜 1

/-- Definitional unfolding of `totalSuperderivationSubmodule 𝒜`. -/
theorem totalSuperderivationSubmodule_def :
    totalSuperderivationSubmodule 𝒜 =
      superderivationSubmodule 𝒜 0 ⊔ superderivationSubmodule 𝒜 1 := by rfl

/-- The even and odd superderivation submodules intersect trivially. -/
theorem disjoint_superderivationSubmodule_zero_one [DirectSum.Decomposition 𝒜] :
    Disjoint (superderivationSubmodule 𝒜 0) (superderivationSubmodule 𝒜 1) := by
  rw [Submodule.disjoint_def]
  intro D h0 h1
  refine linearMap_ext_of_mem 𝒜 fun i x hx ↦ eq_zero_of_mem_of_mem_add_one 𝒜 ?_ (h1.map_mem hx)
  simpa only [add_zero] using h0.map_mem hx

/-- Characterization of membership in $\mathrm{Der}_s(\mathcal{A})$. -/
theorem mem_totalSuperderivationSubmodule_iff {D : A →ₗ[R] A} :
    D ∈ totalSuperderivationSubmodule 𝒜 ↔
      ∃ D₀ D₁, IsSuperderivation 𝒜 0 D₀ ∧ IsSuperderivation 𝒜 1 D₁ ∧ D = D₀ + D₁ := by
  rw [totalSuperderivationSubmodule_def, Submodule.mem_sup]
  exact ⟨fun ⟨D₀, h₀, D₁, h₁, hsum⟩ ↦ ⟨D₀, D₁, h₀, h₁, hsum.symm⟩,
    fun ⟨D₀, D₁, h₀, h₁, hsum⟩ ↦ ⟨D₀, h₀, D₁, h₁, hsum.symm⟩⟩

/-- Total inner superderivation $I_x(y) = [x, y]_s$ attached to any element $x \in \mathcal{A}$. -/
def totalInnerSuperderivation [DirectSum.Decomposition 𝒜] (x : A) : A →ₗ[R] A :=
  innerSuperderivation 𝒜 0 (proj 𝒜 0 x) + innerSuperderivation 𝒜 1 (proj 𝒜 1 x)

/-- Definitional unfolding of `totalInnerSuperderivation 𝒜 x`. -/
theorem totalInnerSuperderivation_def [DirectSum.Decomposition 𝒜] (x : A) :
    totalInnerSuperderivation 𝒜 x =
      innerSuperderivation 𝒜 0 (proj 𝒜 0 x) + innerSuperderivation 𝒜 1 (proj 𝒜 1 x) := by rfl

/-- For every $x \in \mathcal{A}$, `totalInnerSuperderivation 𝒜 x` coincides with
`(LieSuperalgebra.ofGradedAlgebra 𝒜).bracket x`. -/
theorem totalInnerSuperderivation_eq_bracket [GradedAlgebra 𝒜] (x : A) :
    totalInnerSuperderivation 𝒜 x = (LieSuperalgebra.ofGradedAlgebra 𝒜).bracket x := by
  refine linearMap_ext_of_mem 𝒜 fun j y hy ↦ ?_
  rw [totalInnerSuperderivation_def, LinearMap.add_apply,
    innerSuperderivation_apply_of_mem 𝒜 0 (proj 𝒜 0 x) hy,
    innerSuperderivation_apply_of_mem 𝒜 1 (proj 𝒜 1 x) hy]
  change _ =
    supercommutator 0 0 (proj 𝒜 0 x) (proj 𝒜 0 y) +
    supercommutator 0 1 (proj 𝒜 0 x) (proj 𝒜 1 y) +
    supercommutator 1 0 (proj 𝒜 1 x) (proj 𝒜 0 y) +
    supercommutator 1 1 (proj 𝒜 1 x) (proj 𝒜 1 y)
  have hy' : proj 𝒜 (j + 1) y = 0 :=
    proj_of_mem_ne 𝒜 hy (by rcases eq_zero_or_eq_one j with rfl | rfl <;> decide)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all [proj_of_mem_same 𝒜 hy]

/-- Every total inner superderivation lies in $\mathrm{Der}_s(\mathcal{A})$. -/
theorem totalInnerSuperderivation_mem [GradedAlgebra 𝒜] (x : A) :
    totalInnerSuperderivation 𝒜 x ∈ totalSuperderivationSubmodule 𝒜 :=
  Submodule.add_mem_sup
    (isSuperderivation_innerSuperderivation (proj_mem 𝒜 0 x))
    (isSuperderivation_innerSuperderivation (proj_mem 𝒜 1 x))

/-- The $R$-submodule $\mathrm{Inn}_s(\mathcal{A})$ of inner superderivations inside
$\mathrm{Der}_s(\mathcal{A})$. -/
def totalInnerSuperderivationSubmodule [GradedAlgebra 𝒜] :
    Submodule R ↥(totalSuperderivationSubmodule 𝒜) where
  carrier := {D | ∃ x : A, totalInnerSuperderivation 𝒜 x = (D : A →ₗ[R] A)}
  zero_mem' := ⟨0, by simp [totalInnerSuperderivation]⟩
  add_mem' := by
    rintro _ _ ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    simp [totalInnerSuperderivation, innerSuperderivation_add, ← hx, ← hy, add_add_add_comm]
  smul_mem' := by
    rintro r _ ⟨x, hx⟩
    refine ⟨r • x, ?_⟩
    simp [totalInnerSuperderivation, innerSuperderivation_smul, ← hx, smul_add]

/-- Membership in $\mathrm{Inn}_s(\mathcal{A})$ is equivalent to being
`totalInnerSuperderivation 𝒜 x` for some $x \in \mathcal{A}$. -/
@[simp, grind =] theorem mem_totalInnerSuperderivationSubmodule_iff [GradedAlgebra 𝒜]
    {D : ↥(totalSuperderivationSubmodule 𝒜)} :
    D ∈ totalInnerSuperderivationSubmodule 𝒜 ↔
      ∃ x : A, totalInnerSuperderivation 𝒜 x = (D : A →ₗ[R] A) := Iff.rfl

/-- The quotient $R$-module $\mathrm{Out}_s(\mathcal{A}) =
\mathrm{Der}_s(\mathcal{A}) / \mathrm{Inn}_s(\mathcal{A})$ of outer superderivations. -/
abbrev OuterSuperderivation [GradedAlgebra 𝒜] : Type _ :=
  ↥(totalSuperderivationSubmodule 𝒜) ⧸ totalInnerSuperderivationSubmodule 𝒜

end SuperderivationsSubmodules

/-! ### Matrix representation of linear endomorphisms of $\mathcal{H}^{a,b}$ -/

section MatrixRep

variable (R : Type*) [CommRing R] (a b : Rˣ)

/-- Matrix representation of a linear endomorphism $f : \mathcal{H}^{a,b} \to_R \mathcal{H}^{a,b}$
in the ordered basis $\{1, i, j, k\}$. -/
noncomputable def toQuatMatrix :
    (GenQuat R a b →ₗ[R] GenQuat R a b) ≃ₗ[R] Matrix (Fin 4) (Fin 4) R :=
  LinearMap.toMatrix (quatBasis R a b) (quatBasis R a b)

/-- Matrix action on the coordinate vector $\overline{x}$ coincides with $\overline{f(x)}$. -/
theorem toQuatMatrix_mulVec (f : GenQuat R a b →ₗ[R] GenQuat R a b) (x : GenQuat R a b) :
    toQuatMatrix R a b f *ᵥ coordEquiv R a b x = coordEquiv R a b (f x) := by
  have h1 : (quatBasis R a b).repr x = coordEquiv R a b x := rfl
  have h2 : (quatBasis R a b).repr (f x) = coordEquiv R a b (f x) := rfl
  rw [← h1, ← h2]
  exact LinearMap.toMatrix_mulVec_repr (quatBasis R a b) (quatBasis R a b) f x

/-- Entry $(p, q)$ of `toQuatMatrix R a b f` is the $p$-th coordinate of `f (quatBasis R a b q)`. -/
theorem toQuatMatrix_apply (f : GenQuat R a b →ₗ[R] GenQuat R a b) (p q : Fin 4) :
    toQuatMatrix R a b f p q = coordEquiv R a b (f (quatBasis R a b q)) p :=
  LinearMap.toMatrix_apply (quatBasis R a b) (quatBasis R a b) f p q

end MatrixRep

end Papers.arxiv_2511_12555
