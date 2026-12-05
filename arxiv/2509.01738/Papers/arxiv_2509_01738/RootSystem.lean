module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "A Calogero Model with root
   string representatives of infinite order Coxeter orbits", arXiv:2509.01738,
   https://arxiv.org/abs/2509.01738, DOI: https://doi.org/10.1088/1742-6596/3152/1/012001.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.AffineWeyl.Cartan
public import Mathlib.GroupTheory.Coxeter.Basic

/-!
# Extended $\mathbf{A}_3^{(1)}$ Hyperbolic Root System and Lorentzian Weyl Group

Ambient $(4+2)$-dimensional Lorentzian bilinear form, simple roots $(\alpha_{-1}, \alpha_0,
\alpha_1, \alpha_2, \alpha_3)$ and affine null root, extended $5 \times 5$ hyperbolic and
$4 \times 4$ affine Cartan matrices bridged to `AffineWeyl.affineCartanA 3`, root lattice
parametrization and the norm-$2$ Diophantine quadratic form, Lorentzian Weyl reflections,
root-coordinate reflection formulas, affine and hyperbolic Weyl subgroups, invariance of the
Lorentzian form and real root sets, and Coxeter presentations via `CoxeterMatrix`.

## Main declarations

- `lorentzForm`, `lorentzForm_isSymm`,
  `lorentzForm_comm`, `lorentzForm_nondegenerate`,
  `exists_lorentzForm_self_pos`, `exists_lorentzForm_self_neg`:
  indefinite nondegenerate $(4+2)$ Lorentzian bilinear form on `Fin 6 → ℝ`.
- `simpleRoot`, `nullRoot`, `nullRoot_eq`,
  `lorentzForm_nullRoot_self`, `lorentzForm_nullRoot_right`,
  `lorentzForm_nullRoot_left`, `lorentzForm_simpleRoot_nullRoot`,
  `linearIndependent_simpleRoot`, `linearIndependent_int_simpleRoot`,
  `lorentzForm_simpleRoot_self`: simple roots, affine null root, and linear
  independence over `ℝ` and `ℤ`.
- `cartanExt`, `cartanAff`, `cartanExt_isSymm`,
  `cartanAff_eq_affineCartanA`, `lorentzForm_simpleRoot`,
  `cartanExt_eq_two_mul_lorentzForm_div`: extended and affine Cartan matrices and
  Gram-matrix realization.
- `rootCombReal`, `rootComb`, `rootVec`,
  `affRootVec`, `diophantineQuad`,
  `lorentzForm_rootVec_self`, `lorentzForm_rootVec_self_eq_two_iff`,
  `extRealRoots`, `affineRealRoots`: root lattice combinations,
  Diophantine norm identity, and real root sets.
- `weylRefl`, `lorentzForm_weylRefl`,
  `lorentzForm_weylRefl_left`, `weylRefl_zero_rootVec`,
  `weylRefl_one_rootVec`, `weylRefl_two_rootVec`,
  `weylRefl_three_rootVec`, `weylRefl_four_rootVec`: Lorentzian
  orthogonal Weyl reflections and root-coordinate transformations.
- `affineWeylSubgroup`, `hyperbolicWeylSubgroup`,
  `lorentzForm_apply_of_mem_hyperbolicWeylSubgroup`,
  `lorentzForm_apply_left_of_mem_hyperbolicWeylSubgroup`,
  `mem_extRealRoots_of_mem_hyperbolicWeylSubgroup`,
  `mem_affineRealRoots_of_mem_affineWeylSubgroup`,
  `apply_nullRoot_of_mem_affineWeylSubgroup`,
  `coxeterMatrixExt`, `coxeterMatrixAff`,
  `coxeterHomExt`, `coxeterHomAff`: Weyl subgroups, Lorentzian and
  real-root invariance, and Coxeter group homomorphisms onto both Weyl subgroups.

## Source correspondence

- `AffineWeyl.tex` (`arXiv:2509.01738`, formalized under
  standard Lean axioms), Section 2 (lines 54–121) and Section 3
  (lines 312–317): Cartan matrix $K$ (lines 78–86), $(4+2)$ Lorentzian inner product
  `\label{innprod}` (line 90), simple roots $\alpha_{-1}, \dots, \alpha_3$ (lines 94–98), generic
  root expansion `\label{alpha}` (line 102), Diophantine norm-$2$ equation `\label{Dio2}`
  (line 106), Weyl reflections (line 112) and root-coordinate rules `\label{Weylr12}`
  (lines 116–120), and Lorentzian orthogonality of Weyl reflections (line 316).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2509_01738

/-! ### Section 1: Ambient $(4+2)$ Lorentzian Bilinear Form -/

/-- The ambient $(4+2)$-dimensional Lorentzian bilinear form on `Fin 6 → ℝ` sending `(x, y)` to
`x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 - x 4 * y 5 - x 5 * y 4`. -/
def lorentzForm : LinearMap.BilinForm ℝ (Fin 6 → ℝ) :=
  LinearMap.BilinForm.linMulLin (LinearMap.proj 0) (LinearMap.proj 0) +
    LinearMap.BilinForm.linMulLin (LinearMap.proj 1) (LinearMap.proj 1) +
    LinearMap.BilinForm.linMulLin (LinearMap.proj 2) (LinearMap.proj 2) +
    LinearMap.BilinForm.linMulLin (LinearMap.proj 3) (LinearMap.proj 3) -
    LinearMap.BilinForm.linMulLin (LinearMap.proj 4) (LinearMap.proj 5) -
    LinearMap.BilinForm.linMulLin (LinearMap.proj 5) (LinearMap.proj 4)

/-- Definitional unfolding of `lorentzForm` in terms of coordinate projections. -/
theorem lorentzForm_def : lorentzForm =
    LinearMap.BilinForm.linMulLin (LinearMap.proj 0) (LinearMap.proj 0) +
      LinearMap.BilinForm.linMulLin (LinearMap.proj 1) (LinearMap.proj 1) +
      LinearMap.BilinForm.linMulLin (LinearMap.proj 2) (LinearMap.proj 2) +
      LinearMap.BilinForm.linMulLin (LinearMap.proj 3) (LinearMap.proj 3) -
      LinearMap.BilinForm.linMulLin (LinearMap.proj 4) (LinearMap.proj 5) -
      LinearMap.BilinForm.linMulLin (LinearMap.proj 5) (LinearMap.proj 4) := rfl

/-- Coordinate evaluation of `lorentzForm` on `x y : Fin 6 → ℝ`. -/
@[simp, grind =] theorem lorentzForm_apply (x y : Fin 6 → ℝ) : lorentzForm x y =
    x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 - x 4 * y 5 - x 5 * y 4 := rfl

/-- `lorentzForm` is a symmetric bilinear form. -/
theorem lorentzForm_isSymm : lorentzForm.IsSymm :=
  ⟨fun x y ↦ by simp only [lorentzForm_apply]; ring⟩

/-- Symmetry of `lorentzForm` on arbitrary vectors `x y : Fin 6 → ℝ`. -/
theorem lorentzForm_comm (x y : Fin 6 → ℝ) : lorentzForm x y = lorentzForm y x :=
  lorentzForm_isSymm.eq x y

/-- `lorentzForm` is nondegenerate (both left- and right-separating). -/
theorem lorentzForm_nondegenerate : lorentzForm.Nondegenerate := by
  have hleft : lorentzForm.SeparatingLeft := fun x hx ↦ by
    have h0 := hx ![1, 0, 0, 0, 0, 0]; have h1 := hx ![0, 1, 0, 0, 0, 0]
    have h2 := hx ![0, 0, 1, 0, 0, 0]; have h3 := hx ![0, 0, 0, 1, 0, 0]
    have h4 := hx ![0, 0, 0, 0, 0, 1]; have h5 := hx ![0, 0, 0, 0, 1, 0]
    simp only [lorentzForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 h3 h4 h5
    ext i; fin_cases i <;> simp <;> linarith
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (lorentzForm_comm y x).trans (hy x)⟩

/-- Positive-norm witness for the indefinite form `lorentzForm`. -/
theorem exists_lorentzForm_self_pos : ∃ x : Fin 6 → ℝ, 0 < lorentzForm x x :=
  ⟨![1, 0, 0, 0, 0, 0], by simp⟩

/-- Negative-norm witness for the indefinite form `lorentzForm`. -/
theorem exists_lorentzForm_self_neg : ∃ x : Fin 6 → ℝ, lorentzForm x x < 0 :=
  ⟨![0, 0, 0, 0, 1, 1], by simp⟩

/-! ### Section 2: Simple Roots, Null Root, and Linear Independence -/

/-- The five simple roots $(\alpha_{-1}, \alpha_0, \alpha_1, \alpha_2, \alpha_3)$ of the hyperbolic
extension of $\mathbf{A}_3^{(1)}$ in `Fin 6 → ℝ`, indexed by `0, 1, 2, 3, 4 : Fin 5`. -/
def simpleRoot : Fin 5 → Fin 6 → ℝ :=
  ![![0, 0, 0, 0, -1, 1], ![-1, 0, 0, 1, 1, 0], ![1, -1, 0, 0, 0, 0],
    ![0, 1, -1, 0, 0, 0], ![0, 0, 1, -1, 0, 0]]

/-- Definitional unfolding of `simpleRoot`. -/
theorem simpleRoot_def : simpleRoot =
    ![![0, 0, 0, 0, -1, 1], ![-1, 0, 0, 1, 1, 0], ![1, -1, 0, 0, 0, 0],
      ![0, 1, -1, 0, 0, 0], ![0, 0, 1, -1, 0, 0]] := rfl

/-- Coordinate tuple of the hyperbolic extension root $\alpha_{-1}$ (`simpleRoot 0`). -/
@[simp, grind =] theorem simpleRoot_zero : simpleRoot 0 = ![0, 0, 0, 0, -1, 1] := rfl

/-- Coordinate tuple of the affine root $\alpha_0$ (`simpleRoot 1`). -/
@[simp, grind =] theorem simpleRoot_one : simpleRoot 1 = ![-1, 0, 0, 1, 1, 0] := rfl

/-- Coordinate tuple of the simple root $\alpha_1$ (`simpleRoot 2`). -/
@[simp, grind =] theorem simpleRoot_two : simpleRoot 2 = ![1, -1, 0, 0, 0, 0] := rfl

/-- Coordinate tuple of the simple root $\alpha_2$ (`simpleRoot 3`). -/
@[simp, grind =] theorem simpleRoot_three : simpleRoot 3 = ![0, 1, -1, 0, 0, 0] := rfl

/-- Coordinate tuple of the simple root $\alpha_3$ (`simpleRoot 4`). -/
@[simp, grind =] theorem simpleRoot_four : simpleRoot 4 = ![0, 0, 1, -1, 0, 0] := rfl

/-- Every simple root `simpleRoot i` has Lorentzian norm squared `2`. -/
@[simp high, grind =] theorem lorentzForm_simpleRoot_self (i : Fin 5) :
    lorentzForm (simpleRoot i) (simpleRoot i) = 2 := by
  fin_cases i <;> simp [simpleRoot_def] <;> norm_num

/-- The affine null root $\delta = \alpha_0 + \alpha_1 + \alpha_2 + \alpha_3$ in `Fin 6 → ℝ`. -/
def nullRoot : Fin 6 → ℝ := simpleRoot 1 + simpleRoot 2 + simpleRoot 3 + simpleRoot 4

/-- Definitional unfolding of `nullRoot`. -/
theorem nullRoot_def : nullRoot = simpleRoot 1 + simpleRoot 2 + simpleRoot 3 + simpleRoot 4 := rfl

/-- Explicit coordinate tuple `![0, 0, 0, 0, 1, 0]` of `nullRoot`. -/
theorem nullRoot_eq : nullRoot = ![0, 0, 0, 0, 1, 0] := by
  ext j; fin_cases j <;> simp [nullRoot_def]

/-- `nullRoot` is isotropic under `lorentzForm`. -/
@[simp high] theorem lorentzForm_nullRoot_self : lorentzForm nullRoot nullRoot = 0 := by
  rw [nullRoot_eq]; simp

/-- Pairing `nullRoot` on the left with `x` extracts `-x 5`. -/
theorem lorentzForm_nullRoot_right (x : Fin 6 → ℝ) : lorentzForm nullRoot x = -x 5 := by
  rw [nullRoot_eq]; simp

/-- Pairing `nullRoot` on the right with `x` extracts `-x 5`. -/
theorem lorentzForm_nullRoot_left (x : Fin 6 → ℝ) : lorentzForm x nullRoot = -x 5 := by
  rw [lorentzForm_comm, lorentzForm_nullRoot_right]

/-- Each affine simple root `simpleRoot i.succ` (`i : Fin 4`) is orthogonal to `nullRoot`. -/
theorem lorentzForm_simpleRoot_nullRoot (i : Fin 4) :
    lorentzForm (simpleRoot i.succ) nullRoot = 0 := by
  rw [lorentzForm_nullRoot_left]; fin_cases i <;> simp

/-- The five simple roots `simpleRoot` are linearly independent over `ℝ`. -/
theorem linearIndependent_simpleRoot : LinearIndependent ℝ simpleRoot := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
  have h4 := congrFun hc 4; have h5 := congrFun hc 5
  simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    simpleRoot_zero, simpleRoot_one, simpleRoot_two, simpleRoot_three, simpleRoot_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h4 h5
  intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The five simple roots `simpleRoot` are linearly independent over `ℤ`. -/
theorem linearIndependent_int_simpleRoot : LinearIndependent ℤ simpleRoot := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hcR : ∑ j : Fin 5, (c j : ℝ) • simpleRoot j = 0 := by
    simpa only [Int.cast_smul_eq_zsmul] using hc
  exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp linearIndependent_simpleRoot _ hcR i)

/-! ### Section 3: Hyperbolic and Affine Cartan Matrices -/

/-- The $5 \times 5$ generalized Cartan matrix of the hyperbolic extension of $\mathbf{A}_3^{(1)}$
indexed by $(\alpha_{-1}, \alpha_0, \alpha_1, \alpha_2, \alpha_3)$. -/
def cartanExt : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, -1, 0, 0, 0; -1, 2, -1, 0, -1; 0, -1, 2, -1, 0; 0, 0, -1, 2, -1; 0, -1, 0, -1, 2]

/-- Definitional unfolding of `cartanExt`. -/
theorem cartanExt_def : cartanExt =
    !![2, -1, 0, 0, 0; -1, 2, -1, 0, -1; 0, -1, 2, -1, 0; 0, 0, -1, 2, -1; 0, -1, 0, -1, 2] := rfl

/-- The $4 \times 4$ affine $\mathbf{A}_3^{(1)}$ Cartan submatrix on indices `Fin.succ`
corresponding to $(\alpha_0, \alpha_1, \alpha_2, \alpha_3)$. -/
def cartanAff : Matrix (Fin 4) (Fin 4) ℤ := cartanExt.submatrix Fin.succ Fin.succ

/-- Definitional unfolding of `cartanAff`. -/
theorem cartanAff_def : cartanAff = cartanExt.submatrix Fin.succ Fin.succ := rfl

/-- Entrywise evaluation of `cartanAff` via `cartanExt`. -/
@[simp, grind =] theorem cartanAff_apply (i j : Fin 4) :
    cartanAff i j = cartanExt i.succ j.succ := rfl

/-- The extended hyperbolic Cartan matrix `cartanExt` is symmetric. -/
theorem cartanExt_isSymm : cartanExt.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The affine Cartan submatrix `cartanAff` is symmetric. -/
theorem cartanAff_isSymm : cartanAff.IsSymm := cartanExt_isSymm.submatrix Fin.succ

/-- `cartanAff` coincides with `AffineWeyl.affineCartanA 3`. -/
theorem cartanAff_eq_affineCartanA : cartanAff = AffineWeyl.affineCartanA 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cartanExt_def, AffineWeyl.affineCartanA_apply, Fin.ext_iff]

/-- The Lorentzian Gram matrix of `simpleRoot` equals `cartanExt`. -/
theorem lorentzForm_simpleRoot (i j : Fin 5) :
    lorentzForm (simpleRoot i) (simpleRoot j) = (cartanExt i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [simpleRoot_def, cartanExt_def] <;> norm_num

/-- Standard Cartan matrix identity $K_{ij} = 2 (\alpha_i \cdot \alpha_j) / (\alpha_j \cdot
\alpha_j)$ for `cartanExt`. -/
theorem cartanExt_eq_two_mul_lorentzForm_div (i j : Fin 5) : (cartanExt i j : ℝ) =
    2 * lorentzForm (simpleRoot i) (simpleRoot j) / lorentzForm (simpleRoot j) (simpleRoot j) := by
  rw [lorentzForm_simpleRoot, lorentzForm_simpleRoot_self]; ring

/-! ### Section 4: Root Lattice Combinations and Diophantine Equation -/

/-- `ℝ`-linear map sending real root coordinates `c : Fin 5 → ℝ` to `∑ i, c i • simpleRoot i`. -/
def rootCombReal : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun c := ∑ i : Fin 5, c i • simpleRoot i
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

/-- Function-level unfolding of `rootCombReal`. -/
theorem rootCombReal_def : ⇑rootCombReal = fun c : Fin 5 → ℝ ↦ ∑ i : Fin 5, c i • simpleRoot i :=
  rfl

/-- Evaluation of `rootCombReal` on `c : Fin 5 → ℝ`. -/
@[simp, grind =] theorem rootCombReal_apply (c : Fin 5 → ℝ) :
    rootCombReal c = ∑ i : Fin 5, c i • simpleRoot i := rfl

/-- `rootCombReal` is injective because `simpleRoot` is `ℝ`-linearly independent. -/
theorem rootCombReal_injective : Function.Injective rootCombReal := fun c₁ c₂ h ↦ by
  have hsub : rootCombReal (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
  ext i
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp linearIndependent_simpleRoot (c₁ - c₂) hsub i)

/-- Integer linear combination `∑ i, (c i : ℝ) • simpleRoot i` in the hyperbolic root lattice. -/
def rootComb (c : Fin 5 → ℤ) : Fin 6 → ℝ := ∑ i : Fin 5, (c i : ℝ) • simpleRoot i

/-- Definitional unfolding of `rootComb`. -/
theorem rootComb_def (c : Fin 5 → ℤ) : rootComb c = ∑ i : Fin 5, (c i : ℝ) • simpleRoot i := rfl

/-- `rootComb` agrees with `rootCombReal` after casting `ℤ → ℝ`. -/
theorem rootComb_eq_rootCombReal (c : Fin 5 → ℤ) :
    rootComb c = rootCombReal (fun i ↦ (c i : ℝ)) := rfl

/-- `rootComb` is injective on integer coordinate tuples `Fin 5 → ℤ`. -/
theorem rootComb_injective : Function.Injective rootComb := fun c₁ c₂ h ↦ by
  rw [rootComb_eq_rootCombReal, rootComb_eq_rootCombReal] at h
  have hR := rootCombReal_injective h
  ext i; exact Int.cast_injective (congrFun hR i)

/-- Generic hyperbolic root lattice vector
`q • α_{-1} + r • α_0 + l • α_1 + m • α_2 + n • α_3` for `q r l m n : ℤ`. -/
def rootVec (q r l m n : ℤ) : Fin 6 → ℝ := rootComb ![q, r, l, m, n]

/-- Definitional unfolding of `rootVec` via `rootComb`. -/
theorem rootVec_def (q r l m n : ℤ) : rootVec q r l m n = rootComb ![q, r, l, m, n] := rfl

/-- Expansion of `rootVec q r l m n` in the simple-root basis. -/
theorem rootVec_eq_linear_comb (q r l m n : ℤ) : rootVec q r l m n =
    (q : ℝ) • simpleRoot 0 + (r : ℝ) • simpleRoot 1 + (l : ℝ) • simpleRoot 2 +
      (m : ℝ) • simpleRoot 3 + (n : ℝ) • simpleRoot 4 := by
  simp only [rootVec_def, rootComb_def, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

/-- Explicit `Fin 6 → ℝ` tuple formula for `rootVec q r l m n`. -/
theorem rootVec_eq_vec (q r l m n : ℤ) : rootVec q r l m n =
    ![(l : ℝ) - r, (m : ℝ) - l, (n : ℝ) - m, (r : ℝ) - n, (r : ℝ) - q, (q : ℝ)] := by
  ext j; fin_cases j <;> simp [rootVec_eq_linear_comb] <;> ring

/-- Coordinate evaluation of `rootVec q r l m n` at `j : Fin 6`. -/
@[simp, grind =] theorem rootVec_apply (q r l m n : ℤ) (j : Fin 6) : rootVec q r l m n j =
    ![(l : ℝ) - r, (m : ℝ) - l, (n : ℝ) - m, (r : ℝ) - n, (r : ℝ) - q, (q : ℝ)] j := by
  rw [rootVec_eq_vec]

/-- Injectivity of `rootVec` across all five integer root coordinates. -/
theorem rootVec_injective {q₁ r₁ l₁ m₁ n₁ q₂ r₂ l₂ m₂ n₂ : ℤ}
    (h : rootVec q₁ r₁ l₁ m₁ n₁ = rootVec q₂ r₂ l₂ m₂ n₂) :
    q₁ = q₂ ∧ r₁ = r₂ ∧ l₁ = l₂ ∧ m₁ = m₂ ∧ n₁ = n₂ := by
  have hc := rootComb_injective h
  exact ⟨by simpa using congrFun hc 0, by simpa using congrFun hc 1,
    by simpa using congrFun hc 2, by simpa using congrFun hc 3, by simpa using congrFun hc 4⟩

/-- Equality of `rootVec` vectors holds if and only if all five integer coordinates
agree. -/
@[simp] theorem rootVec_inj {q₁ r₁ l₁ m₁ n₁ q₂ r₂ l₂ m₂ n₂ : ℤ} :
    rootVec q₁ r₁ l₁ m₁ n₁ = rootVec q₂ r₂ l₂ m₂ n₂ ↔
      q₁ = q₂ ∧ r₁ = r₂ ∧ l₁ = l₂ ∧ m₁ = m₂ ∧ n₁ = n₂ :=
  ⟨rootVec_injective, fun ⟨hq, hr, hl, hm, hn⟩ ↦ by subst hq hr hl hm hn; rfl⟩

/-- Affine $\mathbf{A}_3^{(1)}$ root lattice vector `r • α_0 + l • α_1 + m • α_2 + n • α_3`
obtained from `rootVec` at `q = 0`. -/
def affRootVec (r l m n : ℤ) : Fin 6 → ℝ := rootVec 0 r l m n

/-- Definitional unfolding of `affRootVec`. -/
theorem affRootVec_def (r l m n : ℤ) : affRootVec r l m n = rootVec 0 r l m n := rfl

/-- Explicit `Fin 6 → ℝ` tuple formula for `affRootVec r l m n`. -/
theorem affRootVec_eq_vec (r l m n : ℤ) :
    affRootVec r l m n = ![(l : ℝ) - r, (m : ℝ) - l, (n : ℝ) - m, (r : ℝ) - n, (r : ℝ), 0] := by
  rw [affRootVec_def, rootVec_eq_vec]; simp

/-- Coordinate evaluation of `affRootVec r l m n` at `j : Fin 6`. -/
@[simp, grind =] theorem affRootVec_apply (r l m n : ℤ) (j : Fin 6) : affRootVec r l m n j =
    ![(l : ℝ) - r, (m : ℝ) - l, (n : ℝ) - m, (r : ℝ) - n, (r : ℝ), 0] j := by
  rw [affRootVec_eq_vec]

/-- Injectivity of `affRootVec` across all four affine integer coordinates. -/
theorem affRootVec_injective {r₁ l₁ m₁ n₁ r₂ l₂ m₂ n₂ : ℤ}
    (h : affRootVec r₁ l₁ m₁ n₁ = affRootVec r₂ l₂ m₂ n₂) :
    r₁ = r₂ ∧ l₁ = l₂ ∧ m₁ = m₂ ∧ n₁ = n₂ :=
  (rootVec_injective h).2

/-- Equality of `affRootVec` vectors holds if and only if all four integer
coordinates agree. -/
@[simp] theorem affRootVec_inj {r₁ l₁ m₁ n₁ r₂ l₂ m₂ n₂ : ℤ} :
    affRootVec r₁ l₁ m₁ n₁ = affRootVec r₂ l₂ m₂ n₂ ↔
      r₁ = r₂ ∧ l₁ = l₂ ∧ m₁ = m₂ ∧ n₁ = n₂ :=
  ⟨affRootVec_injective, fun ⟨hr, hl, hm, hn⟩ ↦ by subst hr hl hm hn; rfl⟩

/-- The Diophantine quadratic form
$l^2 - l m - l r + m^2 - m n + n^2 - n r + q^2 - q r + r^2$ governing half the Lorentzian norm
squared of `rootVec q r l m n`. -/
def diophantineQuad (q r l m n : ℤ) : ℤ :=
  l ^ 2 - l * m - l * r + m ^ 2 - m * n + n ^ 2 - n * r + q ^ 2 - q * r + r ^ 2

/-- Definitional unfolding of `diophantineQuad`. -/
theorem diophantineQuad_def (q r l m n : ℤ) : diophantineQuad q r l m n =
    l ^ 2 - l * m - l * r + m ^ 2 - m * n + n ^ 2 - n * r + q ^ 2 - q * r + r ^ 2 := rfl

/-- The Lorentzian norm squared of `rootVec q r l m n` equals `2 * diophantineQuad q r l m n`. -/
theorem lorentzForm_rootVec_self (q r l m n : ℤ) :
    lorentzForm (rootVec q r l m n) (rootVec q r l m n) = 2 * (diophantineQuad q r l m n : ℝ) := by
  simp only [lorentzForm_apply, rootVec_apply, diophantineQuad_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

/-- A root-lattice vector `rootVec q r l m n` has Lorentzian norm squared `2` if and only if its
coordinates satisfy the Diophantine equation `diophantineQuad q r l m n = 1`. -/
theorem lorentzForm_rootVec_self_eq_two_iff (q r l m n : ℤ) :
    lorentzForm (rootVec q r l m n) (rootVec q r l m n) = 2 ↔ diophantineQuad q r l m n = 1 := by
  rw [lorentzForm_rootVec_self]
  exact ⟨fun h ↦ by exact_mod_cast (by linarith : (diophantineQuad q r l m n : ℝ) = 1),
    fun h ↦ by rw [h]; norm_num⟩

/-- Set of real roots of norm squared `2` in the extended hyperbolic root lattice. -/
def extRealRoots : Set (Fin 6 → ℝ) :=
  {α | (∃ q r l m n : ℤ, α = rootVec q r l m n) ∧ lorentzForm α α = 2}

/-- Definitional unfolding of `extRealRoots`. -/
theorem extRealRoots_def :
    extRealRoots = {α | (∃ q r l m n : ℤ, α = rootVec q r l m n) ∧ lorentzForm α α = 2} := rfl

/-- Membership characterization for `extRealRoots`. -/
@[simp, grind =] theorem mem_extRealRoots (α : Fin 6 → ℝ) :
    α ∈ extRealRoots ↔ (∃ q r l m n : ℤ, α = rootVec q r l m n) ∧ lorentzForm α α = 2 := Iff.rfl

/-- `rootVec q r l m n` belongs to `extRealRoots` if and only if `diophantineQuad q r l m n = 1`. -/
theorem rootVec_mem_extRealRoots_iff (q r l m n : ℤ) :
    rootVec q r l m n ∈ extRealRoots ↔ diophantineQuad q r l m n = 1 := by
  rw [mem_extRealRoots, lorentzForm_rootVec_self_eq_two_iff]
  exact ⟨And.right, fun h ↦ ⟨⟨q, r, l, m, n, rfl⟩, h⟩⟩

/-- Set of real roots of norm squared `2` in the affine $\mathbf{A}_3^{(1)}$ root sublattice. -/
def affineRealRoots : Set (Fin 6 → ℝ) :=
  {α | (∃ r l m n : ℤ, α = affRootVec r l m n) ∧ lorentzForm α α = 2}

/-- Definitional unfolding of `affineRealRoots`. -/
theorem affineRealRoots_def :
    affineRealRoots = {α | (∃ r l m n : ℤ, α = affRootVec r l m n) ∧ lorentzForm α α = 2} := rfl

/-- Membership characterization for `affineRealRoots`. -/
@[simp, grind =] theorem mem_affineRealRoots (α : Fin 6 → ℝ) :
    α ∈ affineRealRoots ↔ (∃ r l m n : ℤ, α = affRootVec r l m n) ∧ lorentzForm α α = 2 := Iff.rfl

/-- `affRootVec r l m n` belongs to `affineRealRoots` if and only if
`diophantineQuad 0 r l m n = 1`. -/
theorem affRootVec_mem_affineRealRoots_iff (r l m n : ℤ) :
    affRootVec r l m n ∈ affineRealRoots ↔ diophantineQuad 0 r l m n = 1 := by
  rw [mem_affineRealRoots, affRootVec_def, lorentzForm_rootVec_self_eq_two_iff]
  exact ⟨And.right, fun h ↦ ⟨⟨r, l, m, n, rfl⟩, h⟩⟩

/-- Every affine real root in `affineRealRoots` is an extended hyperbolic real root
in `extRealRoots`. -/
theorem affineRealRoots_subset_extRealRoots : affineRealRoots ⊆ extRealRoots := by
  rintro α ⟨⟨r, l, m, n, rfl⟩, hnorm⟩; exact ⟨⟨0, r, l, m, n, rfl⟩, hnorm⟩

/-- Every simple root `simpleRoot i` (`i : Fin 5`) belongs to `extRealRoots`. -/
theorem simpleRoot_mem_extRealRoots (i : Fin 5) : simpleRoot i ∈ extRealRoots := by
  refine ⟨?_, lorentzForm_simpleRoot_self i⟩; fin_cases i
  · exact ⟨1, 0, 0, 0, 0, by simp [rootVec_eq_linear_comb]⟩
  · exact ⟨0, 1, 0, 0, 0, by simp [rootVec_eq_linear_comb]⟩
  · exact ⟨0, 0, 1, 0, 0, by simp [rootVec_eq_linear_comb]⟩
  · exact ⟨0, 0, 0, 1, 0, by simp [rootVec_eq_linear_comb]⟩
  · exact ⟨0, 0, 0, 0, 1, by simp [rootVec_eq_linear_comb]⟩

/-- Every affine simple root `simpleRoot j.succ` (`j : Fin 4`) belongs to
`affineRealRoots`. -/
theorem simpleRoot_succ_mem_affineRealRoots (j : Fin 4) :
    simpleRoot j.succ ∈ affineRealRoots := by
  refine ⟨?_, lorentzForm_simpleRoot_self j.succ⟩; fin_cases j
  · exact ⟨1, 0, 0, 0, by simp [affRootVec_def, rootVec_eq_linear_comb]⟩
  · exact ⟨0, 1, 0, 0, by simp [affRootVec_def, rootVec_eq_linear_comb]⟩
  · exact ⟨0, 0, 1, 0, by simp [affRootVec_def, rootVec_eq_linear_comb]⟩
  · exact ⟨0, 0, 0, 1, by simp [affRootVec_def, rootVec_eq_linear_comb]⟩

/-- The hyperbolic extension root `simpleRoot 0` does not lie in `affineRealRoots`. -/
theorem simpleRoot_zero_notMem_affineRealRoots : simpleRoot 0 ∉ affineRealRoots := by
  rintro ⟨⟨r, l, m, n, h⟩, -⟩; have h5 := congrFun h 5; simp at h5

/-! ### Section 5: Lorentzian Weyl Reflections, Subgroups, and Coxeter Presentations -/

/-- The Lorentzian Weyl reflection $\sigma_i(x) = x - (\alpha_i \cdot x)\alpha_i$ associated to
`simpleRoot i` (`i : Fin 5`), bundled as an `ℝ`-linear automorphism of `Fin 6 → ℝ`. -/
def weylRefl (i : Fin 5) : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := x - lorentzForm (simpleRoot i) x • simpleRoot i
  map_add' x y := by simp only [map_add, add_smul]; abel
  map_smul' a x := by simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub]
  invFun x := x - lorentzForm (simpleRoot i) x • simpleRoot i
  left_inv x := by
    simp only [map_sub, map_smul, lorentzForm_simpleRoot_self, smul_eq_mul]
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  right_inv x := by
    simp only [map_sub, map_smul, lorentzForm_simpleRoot_self, smul_eq_mul]
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Function-level unfolding of `weylRefl`. -/
theorem weylRefl_def (i : Fin 5) :
    ⇑(weylRefl i) = fun x : Fin 6 → ℝ ↦ x - lorentzForm (simpleRoot i) x • simpleRoot i := rfl

/-- Pointwise evaluation formula for `weylRefl`. -/
theorem weylRefl_apply (i : Fin 5) (x : Fin 6 → ℝ) :
    weylRefl i x = x - lorentzForm (simpleRoot i) x • simpleRoot i := rfl

/-- Each `weylRefl i` is equal to its own `LinearEquiv.symm` inverse. -/
@[simp, grind =] theorem weylRefl_symm (i : Fin 5) : (weylRefl i).symm = weylRefl i := rfl

/-- Applying `weylRefl i` twice returns the original vector `x`. -/
@[simp] theorem weylRefl_apply_weylRefl (i : Fin 5) (x : Fin 6 → ℝ) :
    weylRefl i (weylRefl i x) = x := (weylRefl i).left_inv x

/-- Every `weylRefl i` is an involution in `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
@[simp] theorem weylRefl_mul_self (i : Fin 5) : weylRefl i * weylRefl i = 1 :=
  LinearEquiv.ext (weylRefl_apply_weylRefl i)

/-- Left cancellation of `weylRefl i` in `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
@[simp] theorem weylRefl_mul_cancel_left (i : Fin 5) (w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) :
    weylRefl i * (weylRefl i * w) = w := by rw [← mul_assoc, weylRefl_mul_self, one_mul]

/-- Group inverse of `weylRefl i` in `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
@[simp] theorem weylRefl_inv (i : Fin 5) : (weylRefl i)⁻¹ = weylRefl i := rfl

/-- `weylRefl i` squared equals `1` in `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
@[simp] theorem weylRefl_sq (i : Fin 5) : weylRefl i ^ 2 = 1 := by rw [sq, weylRefl_mul_self]

/-- Each reflection `weylRefl i` negates its own simple root `simpleRoot i`. -/
@[simp] theorem weylRefl_simpleRoot_self (i : Fin 5) :
    weylRefl i (simpleRoot i) = -simpleRoot i := by
  rw [weylRefl_apply, lorentzForm_simpleRoot_self]
  ext j; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Every affine reflection `weylRefl i.succ` (`i : Fin 4`) fixes `nullRoot`. -/
@[simp] theorem weylRefl_succ_nullRoot (i : Fin 4) : weylRefl i.succ nullRoot = nullRoot := by
  rw [weylRefl_apply, lorentzForm_simpleRoot_nullRoot, zero_smul, sub_zero]

/-- Each `weylRefl i` is self-adjoint with respect to `lorentzForm`. -/
theorem lorentzForm_weylRefl_left (i : Fin 5) (x y : Fin 6 → ℝ) :
    lorentzForm (weylRefl i x) y = lorentzForm x (weylRefl i y) := by
  simp only [weylRefl_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, lorentzForm_comm x (simpleRoot i)]; ring

/-- Each `weylRefl i` preserves `lorentzForm` isometrically. -/
@[simp high] theorem lorentzForm_weylRefl (i : Fin 5) (x y : Fin 6 → ℝ) :
    lorentzForm (weylRefl i x) (weylRefl i y) = lorentzForm x y := by
  rw [lorentzForm_weylRefl_left, weylRefl_apply_weylRefl]

private lemma lorentzForm_simpleRoot_rootComb (i : Fin 5) (c : Fin 5 → ℤ) :
    lorentzForm (simpleRoot i) (rootComb c) = ((∑ j : Fin 5, cartanExt i j * c j : ℤ) : ℝ) := by
  simp only [rootComb_def, map_sum, map_smul, smul_eq_mul, lorentzForm_simpleRoot, Int.cast_sum,
    Int.cast_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma weylRefl_rootComb (i : Fin 5) (c : Fin 5 → ℤ) :
    weylRefl i (rootComb c) =
      rootComb (Function.update c i (c i - ∑ j : Fin 5, cartanExt i j * c j)) := by
  rw [weylRefl_apply, lorentzForm_simpleRoot_rootComb]
  have hupd (j : Fin 5) :
      ((Function.update c i (c i - ∑ k : Fin 5, cartanExt i k * c k) j : ℤ) : ℝ) • simpleRoot j =
        (c j : ℝ) • simpleRoot j -
          if j = i then ((∑ k : Fin 5, cartanExt i k * c k : ℤ) : ℝ) • simpleRoot i else 0 := by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, ite_true, Int.cast_sub, sub_smul]
    · simp only [Function.update_of_ne hji, hji, ite_false, sub_zero]
  simp only [rootComb_def, hupd, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

private lemma update_vec5_eq {c d : Fin 5 → ℤ}
    (h0 : c 0 = d 0) (h1 : c 1 = d 1) (h2 : c 2 = d 2) (h3 : c 3 = d 3) (h4 : c 4 = d 4) :
    rootComb c = rootComb d := by congr 1; ext j; fin_cases j <;> assumption

/-- Action of $\sigma_{-1}$ (`weylRefl 0`) on `rootVec q r l m n`: sends `q ↦ r - q`. -/
theorem weylRefl_zero_rootVec (q r l m n : ℤ) :
    weylRefl 0 (rootVec q r l m n) = rootVec (r - q) r l m n := by
  rw [rootVec_def, rootVec_def, weylRefl_rootComb]; refine update_vec5_eq ?_ rfl rfl rfl rfl
  simp [Fin.sum_univ_five, cartanExt_def]; ring

/-- Action of $\sigma_0$ (`weylRefl 1`) on `rootVec q r l m n`: sends `r ↦ l + n + q - r`. -/
theorem weylRefl_one_rootVec (q r l m n : ℤ) :
    weylRefl 1 (rootVec q r l m n) = rootVec q (l + n + q - r) l m n := by
  rw [rootVec_def, rootVec_def, weylRefl_rootComb]; refine update_vec5_eq rfl ?_ rfl rfl rfl
  simp [Fin.sum_univ_five, cartanExt_def]; ring

/-- Action of $\sigma_1$ (`weylRefl 2`) on `rootVec q r l m n`: sends `l ↦ m + r - l`. -/
theorem weylRefl_two_rootVec (q r l m n : ℤ) :
    weylRefl 2 (rootVec q r l m n) = rootVec q r (m + r - l) m n := by
  rw [rootVec_def, rootVec_def, weylRefl_rootComb]; refine update_vec5_eq rfl rfl ?_ rfl rfl
  simp [Fin.sum_univ_five, cartanExt_def]; ring

/-- Action of $\sigma_2$ (`weylRefl 3`) on `rootVec q r l m n`: sends `m ↦ l + n - m`. -/
theorem weylRefl_three_rootVec (q r l m n : ℤ) :
    weylRefl 3 (rootVec q r l m n) = rootVec q r l (l + n - m) n := by
  rw [rootVec_def, rootVec_def, weylRefl_rootComb]; refine update_vec5_eq rfl rfl rfl ?_ rfl
  simp [Fin.sum_univ_five, cartanExt_def]; ring

/-- Action of $\sigma_3$ (`weylRefl 4`) on `rootVec q r l m n`: sends `n ↦ m + r - n`. -/
theorem weylRefl_four_rootVec (q r l m n : ℤ) :
    weylRefl 4 (rootVec q r l m n) = rootVec q r l m (m + r - n) := by
  rw [rootVec_def, rootVec_def, weylRefl_rootComb]; refine update_vec5_eq rfl rfl rfl rfl ?_
  simp [Fin.sum_univ_five, cartanExt_def]; ring

/-- Action of $\sigma_0$ (`weylRefl 1`) on `affRootVec r l m n`: sends `r ↦ l + n - r`. -/
theorem weylRefl_one_affRootVec (r l m n : ℤ) :
    weylRefl 1 (affRootVec r l m n) = affRootVec (l + n - r) l m n := by
  rw [affRootVec_def, affRootVec_def, weylRefl_one_rootVec]; ring_nf

/-- Action of $\sigma_1$ (`weylRefl 2`) on `affRootVec r l m n`: sends `l ↦ m + r - l`. -/
theorem weylRefl_two_affRootVec (r l m n : ℤ) :
    weylRefl 2 (affRootVec r l m n) = affRootVec r (m + r - l) m n :=
  weylRefl_two_rootVec 0 r l m n

/-- Action of $\sigma_2$ (`weylRefl 3`) on `affRootVec r l m n`: sends `m ↦ l + n - m`. -/
theorem weylRefl_three_affRootVec (r l m n : ℤ) :
    weylRefl 3 (affRootVec r l m n) = affRootVec r l (l + n - m) n :=
  weylRefl_three_rootVec 0 r l m n

/-- Action of $\sigma_3$ (`weylRefl 4`) on `affRootVec r l m n`: sends `n ↦ m + r - n`. -/
theorem weylRefl_four_affRootVec (r l m n : ℤ) :
    weylRefl 4 (affRootVec r l m n) = affRootVec r l m (m + r - n) :=
  weylRefl_four_rootVec 0 r l m n

/-- Subgroup of `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)` generated by the four affine reflections
`weylRefl 1, weylRefl 2, weylRefl 3, weylRefl 4`. -/
def affineWeylSubgroup : Subgroup ((Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) :=
  Subgroup.closure (Set.range fun i : Fin 4 ↦ weylRefl i.succ)

/-- Definitional unfolding of `affineWeylSubgroup`. -/
theorem affineWeylSubgroup_def :
    affineWeylSubgroup = Subgroup.closure (Set.range fun i : Fin 4 ↦ weylRefl i.succ) := rfl

/-- Subgroup of `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)` generated by all five hyperbolic reflections
`weylRefl 0, …, weylRefl 4`. -/
def hyperbolicWeylSubgroup : Subgroup ((Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) :=
  Subgroup.closure (Set.range weylRefl)

/-- Definitional unfolding of `hyperbolicWeylSubgroup`. -/
theorem hyperbolicWeylSubgroup_def :
    hyperbolicWeylSubgroup = Subgroup.closure (Set.range weylRefl) := rfl

/-- Every simple reflection `weylRefl i` belongs to `hyperbolicWeylSubgroup`. -/
theorem weylRefl_mem_hyperbolicWeylSubgroup (i : Fin 5) : weylRefl i ∈ hyperbolicWeylSubgroup :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- Every affine reflection `weylRefl i.succ` belongs to `affineWeylSubgroup`. -/
theorem weylRefl_succ_mem_affineWeylSubgroup (i : Fin 4) :
    weylRefl i.succ ∈ affineWeylSubgroup := Subgroup.subset_closure ⟨i, rfl⟩

/-- The affine Weyl subgroup is contained in the extended hyperbolic Weyl subgroup. -/
theorem affineWeylSubgroup_le_hyperbolicWeylSubgroup :
    affineWeylSubgroup ≤ hyperbolicWeylSubgroup := by
  rw [affineWeylSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩; exact weylRefl_mem_hyperbolicWeylSubgroup i.succ

/-- Every element of `hyperbolicWeylSubgroup` preserves `lorentzForm`. -/
theorem lorentzForm_apply_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup)
    (x y : Fin 6 → ℝ) : lorentzForm (w x) (w y) = lorentzForm x y := by
  induction hw using Subgroup.closure_induction generalizing x y with
  | mem g hg => rcases hg with ⟨i, rfl⟩; exact lorentzForm_weylRefl i x y
  | one => rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ => exact (ih₁ (g₂ x) (g₂ y)).trans (ih₂ x y)
  | inv g _ ih => simpa [LinearEquiv.coe_inv] using (ih (g.symm x) (g.symm y)).symm

/-- Adjoint identity `lorentzForm (w x) y = lorentzForm x (w⁻¹ y)` for every
`w ∈ hyperbolicWeylSubgroup`. -/
theorem lorentzForm_apply_left_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup)
    (x y : Fin 6 → ℝ) : lorentzForm (w x) y = lorentzForm x (w⁻¹ y) := by
  simpa [LinearEquiv.coe_inv] using
    (lorentzForm_apply_of_mem_hyperbolicWeylSubgroup (inv_mem hw) (w x) y).symm

private lemma weylRefl_mem_extRealRoots (i : Fin 5) {α : Fin 6 → ℝ} (hα : α ∈ extRealRoots) :
    weylRefl i α ∈ extRealRoots := by
  rcases hα with ⟨⟨q, r, l, m, n, rfl⟩, hnorm⟩
  refine ⟨?_, by rw [lorentzForm_weylRefl, hnorm]⟩; fin_cases i
  · exact ⟨r - q, r, l, m, n, weylRefl_zero_rootVec q r l m n⟩
  · exact ⟨q, l + n + q - r, l, m, n, weylRefl_one_rootVec q r l m n⟩
  · exact ⟨q, r, m + r - l, m, n, weylRefl_two_rootVec q r l m n⟩
  · exact ⟨q, r, l, l + n - m, n, weylRefl_three_rootVec q r l m n⟩
  · exact ⟨q, r, l, m, m + r - n, weylRefl_four_rootVec q r l m n⟩

/-- `extRealRoots` is invariant under every element of
`hyperbolicWeylSubgroup`. -/
theorem mem_extRealRoots_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup)
    {α : Fin 6 → ℝ} (hα : α ∈ extRealRoots) : w α ∈ extRealRoots := by
  suffices hboth : (∀ β ∈ extRealRoots, w β ∈ extRealRoots) ∧
      (∀ β ∈ extRealRoots, w⁻¹ β ∈ extRealRoots) from hboth.1 α hα
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩
    exact ⟨fun _ h ↦ weylRefl_mem_extRealRoots i h,
      fun _ h ↦ by simpa using weylRefl_mem_extRealRoots i h⟩
  | one => exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    exact ⟨fun β hβ ↦ ih₁.1 (g₂ β) (ih₂.1 β hβ),
      fun β hβ ↦ by rw [mul_inv_rev]; exact ih₂.2 (g₁⁻¹ β) (ih₁.2 β hβ)⟩
  | inv g _ ih => exact ⟨ih.2, fun β hβ ↦ by simpa using ih.1 β hβ⟩

private lemma weylRefl_succ_mem_affineRealRoots (i : Fin 4) {α : Fin 6 → ℝ}
    (hα : α ∈ affineRealRoots) : weylRefl i.succ α ∈ affineRealRoots := by
  rcases hα with ⟨⟨r, l, m, n, rfl⟩, hnorm⟩
  refine ⟨?_, by rw [lorentzForm_weylRefl, hnorm]⟩; fin_cases i
  · exact ⟨l + n - r, l, m, n, weylRefl_one_affRootVec r l m n⟩
  · exact ⟨r, m + r - l, m, n, weylRefl_two_affRootVec r l m n⟩
  · exact ⟨r, l, l + n - m, n, weylRefl_three_affRootVec r l m n⟩
  · exact ⟨r, l, m, m + r - n, weylRefl_four_affRootVec r l m n⟩

/-- `affineRealRoots` is invariant under every element of
`affineWeylSubgroup`. -/
theorem mem_affineRealRoots_of_mem_affineWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    {α : Fin 6 → ℝ} (hα : α ∈ affineRealRoots) : w α ∈ affineRealRoots := by
  suffices hboth : (∀ β ∈ affineRealRoots, w β ∈ affineRealRoots) ∧
      (∀ β ∈ affineRealRoots, w⁻¹ β ∈ affineRealRoots) from hboth.1 α hα
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩
    exact ⟨fun _ h ↦ weylRefl_succ_mem_affineRealRoots i h,
      fun _ h ↦ by simpa using weylRefl_succ_mem_affineRealRoots i h⟩
  | one => exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    exact ⟨fun β hβ ↦ ih₁.1 (g₂ β) (ih₂.1 β hβ),
      fun β hβ ↦ by rw [mul_inv_rev]; exact ih₂.2 (g₁⁻¹ β) (ih₁.2 β hβ)⟩
  | inv g _ ih => exact ⟨ih.2, fun β hβ ↦ by simpa using ih.1 β hβ⟩

/-- Every element of `affineWeylSubgroup` fixes `nullRoot`. -/
theorem apply_nullRoot_of_mem_affineWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup) :
    w nullRoot = nullRoot := by
  induction hw using Subgroup.closure_induction with
  | mem g hg => rcases hg with ⟨i, rfl⟩; exact weylRefl_succ_nullRoot i
  | one => rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ => change g₁ (g₂ nullRoot) = nullRoot; rw [ih₂, ih₁]
  | inv g _ ih => simpa [LinearEquiv.coe_inv] using (g.symm_apply_eq.mpr ih.symm)

/-- The $5 \times 5$ Coxeter matrix of the hyperbolic extension of $\mathbf{A}_3^{(1)}$ (`1` on the
diagonal, `3` when `cartanExt i j = -1`, and `2` when `cartanExt i j = 0`). -/
def coxeterMatrixExt : CoxeterMatrix (Fin 5) where
  M := Matrix.of fun i j ↦ if i = j then 1 else if cartanExt i j = -1 then 3 else 2
  isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, cartanExt_isSymm.apply j i]; grind
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, ite_eq_right hij]; split_ifs <;> decide

/-- Matrix-level unfolding of `coxeterMatrixExt`. -/
theorem coxeterMatrixExt_def : coxeterMatrixExt.M =
    Matrix.of fun i j ↦ if i = j then 1 else if cartanExt i j = -1 then 3 else 2 := rfl

/-- Entrywise evaluation of `coxeterMatrixExt`. -/
@[simp, grind =] theorem coxeterMatrixExt_apply (i j : Fin 5) :
    coxeterMatrixExt i j = if i = j then 1 else if cartanExt i j = -1 then 3 else 2 := rfl

/-- The $4 \times 4$ Coxeter matrix of affine type $\mathbf{A}_3^{(1)}$ (`1` on the diagonal, `3`
when `cartanAff i j = -1`, and `2` when `cartanAff i j = 0`). -/
def coxeterMatrixAff : CoxeterMatrix (Fin 4) where
  M := Matrix.of fun i j ↦ if i = j then 1 else if cartanAff i j = -1 then 3 else 2
  isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, cartanAff_isSymm.apply j i]; grind
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, ite_eq_right hij]; split_ifs <;> decide

/-- Matrix-level unfolding of `coxeterMatrixAff`. -/
theorem coxeterMatrixAff_def : coxeterMatrixAff.M =
    Matrix.of fun i j ↦ if i = j then 1 else if cartanAff i j = -1 then 3 else 2 := rfl

/-- Entrywise evaluation of `coxeterMatrixAff`. -/
@[simp, grind =] theorem coxeterMatrixAff_apply (i j : Fin 4) :
    coxeterMatrixAff i j = if i = j then 1 else if cartanAff i j = -1 then 3 else 2 := rfl

/-- `coxeterMatrixAff` agrees with restricting `coxeterMatrixExt` along `Fin.succ`. -/
theorem coxeterMatrixAff_eq_coxeterMatrixExt_succ (i j : Fin 4) :
    coxeterMatrixAff i j = coxeterMatrixExt i.succ j.succ := by
  rw [coxeterMatrixAff_apply, coxeterMatrixExt_apply, cartanAff_apply]
  by_cases hij : i = j <;> simp [hij, Fin.succ_inj]

/-- Orthogonal simple reflections (`cartanExt i j = 0`) commute. -/
theorem weylRefl_comm_of_cartanExt_eq_zero {i j : Fin 5} (h : cartanExt i j = 0) :
    weylRefl i * weylRefl j = weylRefl j * weylRefl i := by
  have hij0 : lorentzForm (simpleRoot i) (simpleRoot j) = 0 := by
    rw [lorentzForm_simpleRoot, h, Int.cast_zero]
  have hji0 : lorentzForm (simpleRoot j) (simpleRoot i) = 0 := by rw [lorentzForm_comm, hij0]
  ext x k; change weylRefl i (weylRefl j x) k = weylRefl j (weylRefl i x) k
  simp only [weylRefl_apply, map_sub, map_smul, hij0, hji0, smul_eq_mul, Pi.sub_apply,
    Pi.smul_apply]; ring

/-- Simply-laced adjacent simple reflections (`cartanExt i j = -1`) satisfy the braid relation
$\sigma_i \sigma_j \sigma_i = \sigma_j \sigma_i \sigma_j$. -/
theorem weylRefl_braid_of_cartanExt_eq_neg_one {i j : Fin 5} (h : cartanExt i j = -1) :
    weylRefl i * weylRefl j * weylRefl i = weylRefl j * weylRefl i * weylRefl j := by
  have hij : lorentzForm (simpleRoot i) (simpleRoot j) = -1 := by
    rw [lorentzForm_simpleRoot, h, Int.cast_neg, Int.cast_one]
  have hji : lorentzForm (simpleRoot j) (simpleRoot i) = -1 := by rw [lorentzForm_comm, hij]
  ext x k
  change weylRefl i (weylRefl j (weylRefl i x)) k = weylRefl j (weylRefl i (weylRefl j x)) k
  simp only [weylRefl_apply, map_sub, map_smul, lorentzForm_simpleRoot_self, hij, hji, smul_eq_mul,
    Pi.sub_apply, Pi.smul_apply]; ring

/-- The Lorentzian reflections `weylRefl` satisfy all Coxeter relations of `coxeterMatrixExt`:
`(weylRefl i * weylRefl j) ^ coxeterMatrixExt i j = 1`. -/
theorem weylRefl_mul_pow_coxeterMatrixExt (i j : Fin 5) :
    (weylRefl i * weylRefl j) ^ coxeterMatrixExt i j = 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · have hcases : cartanExt i j = -1 ∨ cartanExt i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [cartanExt_def]
    rcases hcases with hneg | hzero
    · rw [coxeterMatrixExt_apply, ite_eq_right hij, ite_eq_left hneg]
      calc (weylRefl i * weylRefl j) ^ 3
          = (weylRefl i * weylRefl j * weylRefl i) * (weylRefl j * weylRefl i * weylRefl j) := by
              simp [pow_succ, mul_assoc]
        _ = (weylRefl j * weylRefl i * weylRefl j) * (weylRefl j * weylRefl i * weylRefl j) := by
              rw [weylRefl_braid_of_cartanExt_eq_neg_one hneg]
        _ = 1 := by simp [mul_assoc]
    · rw [coxeterMatrixExt_apply, ite_eq_right hij,
        ite_eq_right (by omega : ¬cartanExt i j = -1)]
      calc (weylRefl i * weylRefl j) ^ 2
          = weylRefl i * (weylRefl j * weylRefl i) * weylRefl j := by simp [sq, mul_assoc]
        _ = weylRefl i * (weylRefl i * weylRefl j) * weylRefl j := by
              rw [← weylRefl_comm_of_cartanExt_eq_zero hzero]
        _ = 1 := by simp [← mul_assoc]

/-- The affine reflections `fun i : Fin 4 ↦ weylRefl i.succ` satisfy all Coxeter relations of
`coxeterMatrixAff`. -/
theorem weylRefl_succ_mul_pow_coxeterMatrixAff (i j : Fin 4) :
    (weylRefl i.succ * weylRefl j.succ) ^ coxeterMatrixAff i j = 1 := by
  rw [coxeterMatrixAff_eq_coxeterMatrixExt_succ]
  exact weylRefl_mul_pow_coxeterMatrixExt i.succ j.succ

/-- Canonical group homomorphism from the abstract extended hyperbolic Coxeter group
`coxeterMatrixExt.Group` to `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)` sending generator `i` to `weylRefl i`.
-/
def coxeterHomExt : coxeterMatrixExt.Group →* ((Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) :=
  coxeterMatrixExt.toCoxeterSystem.lift ⟨weylRefl, weylRefl_mul_pow_coxeterMatrixExt⟩

/-- Definitional unfolding of `coxeterHomExt`. -/
theorem coxeterHomExt_def : coxeterHomExt =
    coxeterMatrixExt.toCoxeterSystem.lift ⟨weylRefl, weylRefl_mul_pow_coxeterMatrixExt⟩ := rfl

/-- `coxeterHomExt` sends the `i`-th simple Coxeter generator to `weylRefl i`. -/
@[simp, grind =] theorem coxeterHomExt_simple (i : Fin 5) :
    coxeterHomExt (coxeterMatrixExt.simple i) = weylRefl i := by
  simpa [coxeterHomExt_def] using
    coxeterMatrixExt.toCoxeterSystem.lift_apply_simple weylRefl_mul_pow_coxeterMatrixExt i

/-- The range of `coxeterHomExt` is `hyperbolicWeylSubgroup`. -/
theorem coxeterHomExt_range : coxeterHomExt.range = hyperbolicWeylSubgroup := by
  have htop := coxeterMatrixExt.toCoxeterSystem.subgroupClosure_range_simple
  simp only [CoxeterMatrix.toCoxeterSystem_simple] at htop
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure, ← Set.range_comp]
  change Subgroup.closure (Set.range fun i ↦ coxeterHomExt (coxeterMatrixExt.simple i)) =
    hyperbolicWeylSubgroup
  simp [hyperbolicWeylSubgroup_def]

/-- Canonical group homomorphism from the abstract affine Coxeter group `coxeterMatrixAff.Group`
to `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)` sending generator `i` to `weylRefl i.succ`. -/
def coxeterHomAff : coxeterMatrixAff.Group →* ((Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) :=
  coxeterMatrixAff.toCoxeterSystem.lift
    ⟨fun i ↦ weylRefl i.succ, weylRefl_succ_mul_pow_coxeterMatrixAff⟩

/-- Definitional unfolding of `coxeterHomAff`. -/
theorem coxeterHomAff_def : coxeterHomAff =
    coxeterMatrixAff.toCoxeterSystem.lift
      ⟨fun i ↦ weylRefl i.succ, weylRefl_succ_mul_pow_coxeterMatrixAff⟩ := rfl

/-- `coxeterHomAff` sends the `i`-th simple Coxeter generator to `weylRefl i.succ`. -/
@[simp, grind =] theorem coxeterHomAff_simple (i : Fin 4) :
    coxeterHomAff (coxeterMatrixAff.simple i) = weylRefl i.succ := by
  simpa [coxeterHomAff_def] using
    coxeterMatrixAff.toCoxeterSystem.lift_apply_simple weylRefl_succ_mul_pow_coxeterMatrixAff i

/-- The range of `coxeterHomAff` is `affineWeylSubgroup`. -/
theorem coxeterHomAff_range : coxeterHomAff.range = affineWeylSubgroup := by
  have htop := coxeterMatrixAff.toCoxeterSystem.subgroupClosure_range_simple
  simp only [CoxeterMatrix.toCoxeterSystem_simple] at htop
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure, ← Set.range_comp]
  change Subgroup.closure (Set.range fun i ↦ coxeterHomAff (coxeterMatrixAff.simple i)) =
    affineWeylSubgroup
  simp [affineWeylSubgroup_def]

end Papers.arxiv_2509_01738
