module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan S. Mihai, Florin Stoican, Martin
   Monnigmann, Bogdan D. Ciubotaru, "Explicit MPC for the constrained zonotope case with
   low-rank matrix updates", arXiv:2511.02433 (v2), https://arxiv.org/abs/2511.02433. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConstrainedZonotope
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polyhedral Sets, Polytopes, Faces, and Constrained Zonotopes

This module formalizes Section 2 of Mihai, Stoican, Mönnigmann, and Ciubotaru,
"Explicit MPC for the constrained zonotope case with low-rank matrix updates"
(`arXiv:2511.02433v2`), under standard Lean axioms, reusing canonical shared carriers:

- `Matrix.halfspacePolyhedron` (`PaperLib.Optimization.IntegerProgramming.Basic`) for
  half-space polyhedra $P(A, b) = \{x \in \mathbb{R}^n \mid A x \le b\}$;
- `Convex.unitBox`, `Convex.CenteredZonotope`, and `Convex.ConstrainedZonotope`
  (`PaperLib.Geometry.Convex.ConstrainedZonotope`) for hypercubes, centered zonotopes, and
  constrained zonotopes.

## Source correspondence

- **Definition 2.1 & Equation (1)** (`main.tex:292–302`):
  `IsHalfspacePolytope`, `IsHalfspacePolytope.isBounded`, `IsHalfspacePolytope.convex`,
  `IsHalfspacePolytope.isClosed`, `IsHalfspacePolytope.isCompact`.
- **Equation (2)** (`main.tex:307–310`): `halfspaceFace`,
  `halfspaceFace_subset_halfspacePolyhedron`, `mem_halfspaceFace_iff_mem_halfspacePolyhedron`,
  `halfspaceFace_empty`, `halfspaceFace_antitone`, `convex_halfspaceFace`,
  `isClosed_halfspaceFace`, `IsHalfspacePolytope.isBounded_halfspaceFace`.
- **Hypercube half-space representation** ($Y = [I_D; -I_D]$): `hypercubeMatrix`,
  `mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero`,
  `unitBox_eq_halfspacePolyhedron_hypercubeMatrix`.
- **Definition 2.2 & Equations (4)–(8)** (`main.tex:321–350`): `czAffineMap`, `toSet_czAffineMap`,
  `constrainedZonotope_minkowskiSum`, `constrainedZonotope_inter`, and
  `czAffinePreimageInter` / `toSet_czAffinePreimageInter`.
- **Complexity growth under set operations**: generator and equality-constraint count growth under
  Minkowski sum and generalized intersection (`czGenCount`, `czConstrCount`,
  `czGenCount_minkowskiSum`, `czConstrCount_minkowskiSum`, `czGenCount_genInter`,
  `czConstrCount_genInter`).
- **Example 2.3** (`main.tex:357–389`, Figures 1(a)–(b)): `example4Center`, `example4Gen`,
  `example4ConMat`, `example4ConRHS`, `example4Zono`, `example4CZ`, `example4CZ_nonempty`,
  `example4Center_mem_example4Zono`, `example4Center_mem_example4CZ`,
  `example4GeneratorShift_mem_example4Zono`, `example4GeneratorShift_not_mem_example4CZ`,
  `example4CZ_ssubset_example4Zono`.
-/

public section

namespace Papers.arxiv_2511_02433

open Matrix Convex
open scoped Pointwise

/-! ### Half-space polytopes and faces -/

section HalfspacePolytopes

variable {dH n : Type*} [Fintype n]

/-- A half-space polyhedron $P(A, b) = \{x \in \mathbb{R}^n \mid A x \le b\}$ is a polytope when it
is bounded. -/
def IsHalfspacePolytope (A : Matrix dH n ℝ) (b : dH → ℝ) : Prop :=
  Bornology.IsBounded (A.halfspacePolyhedron b)

/-- Definitional equality for `IsHalfspacePolytope`. -/
theorem isHalfspacePolytope_def (A : Matrix dH n ℝ) (b : dH → ℝ) :
    IsHalfspacePolytope A b = Bornology.IsBounded (A.halfspacePolyhedron b) := by
  rfl

/-- `IsHalfspacePolytope A b` holds if and only if `A.halfspacePolyhedron b` is bounded. -/
@[simp, grind =]
theorem isHalfspacePolytope_iff {A : Matrix dH n ℝ} {b : dH → ℝ} :
    IsHalfspacePolytope A b ↔ Bornology.IsBounded (A.halfspacePolyhedron b) := by
  rfl

/-- A half-space polytope is bounded. -/
theorem IsHalfspacePolytope.isBounded {A : Matrix dH n ℝ} {b : dH → ℝ}
    (hP : IsHalfspacePolytope A b) :
    Bornology.IsBounded (A.halfspacePolyhedron b) :=
  isHalfspacePolytope_iff.mp hP

/-- Every half-space polytope is convex. -/
theorem IsHalfspacePolytope.convex {A : Matrix dH n ℝ} {b : dH → ℝ}
    (_ : IsHalfspacePolytope A b) :
    Convex ℝ (A.halfspacePolyhedron b) :=
  A.convex_halfspacePolyhedron b

/-- Every half-space polytope is closed in `n → ℝ`. -/
theorem IsHalfspacePolytope.isClosed {A : Matrix dH n ℝ} {b : dH → ℝ}
    (_ : IsHalfspacePolytope A b) :
    IsClosed (A.halfspacePolyhedron b) :=
  A.isClosed_halfspacePolyhedron b

/-- Every half-space polytope in finite-dimensional `n → ℝ` is compact. -/
theorem IsHalfspacePolytope.isCompact {A : Matrix dH n ℝ} {b : dH → ℝ}
    (hP : IsHalfspacePolytope A b) :
    IsCompact (A.halfspacePolyhedron b) :=
  Metric.isCompact_of_isClosed_isBounded hP.isClosed hP.isBounded

/-- Half-space face of $P(A, b)$ determined by the active constraint index set `Aset`: constraints
indexed by `i ∈ Aset` hold with equality and the remaining constraints hold with inequality. -/
def halfspaceFace (A : Matrix dH n ℝ) (b : dH → ℝ) (Aset : Set dH) : Set (n → ℝ) :=
  {x : n → ℝ | (∀ i ∈ Aset, (A *ᵥ x) i = b i) ∧ (∀ j ∉ Aset, (A *ᵥ x) j ≤ b j)}

/-- Definitional equality for `halfspaceFace`. -/
theorem halfspaceFace_def (A : Matrix dH n ℝ) (b : dH → ℝ) (Aset : Set dH) :
    halfspaceFace A b Aset =
      {x : n → ℝ | (∀ i ∈ Aset, (A *ᵥ x) i = b i) ∧ (∀ j ∉ Aset, (A *ᵥ x) j ≤ b j)} := by
  rfl

/-- Membership characterization for `halfspaceFace`. -/
@[simp, grind =]
theorem mem_halfspaceFace_iff {A : Matrix dH n ℝ} {b : dH → ℝ} {Aset : Set dH} {x : n → ℝ} :
    x ∈ halfspaceFace A b Aset ↔
      (∀ i ∈ Aset, (A *ᵥ x) i = b i) ∧ (∀ j ∉ Aset, (A *ᵥ x) j ≤ b j) := by
  rfl

/-- Every face `halfspaceFace A b Aset` is a subset of `A.halfspacePolyhedron b`. -/
theorem halfspaceFace_subset_halfspacePolyhedron (A : Matrix dH n ℝ) (b : dH → ℝ)
    (Aset : Set dH) :
    halfspaceFace A b Aset ⊆ A.halfspacePolyhedron b := by
  intro x hx
  rw [mem_halfspaceFace_iff] at hx
  rw [Matrix.mem_halfspacePolyhedron_iff]
  intro i
  by_cases hi : i ∈ Aset
  · exact le_of_eq (hx.1 i hi)
  · exact hx.2 i hi

/-- Membership in `halfspaceFace A b Aset` is equivalent to belonging to `A.halfspacePolyhedron b`
and attaining equality on every active constraint `i ∈ Aset`. -/
theorem mem_halfspaceFace_iff_mem_halfspacePolyhedron {A : Matrix dH n ℝ} {b : dH → ℝ}
    {Aset : Set dH} {x : n → ℝ} :
    x ∈ halfspaceFace A b Aset ↔
      x ∈ A.halfspacePolyhedron b ∧ ∀ i ∈ Aset, (A *ᵥ x) i = b i := by
  constructor
  · intro hx
    exact ⟨halfspaceFace_subset_halfspacePolyhedron A b Aset hx, (mem_halfspaceFace_iff.mp hx).1⟩
  · rintro ⟨hxP, hact⟩
    exact mem_halfspaceFace_iff.mpr ⟨hact, fun j _ ↦ hxP j⟩

/-- The face with no active constraints is the entire half-space polyhedron. -/
@[simp]
theorem halfspaceFace_empty (A : Matrix dH n ℝ) (b : dH → ℝ) :
    halfspaceFace A b ∅ = A.halfspacePolyhedron b := by
  ext x
  rw [mem_halfspaceFace_iff_mem_halfspacePolyhedron]
  simp

/-- Enlarging the active constraint set shrinks the corresponding face. -/
theorem halfspaceFace_antitone (A : Matrix dH n ℝ) (b : dH → ℝ) :
    Antitone (halfspaceFace A b) := by
  intro A₁ A₂ hsub x hx
  rw [mem_halfspaceFace_iff_mem_halfspacePolyhedron] at hx ⊢
  exact ⟨hx.1, fun i hi ↦ hx.2 i (hsub hi)⟩

/-- Every face `halfspaceFace A b Aset` is convex. -/
theorem convex_halfspaceFace (A : Matrix dH n ℝ) (b : dH → ℝ) (Aset : Set dH) :
    Convex ℝ (halfspaceFace A b Aset) := by
  intro x hx y hy a b' ha hb' hab
  rw [mem_halfspaceFace_iff_mem_halfspacePolyhedron] at hx hy ⊢
  refine ⟨A.convex_halfspacePolyhedron b hx.1 hy.1 ha hb' hab, fun i hi ↦ ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx.2 i hi, hy.2 i hi, ← add_mul, hab, one_mul]

/-- Every face `halfspaceFace A b Aset` is closed in `n → ℝ`. -/
theorem isClosed_halfspaceFace (A : Matrix dH n ℝ) (b : dH → ℝ) (Aset : Set dH) :
    IsClosed (halfspaceFace A b Aset) := by
  have heq : halfspaceFace A b Aset =
      A.halfspacePolyhedron b ∩ ⋂ i ∈ Aset, {x : n → ℝ | (A *ᵥ x) i = b i} := by
    ext x
    rw [mem_halfspaceFace_iff_mem_halfspacePolyhedron]
    simp
  rw [heq]
  refine (A.isClosed_halfspacePolyhedron b).inter (isClosed_biInter fun i _ ↦ ?_)
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • ContinuousLinearMap.proj j
  have hℓ : (fun x : n → ℝ ↦ (A *ᵥ x) i) = ℓ := by
    ext x
    simp [ℓ, mulVec, dotProduct]
  exact isClosed_eq (hℓ ▸ ℓ.continuous) continuous_const

/-- Every face of a half-space polytope is bounded. -/
theorem IsHalfspacePolytope.isBounded_halfspaceFace {A : Matrix dH n ℝ} {b : dH → ℝ}
    (hP : IsHalfspacePolytope A b) (Aset : Set dH) :
    Bornology.IsBounded (halfspaceFace A b Aset) :=
  hP.isBounded.subset (halfspaceFace_subset_halfspacePolyhedron A b Aset)

/-- Every face of a half-space polytope is compact. -/
theorem IsHalfspacePolytope.isCompact_halfspaceFace {A : Matrix dH n ℝ} {b : dH → ℝ}
    (hP : IsHalfspacePolytope A b) (Aset : Set dH) :
    IsCompact (halfspaceFace A b Aset) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_halfspaceFace A b Aset) (hP.isBounded_halfspaceFace Aset)

end HalfspacePolytopes

/-! ### Hypercube half-space matrix $Y = [I_D; -I_D]$ -/

section HypercubeMatrix

/-- Block matrix $Y = [I_D;\, -I_D] \in \mathbb{R}^{(D \oplus D) \times D}$ representing the
$\ell_\infty$ unit hypercube inequalities $Y \xi - \mathbf{1} \le 0$. -/
def hypercubeMatrix (D : Type*) [DecidableEq D] : Matrix (D ⊕ D) D ℝ :=
  Matrix.fromRows (1 : Matrix D D ℝ) (-1)

/-- Definitional equality for `hypercubeMatrix`. -/
theorem hypercubeMatrix_def (D : Type*) [DecidableEq D] :
    hypercubeMatrix D = Matrix.fromRows (1 : Matrix D D ℝ) (-1) := by
  rfl

/-- Top-block entries of `hypercubeMatrix D` agree with the identity matrix. -/
@[simp, grind =]
theorem hypercubeMatrix_apply_inl (D : Type*) [DecidableEq D] (i j : D) :
    hypercubeMatrix D (Sum.inl i) j = (1 : Matrix D D ℝ) i j := by
  rfl

/-- Bottom-block entries of `hypercubeMatrix D` agree with the negated identity matrix. -/
@[simp, grind =]
theorem hypercubeMatrix_apply_inr (D : Type*) [DecidableEq D] (i j : D) :
    hypercubeMatrix D (Sum.inr i) j = -((1 : Matrix D D ℝ) i j) := by
  rfl

/-- Top-block action of `hypercubeMatrix D` on a vector `ξ` is the identity. -/
@[simp, grind =]
theorem hypercubeMatrix_mulVec_inl {D : Type*} [Fintype D] [DecidableEq D] (ξ : D → ℝ) (i : D) :
    (hypercubeMatrix D *ᵥ ξ) (Sum.inl i) = ξ i := by
  simp [hypercubeMatrix_def, Matrix.fromRows_mulVec]

/-- Bottom-block action of `hypercubeMatrix D` on a vector `ξ` is negation. -/
@[simp, grind =]
theorem hypercubeMatrix_mulVec_inr {D : Type*} [Fintype D] [DecidableEq D] (ξ : D → ℝ) (i : D) :
    (hypercubeMatrix D *ᵥ ξ) (Sum.inr i) = -ξ i := by
  simp [hypercubeMatrix_def, Matrix.fromRows_mulVec, Matrix.neg_mulVec]

/-- A vector `ξ : D → ℝ` belongs to `Convex.unitBox D` if and only if
`hypercubeMatrix D *ᵥ ξ - 1 ≤ 0`. -/
theorem mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero {D : Type*}
    [Fintype D] [DecidableEq D] {ξ : D → ℝ} :
    ξ ∈ Convex.unitBox D ↔ hypercubeMatrix D *ᵥ ξ - 1 ≤ 0 := by
  rw [Convex.mem_unitBox_iff]
  constructor
  · intro h k
    rcases k with i | i
    · have hi := (abs_le.mp (h i)).2
      simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply, hypercubeMatrix_mulVec_inl]
      linarith
    · have hi := (abs_le.mp (h i)).1
      simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply, hypercubeMatrix_mulVec_inr]
      linarith
  · intro h i
    have hpos := h (Sum.inl i)
    have hneg := h (Sum.inr i)
    simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply, hypercubeMatrix_mulVec_inl,
      hypercubeMatrix_mulVec_inr] at hpos hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The unit hypercube `Convex.unitBox D` coincides with the half-space polyhedron cut out by
`hypercubeMatrix D` and right-hand side `1`. -/
theorem unitBox_eq_halfspacePolyhedron_hypercubeMatrix (D : Type*) [Fintype D] [DecidableEq D] :
    Convex.unitBox D = (hypercubeMatrix D).halfspacePolyhedron 1 := by
  ext ξ
  rw [mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero, Matrix.mem_halfspacePolyhedron_iff,
    sub_nonpos]

end HypercubeMatrix

/-! ### Constrained zonotope operations and complexity growth -/

section ConstrainedZonotopeOps

variable {m n ng ng₁ ng₂ nc nc₁ nc₂ : Type*}

/-- Affine image $r + R Z = \langle r + R c, R G, F, \theta \rangle$ of a constrained zonotope
`Z`. -/
def czAffineMap [Fintype n] (r : EuclideanSpace ℝ m) (R : Matrix m n ℝ)
    (Z : Convex.ConstrainedZonotope n ng nc) : Convex.ConstrainedZonotope m ng nc :=
  ⟨r + WithLp.toLp 2 (R *ᵥ Z.center.ofLp), R * Z.gen, Z.constrMat, Z.constrRhs⟩

/-- Definitional equality for `czAffineMap`. -/
theorem czAffineMap_def [Fintype n] (r : EuclideanSpace ℝ m) (R : Matrix m n ℝ)
    (Z : Convex.ConstrainedZonotope n ng nc) :
    czAffineMap r R Z =
      ⟨r + WithLp.toLp 2 (R *ᵥ Z.center.ofLp), R * Z.gen, Z.constrMat, Z.constrRhs⟩ := by
  rfl

/-- Center of `czAffineMap r R Z`. -/
@[simp, grind =]
theorem czAffineMap_center [Fintype n] (r : EuclideanSpace ℝ m) (R : Matrix m n ℝ)
    (Z : Convex.ConstrainedZonotope n ng nc) :
    (czAffineMap r R Z).center = r + WithLp.toLp 2 (R *ᵥ Z.center.ofLp) := by
  rfl

/-- Generator matrix of `czAffineMap r R Z`. -/
@[simp, grind =]
theorem czAffineMap_gen [Fintype n] (r : EuclideanSpace ℝ m) (R : Matrix m n ℝ)
    (Z : Convex.ConstrainedZonotope n ng nc) :
    (czAffineMap r R Z).gen = R * Z.gen := by
  rfl

/-- Equality-constraint matrix of `czAffineMap r R Z`. -/
@[simp, grind =]
theorem czAffineMap_constrMat [Fintype n] (r : EuclideanSpace ℝ m) (R : Matrix m n ℝ)
    (Z : Convex.ConstrainedZonotope n ng nc) :
    (czAffineMap r R Z).constrMat = Z.constrMat := by
  rfl

/-- Equality-constraint right-hand side of `czAffineMap r R Z`. -/
@[simp, grind =]
theorem czAffineMap_constrRhs [Fintype n] (r : EuclideanSpace ℝ m) (R : Matrix m n ℝ)
    (Z : Convex.ConstrainedZonotope n ng nc) :
    (czAffineMap r R Z).constrRhs = Z.constrRhs := by
  rfl

/-- Point-set identity for the affine transformation of a constrained zonotope. -/
theorem toSet_czAffineMap [Fintype n] [Fintype ng] (r : EuclideanSpace ℝ m) (R : Matrix m n ℝ)
    (Z : Convex.ConstrainedZonotope n ng nc) :
    (czAffineMap r R Z).toSet =
      (fun x : EuclideanSpace ℝ n ↦ r + WithLp.toLp 2 (R *ᵥ x.ofLp)) '' Z.toSet := by
  ext y
  simp only [ConstrainedZonotope.mem_toSet_iff, czAffineMap_center, czAffineMap_gen,
    czAffineMap_constrMat, czAffineMap_constrRhs, Set.mem_image]
  constructor
  · rintro ⟨β, hβ, hc, rfl⟩
    refine ⟨Z.center + WithLp.toLp 2 (Z.gen *ᵥ β), ⟨β, hβ, hc, rfl⟩, ?_⟩
    ext k
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  · rintro ⟨_, ⟨β, hβ, hc, rfl⟩, rfl⟩
    refine ⟨β, hβ, hc, ?_⟩
    ext k
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Closure of constrained zonotopes under Minkowski sum. -/
theorem constrainedZonotope_minkowskiSum [Fintype ng₁] [Fintype ng₂]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁)
    (Z₂ : Convex.ConstrainedZonotope n ng₂ nc₂) :
    (Z₁.minkowskiSum Z₂).toSet = Z₁.toSet + Z₂.toSet :=
  Z₁.toSet_minkowskiSum Z₂

/-- Closure of constrained zonotopes under set intersection via `genInter 1`. -/
theorem constrainedZonotope_inter [Fintype n] [DecidableEq n] [Fintype ng₁] [Fintype ng₂]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁)
    (Z₂ : Convex.ConstrainedZonotope n ng₂ nc₂) :
    (Z₁.genInter 1 Z₂).toSet = Z₁.toSet ∩ Z₂.toSet := by
  rw [ConstrainedZonotope.toSet_genInter, Convex.genInter_one]

/-- Constrained zonotope representing the affine preimage intersection
$\{u \in Z_1 \mid a + B u \in Z_2\}$. -/
def czAffinePreimageInter [Fintype n]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁) (a : EuclideanSpace ℝ m) (B : Matrix m n ℝ)
    (Z₂ : Convex.ConstrainedZonotope m ng₂ nc₂) :
    Convex.ConstrainedZonotope n (ng₁ ⊕ ng₂) ((nc₁ ⊕ nc₂) ⊕ m) :=
  Z₁.genInter B ⟨Z₂.center - a, Z₂.gen, Z₂.constrMat, Z₂.constrRhs⟩

/-- Definitional equality for `czAffinePreimageInter`. -/
theorem czAffinePreimageInter_def [Fintype n]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁) (a : EuclideanSpace ℝ m) (B : Matrix m n ℝ)
    (Z₂ : Convex.ConstrainedZonotope m ng₂ nc₂) :
    czAffinePreimageInter Z₁ a B Z₂ =
      Z₁.genInter B ⟨Z₂.center - a, Z₂.gen, Z₂.constrMat, Z₂.constrRhs⟩ := by
  rfl

/-- Exact point-set characterization of `czAffinePreimageInter`:
`u ∈ (czAffinePreimageInter Z₁ a B Z₂).toSet ↔ u ∈ Z₁.toSet ∧ a + B u ∈ Z₂.toSet`. -/
theorem toSet_czAffinePreimageInter [Fintype n] [Fintype ng₁] [Fintype ng₂]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁) (a : EuclideanSpace ℝ m) (B : Matrix m n ℝ)
    (Z₂ : Convex.ConstrainedZonotope m ng₂ nc₂) :
    (czAffinePreimageInter Z₁ a B Z₂).toSet =
      {u ∈ Z₁.toSet | a + WithLp.toLp 2 (B *ᵥ u.ofLp) ∈ Z₂.toSet} := by
  rw [czAffinePreimageInter_def, ConstrainedZonotope.toSet_genInter, Convex.genInter_def]
  ext u
  simp only [Set.mem_ofPred_eq, ConstrainedZonotope.mem_toSet_iff]
  refine and_congr_right fun _ ↦ exists_congr fun β ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    calc Z₂.center + WithLp.toLp 2 (Z₂.gen *ᵥ β)
        = a + (Z₂.center - a + WithLp.toLp 2 (Z₂.gen *ᵥ β)) := by abel
      _ = a + WithLp.toLp 2 (B *ᵥ u.ofLp) := by rw [h]
  · intro h
    calc Z₂.center - a + WithLp.toLp 2 (Z₂.gen *ᵥ β)
        = Z₂.center + WithLp.toLp 2 (Z₂.gen *ᵥ β) - a := by abel
      _ = a + WithLp.toLp 2 (B *ᵥ u.ofLp) - a := by rw [h]
      _ = WithLp.toLp 2 (B *ᵥ u.ofLp) := by abel

/-- Number of generators of a constrained zonotope with finite generator index type. -/
def czGenCount [Fintype ng] (_ : Convex.ConstrainedZonotope n ng nc) : ℕ :=
  Fintype.card ng

/-- `czGenCount` evaluates to the cardinality of the generator index type. -/
@[simp, grind =]
theorem czGenCount_eq_card [Fintype ng] (Z : Convex.ConstrainedZonotope n ng nc) :
    czGenCount Z = Fintype.card ng := by
  rfl

/-- Number of equality constraints of a constrained zonotope with finite constraint index type. -/
def czConstrCount [Fintype nc] (_ : Convex.ConstrainedZonotope n ng nc) : ℕ :=
  Fintype.card nc

/-- `czConstrCount` evaluates to the cardinality of the equality-constraint index type. -/
@[simp, grind =]
theorem czConstrCount_eq_card [Fintype nc] (Z : Convex.ConstrainedZonotope n ng nc) :
    czConstrCount Z = Fintype.card nc := by
  rfl

/-- Minkowski sum adds the generator counts of the two operands. -/
theorem czGenCount_minkowskiSum [Fintype ng₁] [Fintype ng₂]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁)
    (Z₂ : Convex.ConstrainedZonotope n ng₂ nc₂) :
    czGenCount (Z₁.minkowskiSum Z₂) = Fintype.card ng₁ + Fintype.card ng₂ := by
  rw [czGenCount_eq_card, Fintype.card_sum]

/-- Minkowski sum adds the equality-constraint counts of the two operands. -/
theorem czConstrCount_minkowskiSum [Fintype nc₁] [Fintype nc₂]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁)
    (Z₂ : Convex.ConstrainedZonotope n ng₂ nc₂) :
    czConstrCount (Z₁.minkowskiSum Z₂) = Fintype.card nc₁ + Fintype.card nc₂ := by
  rw [czConstrCount_eq_card, Fintype.card_sum]

/-- Generalized intersection adds the generator counts of the two operands. -/
theorem czGenCount_genInter [Fintype n] [Fintype ng₁] [Fintype ng₂]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁) (M : Matrix m n ℝ)
    (Z₂ : Convex.ConstrainedZonotope m ng₂ nc₂) :
    czGenCount (Z₁.genInter M Z₂) = Fintype.card ng₁ + Fintype.card ng₂ := by
  rw [czGenCount_eq_card, Fintype.card_sum]

/-- Generalized intersection adds the equality-constraint counts plus the target dimension. -/
theorem czConstrCount_genInter [Fintype n] [Fintype m] [Fintype nc₁] [Fintype nc₂]
    (Z₁ : Convex.ConstrainedZonotope n ng₁ nc₁) (M : Matrix m n ℝ)
    (Z₂ : Convex.ConstrainedZonotope m ng₂ nc₂) :
    czConstrCount (Z₁.genInter M Z₂) = Fintype.card nc₁ + Fintype.card nc₂ + Fintype.card m := by
  simp [czConstrCount_eq_card, Fintype.card_sum]

end ConstrainedZonotopeOps

/-! ### Illustrative two-dimensional zonotope and constrained zonotope (Example 2.3) -/

section IllustrativeExample

/-- Center vector $c = [0.15,\, 0.25]^\top$ of the planar zonotope in $\mathbb{R}^2$. -/
noncomputable def example4Center : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 20, 1 / 4]

/-- Definitional equality for `example4Center`. -/
theorem example4Center_def :
    example4Center = WithLp.toLp 2 ![3 / 20, 1 / 4] := by
  rfl

/-- Generator matrix $G = \begin{bmatrix} -0.75 & 0 & 1 \\ 0 & 0.5 & 0.25 \end{bmatrix}$ of the
planar zonotope in $\mathbb{R}^2$. -/
noncomputable def example4Gen : Matrix (Fin 2) (Fin 3) ℝ :=
  !![-3 / 4, 0, 1; 0, 1 / 2, 1 / 4]

/-- Definitional equality for `example4Gen`. -/
theorem example4Gen_def :
    example4Gen = !![-3 / 4, 0, 1; 0, 1 / 2, 1 / 4] := by
  rfl

/-- Equality-constraint matrix $F = [0.5,\; -2,\; 0.25]$ defining the cutting hyperplane. -/
noncomputable def example4ConMat : Matrix (Fin 1) (Fin 3) ℝ :=
  !![1 / 2, -2, 1 / 4]

/-- Definitional equality for `example4ConMat`. -/
theorem example4ConMat_def :
    example4ConMat = !![1 / 2, -2, 1 / 4] := by
  rfl

/-- Equality-constraint right-hand side $\theta = [1]$ for the cutting hyperplane. -/
def example4ConRHS : Fin 1 → ℝ :=
  ![1]

/-- Definitional equality for `example4ConRHS`. -/
theorem example4ConRHS_def :
    example4ConRHS = ![1] := by
  rfl

/-- Unconstrained centered zonotope $\langle c, G \rangle$ in $\mathbb{R}^2$. -/
noncomputable def example4Zono : Convex.CenteredZonotope (Fin 2) (Fin 3) :=
  ⟨example4Center, example4Gen⟩

/-- Definitional equality for `example4Zono`. -/
theorem example4Zono_def :
    example4Zono = ⟨example4Center, example4Gen⟩ := by
  rfl

/-- Constrained zonotope $\langle c, G, F, \theta \rangle$ in $\mathbb{R}^2$ obtained by
intersecting the unit cube $[-1, 1]^3$ with the hyperplane $F \xi = \theta$. -/
noncomputable def example4CZ : Convex.ConstrainedZonotope (Fin 2) (Fin 3) (Fin 1) :=
  ⟨example4Center, example4Gen, example4ConMat, example4ConRHS⟩

/-- Definitional equality for `example4CZ`. -/
theorem example4CZ_def :
    example4CZ = ⟨example4Center, example4Gen, example4ConMat, example4ConRHS⟩ := by
  rfl

/-- Point $c + g_2 = [0.15,\, 0.75]^\top$ obtained by shifting `example4Center` along the second
generator. -/
noncomputable def example4GeneratorShift : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 20, 3 / 4]

/-- Definitional equality for `example4GeneratorShift`. -/
theorem example4GeneratorShift_def :
    example4GeneratorShift = WithLp.toLp 2 ![3 / 20, 3 / 4] := by
  rfl

/-- The center `example4Center` lies in the unconstrained zonotope `example4Zono`. -/
theorem example4Center_mem_example4Zono :
    example4Center ∈ example4Zono.toSet := by
  rw [example4Zono_def]
  exact CenteredZonotope.center_mem ⟨example4Center, example4Gen⟩

/-- The center `example4Center` lies in the constrained zonotope `example4CZ`, witnessed by
$\xi = (\frac{16}{23}, -\frac{6}{23}, \frac{12}{23})^\top \in [-1, 1]^3$. -/
theorem example4Center_mem_example4CZ :
    example4Center ∈ example4CZ.toSet := by
  rw [example4CZ_def, ConstrainedZonotope.mem_toSet_iff]
  refine ⟨![16 / 23, -6 / 23, 12 / 23], ?_, ?_, ?_⟩
  · rw [Convex.mem_unitBox_iff]
    intro j
    fin_cases j <;> norm_num
  · ext i
    fin_cases i
    simp [example4ConMat_def, example4ConRHS_def, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  · ext i
    fin_cases i <;>
      simp [example4Center_def, example4Gen_def] <;>
      norm_num

/-- The constrained zonotope `example4CZ` is nonempty. -/
theorem example4CZ_nonempty : example4CZ.toSet.Nonempty :=
  ⟨example4Center, example4Center_mem_example4CZ⟩

/-- The generator-shifted point `example4GeneratorShift` belongs to the unconstrained zonotope
`example4Zono`. -/
theorem example4GeneratorShift_mem_example4Zono :
    example4GeneratorShift ∈ example4Zono.toSet := by
  rw [example4Zono_def, CenteredZonotope.mem_toSet_iff]
  refine ⟨![0, 1, 0], ?_, ?_⟩
  · rw [Convex.mem_unitBox_iff]
    intro j
    fin_cases j <;> norm_num
  · ext i
    fin_cases i <;>
      simp [example4Center_def, example4Gen_def, example4GeneratorShift_def]
    norm_num

/-- The generator-shifted point `example4GeneratorShift` does not belong to the constrained
zonotope `example4CZ`. -/
theorem example4GeneratorShift_not_mem_example4CZ :
    example4GeneratorShift ∉ example4CZ.toSet := by
  rw [example4CZ_def, ConstrainedZonotope.mem_toSet_iff]
  rintro ⟨ξ, hξ, hcon, hpt⟩
  rw [Convex.mem_unitBox_iff] at hξ
  have h0_le : ξ 0 ≤ 1 := (abs_le.mp (hξ 0)).2
  have h2_le : ξ 2 ≤ 1 := (abs_le.mp (hξ 2)).2
  have hF := congr_fun hcon 0
  have hy := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpt
  simp only [example4ConMat_def, example4ConRHS_def, mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hF
  simp only [example4Center_def, example4Gen_def, example4GeneratorShift_def, PiLp.add_apply,
    mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hy
  linarith

/-- Adding the equality constraint $F \xi = \theta$ strictly shrinks the zonotope:
`example4CZ.toSet ⊂ example4Zono.toSet`. -/
theorem example4CZ_ssubset_example4Zono :
    example4CZ.toSet ⊂ example4Zono.toSet := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rw [example4CZ_def, example4Zono_def]
    exact ConstrainedZonotope.toSet_subset_centeredZonotope _
  · intro heq
    exact example4GeneratorShift_not_mem_example4CZ (heq ▸ example4GeneratorShift_mem_example4Zono)

end IllustrativeExample

attribute [nolint defsWithUnderscore]
  IsHalfspacePolytope halfspaceFace hypercubeMatrix czAffineMap czAffinePreimageInter
  czGenCount czConstrCount example4Center example4Gen example4ConMat example4ConRHS
  example4Zono example4CZ example4GeneratorShift

end Papers.arxiv_2511_02433
