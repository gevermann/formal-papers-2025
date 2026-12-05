module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2512_24812.Defs

/-!
# Piecewise Linear Lift, Projective Descent, Symbolic Cylinders, and Strip Coordinates

Branch matrices $P_1, P_2, P_3, P_4$, open branch cones, canonical antipodal orientation, piecewise
linear and normalized spherical/projective $\mathfrak{b}$-to-$\mathfrak{b}$ operators,
symbolic itineraries and cylinders, and planar strip coordinates on $\{x - z = 1\}$ for
Roberto Castorrini and Théophile Dolmaire, `arXiv:2512.24812v2` (under standard Lean axioms).

## Main declarations

- **Branch matrices and cones**: `bToBMatrix1`, `bToBMatrix2`, `bToBMatrix3`, `bToBMatrix4`,
  `bToBMatrix`, `wordMatrix`, `branchCone`, `disjoint_branchCone`, `isOpen_branchCone`.
- **Canonical orientation and $\mathfrak{b}$-to-$\mathfrak{b}$ maps**: `orientVec`,
  `velCosPhi_orientVec_initAngle`, `branchOf`, `quadrantPiecewiseBToB`, `piecewiseBToB`,
  `sphericalBToB`, `projBToB`.
- **Symbolic dynamics and planar strip coordinates**: `itinerary`, `symbolicCylinder`,
  `FollowsWord`, `piecewiseBToB_iterate_of_followsWord`, `sphericalBToB_iterate_of_followsWord`,
  `mem_symbolicCylinder_iff_followsWord`, `stripCoord`, `fromStripCoord`.

## Source correspondence

- Section 3: matrices $P_1, P_2, P_3, P_4$ in (3.6) (`bToBMatrix1`–`bToBMatrix4`), piecewise linear
  lift (3.5) (`piecewiseBToB`, `sphericalBToB`, `projBToB`), and Appendix A.2.
- Section 6.2: planar strip representation (`stripCoord`, `fromStripCoord`) and ternary branch
  words (`wordMatrix`).
- Section 8: symbolic itineraries and cylinders (`itinerary`, `symbolicCylinder`, `FollowsWord`).

## Orientation note

For angular initial data with $\theta \in (0, \pi/2)$ and $\varphi \in (0, \pi)$, `p_0 ∧ q_0` lies
in $\{x < 0, z > 0\}$; applying `orientVec` yields `-(p_0 ∧ q_0) ∈ {x > 0, z < 0}`, on which
`velCosPhi` evaluates to $\cos\varphi$ (`velCosPhi_orientVec_initAngle`).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_24812

noncomputable section

/-- First $\mathfrak{b}$-to-$\mathfrak{b}$ branch matrix $P_1$ corresponding to collision block
$\mathfrak{ab}$. -/
def bToBMatrix1 (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let α := restitutionAlpha r
  Matrix.of ![![-r, r * α, 0], ![-α, α ^ 2 - r, r * α], ![0, 0, r ^ 2]]
theorem bToBMatrix1_def (r : ℝ) : bToBMatrix1 r = let α := restitutionAlpha r
    Matrix.of ![![-r, r * α, 0], ![-α, α ^ 2 - r, r * α], ![0, 0, r ^ 2]] := rfl

/-- Second $\mathfrak{b}$-to-$\mathfrak{b}$ branch matrix $P_2$ corresponding to collision blocks
$\mathfrak{acb}$ and $\mathfrak{cab}$. -/
def bToBMatrix2 (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let α := restitutionAlpha r
  Matrix.of ![![r, -r * α, 0], ![α, -2 * α ^ 2 + r, α], ![0, -r * α, r]]
theorem bToBMatrix2_def (r : ℝ) : bToBMatrix2 r = let α := restitutionAlpha r
    Matrix.of ![![r, -r * α, 0], ![α, -2 * α ^ 2 + r, α], ![0, -r * α, r]] := rfl

/-- Third $\mathfrak{b}$-to-$\mathfrak{b}$ branch matrix $P_3$ corresponding to collision block
$\mathfrak{cb}$. -/
def bToBMatrix3 (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let α := restitutionAlpha r
  Matrix.of ![![r ^ 2, 0, 0], ![r * α, α ^ 2 - r, -α], ![0, r * α, -r]]
theorem bToBMatrix3_def (r : ℝ) : bToBMatrix3 r = let α := restitutionAlpha r
    Matrix.of ![![r ^ 2, 0, 0], ![r * α, α ^ 2 - r, -α], ![0, r * α, -r]] := rfl

/-- Fourth $\mathfrak{b}$-to-$\mathfrak{b}$ branch matrix $P_4 = P_2$ corresponding to collision
block $\mathfrak{cab}$. -/
def bToBMatrix4 (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := bToBMatrix2 r
theorem bToBMatrix4_def (r : ℝ) : bToBMatrix4 r = bToBMatrix2 r := rfl

/-- Conjugating $P_1$ by $J$ yields $P_3$. -/
@[simp, grind =] theorem revMatrixJ_conj_bToBMatrix1 (r : ℝ) :
    revMatrixJ * bToBMatrix1 r * revMatrixJ = bToBMatrix3 r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [revMatrixJ_def, bToBMatrix1, bToBMatrix3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Conjugating $P_3$ by $J$ yields $P_1$. -/
@[simp, grind =] theorem revMatrixJ_conj_bToBMatrix3 (r : ℝ) :
    revMatrixJ * bToBMatrix3 r * revMatrixJ = bToBMatrix1 r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [revMatrixJ_def, bToBMatrix1, bToBMatrix3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Conjugating $P_2$ by $J$ fixes $P_2$. -/
@[simp, grind =] theorem revMatrixJ_conj_bToBMatrix2 (r : ℝ) :
    revMatrixJ * bToBMatrix2 r * revMatrixJ = bToBMatrix2 r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [revMatrixJ_def, bToBMatrix2, Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =] theorem det_bToBMatrix1 (r : ℝ) : (bToBMatrix1 r).det = r ^ 4 := by
  simp only [bToBMatrix1, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]; ring
@[simp, grind =] theorem det_bToBMatrix2 (r : ℝ) : (bToBMatrix2 r).det = r ^ 3 := by
  simp only [bToBMatrix2, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]; ring
@[simp, grind =] theorem det_bToBMatrix3 (r : ℝ) : (bToBMatrix3 r).det = r ^ 4 := by
  simp only [bToBMatrix3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]; ring
@[simp, grind =] theorem det_bToBMatrix4 (r : ℝ) : (bToBMatrix4 r).det = r ^ 3 :=
  det_bToBMatrix2 r

/-- Explicit vector formula for $P_1 u$. -/
theorem matAct_bToBMatrix1 (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    matAct (bToBMatrix1 r) u =
      vec3Mk (r * (restitutionAlpha r * u 1 - u 0))
        (restitutionAlpha r * (restitutionAlpha r * u 1 - u 0) - r * u 1 +
          r * restitutionAlpha r * u 2)
        (r ^ 2 * u 2) := by apply vec3_ext <;> simp [bToBMatrix1] <;> ring

/-- Explicit vector formula for $P_2 u$. -/
theorem matAct_bToBMatrix2 (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    matAct (bToBMatrix2 r) u =
      vec3Mk (-r * (restitutionAlpha r * u 1 - u 0))
        (-restitutionAlpha r * (restitutionAlpha r * u 1 - u 0) -
          restitutionAlpha r * (restitutionAlpha r * u 1 - u 2) + r * u 1)
        (-r * (restitutionAlpha r * u 1 - u 2)) := by apply vec3_ext <;> simp [bToBMatrix2] <;> ring

/-- Explicit vector formula for $P_3 u$. -/
theorem matAct_bToBMatrix3 (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    matAct (bToBMatrix3 r) u =
      vec3Mk (r ^ 2 * u 0)
        (restitutionAlpha r * (restitutionAlpha r * u 1 - u 2) - r * u 1 +
          r * restitutionAlpha r * u 0)
        (r * (restitutionAlpha r * u 1 - u 2)) := by apply vec3_ext <;> simp [bToBMatrix3] <;> ring

/-- Branch matrix $P_s$ indexed by $s \in \{1, 2, 3\}$. -/
def bToBMatrix (r : ℝ) : BranchSymbol → Matrix (Fin 3) (Fin 3) ℝ
  | .one => bToBMatrix1 r | .two => bToBMatrix2 r | .three => bToBMatrix3 r
theorem bToBMatrix_def (r : ℝ) (s : BranchSymbol) : bToBMatrix r s = match s with
    | .one => bToBMatrix1 r | .two => bToBMatrix2 r | .three => bToBMatrix3 r := rfl
@[simp, grind =] theorem bToBMatrix_one (r : ℝ) : bToBMatrix r .one = bToBMatrix1 r := rfl
@[simp, grind =] theorem bToBMatrix_two (r : ℝ) : bToBMatrix r .two = bToBMatrix2 r := rfl
@[simp, grind =] theorem bToBMatrix_three (r : ℝ) : bToBMatrix r .three = bToBMatrix3 r := rfl
@[simp, grind =] theorem revMatrixJ_conj_bToBMatrix (r : ℝ) (s : BranchSymbol) :
    revMatrixJ * bToBMatrix r s * revMatrixJ = bToBMatrix r s.swap13 := by cases s <;> simp

/-- Every branch matrix $P_s$ has nonzero determinant when $r \neq 0$. -/
theorem det_bToBMatrix_ne_zero {r : ℝ} (hr : r ≠ 0) (s : BranchSymbol) :
    (bToBMatrix r s).det ≠ 0 := by cases s <;> simp [pow_ne_zero _ hr]

/-- Composite matrix product associated with a symbolic word $w = [s_0, \ldots, s_{n-1}]$, ordered
so that applying symbols left-to-right multiplies on the left:
`wordMatrix r (s :: w) = wordMatrix r w * bToBMatrix r s`. -/
def wordMatrix (r : ℝ) : List BranchSymbol → Matrix (Fin 3) (Fin 3) ℝ
  | [] => 1 | s :: w => wordMatrix r w * bToBMatrix r s
@[simp, grind =] theorem wordMatrix_nil (r : ℝ) : wordMatrix r [] = 1 := rfl
@[simp, grind =] theorem wordMatrix_cons (r : ℝ) (s : BranchSymbol) (w : List BranchSymbol) :
    wordMatrix r (s :: w) = wordMatrix r w * bToBMatrix r s := rfl
/-- Matrix associated with a single-letter symbolic word. -/
@[grind =] theorem wordMatrix_singleton (r : ℝ) (s : BranchSymbol) :
    wordMatrix r [s] = bToBMatrix r s := by simp
@[simp, grind =] theorem wordMatrix_append (r : ℝ) (w₁ w₂ : List BranchSymbol) :
    wordMatrix r (w₁ ++ w₂) = wordMatrix r w₂ * wordMatrix r w₁ := by
  induction w₁ with
  | nil => simp
  | cons s w₁ ih => simp [ih, Matrix.mul_assoc]

/-- Open positive-quadrant cone on which $\mathfrak{P}_r$ acts linearly by the branch matrix
`bToBMatrix r s`. -/
def branchCone (r : ℝ) : BranchSymbol → Set (EuclideanSpace ℝ (Fin 3))
  | .one => { u | 0 < u 0 ∧ u 2 < 0 ∧ 0 < u 1 ∧ 0 < restitutionAlpha r * u 1 - u 0 }
  | .two => { u | 0 < u 0 ∧ u 2 < 0 ∧
      restitutionAlpha r * u 1 - u 0 < 0 ∧ 0 < restitutionAlpha r * u 1 - u 2 }
  | .three => { u | 0 < u 0 ∧ u 2 < 0 ∧ u 1 < 0 ∧ restitutionAlpha r * u 1 - u 2 < 0 }
theorem branchCone_def (r : ℝ) (s : BranchSymbol) : branchCone r s = match s with
    | .one => { u | 0 < u 0 ∧ u 2 < 0 ∧ 0 < u 1 ∧ 0 < restitutionAlpha r * u 1 - u 0 }
    | .two => { u | 0 < u 0 ∧ u 2 < 0 ∧
        restitutionAlpha r * u 1 - u 0 < 0 ∧ 0 < restitutionAlpha r * u 1 - u 2 }
    | .three => { u | 0 < u 0 ∧ u 2 < 0 ∧ u 1 < 0 ∧ restitutionAlpha r * u 1 - u 2 < 0 } := rfl
@[simp, grind =] theorem mem_branchCone_one_iff (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ branchCone r .one ↔
      0 < u 0 ∧ u 2 < 0 ∧ 0 < u 1 ∧ 0 < restitutionAlpha r * u 1 - u 0 := Iff.rfl
@[simp, grind =] theorem mem_branchCone_two_iff (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ branchCone r .two ↔ 0 < u 0 ∧ u 2 < 0 ∧
      restitutionAlpha r * u 1 - u 0 < 0 ∧ 0 < restitutionAlpha r * u 1 - u 2 := Iff.rfl
@[simp, grind =] theorem mem_branchCone_three_iff (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ branchCone r .three ↔
      0 < u 0 ∧ u 2 < 0 ∧ u 1 < 0 ∧ restitutionAlpha r * u 1 - u 2 < 0 := Iff.rfl

/-- Every open branch cone lies inside `openQuadrantCone`. -/
theorem branchCone_subset_openQuadrantCone (r : ℝ) (s : BranchSymbol) :
    branchCone r s ⊆ openQuadrantCone := fun _ hu ↦ by cases s <;> exact ⟨hu.1, hu.2.1⟩

/-- Pairwise disjointness of the three open branch cones `branchCone r s`. -/
theorem disjoint_branchCone {r : ℝ} {s₁ s₂ : BranchSymbol} (hne : s₁ ≠ s₂) :
    Disjoint (branchCone r s₁) (branchCone r s₂) := by
  rw [Set.disjoint_left]; intro u hu₁ hu₂
  cases s₁ <;> cases s₂ <;>
    first | exact hne rfl | linarith [hu₁.2.2.1, hu₁.2.2.2, hu₂.2.2.1, hu₂.2.2.2]

/-- The indexed family `branchCone r` is pairwise disjoint. -/
theorem pairwise_disjoint_branchCone (r : ℝ) :
    Pairwise (Function.onFun Disjoint (branchCone r)) := fun _ _ hne ↦ disjoint_branchCone hne

private lemma continuous_coord (i : Fin 3) :
    Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- Each branch cone `branchCone r s` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_branchCone (r : ℝ) (s : BranchSymbol) : IsOpen (branchCone r s) := by
  have c0 := continuous_coord 0; have c1 := continuous_coord 1; have c2 := continuous_coord 2
  cases s
  · exact (isOpen_lt continuous_const c0).inter <| (isOpen_lt c2 continuous_const).inter <|
      (isOpen_lt continuous_const c1).inter <|
      isOpen_lt continuous_const ((continuous_const.mul c1).sub c0)
  · exact (isOpen_lt continuous_const c0).inter <| (isOpen_lt c2 continuous_const).inter <|
      (isOpen_lt ((continuous_const.mul c1).sub c0) continuous_const).inter <|
      isOpen_lt continuous_const ((continuous_const.mul c1).sub c2)
  · exact (isOpen_lt continuous_const c0).inter <| (isOpen_lt c2 continuous_const).inter <|
      (isOpen_lt c1 continuous_const).inter <|
      isOpen_lt ((continuous_const.mul c1).sub c2) continuous_const

/-- Positive scalar invariance of each open branch cone `branchCone r s`. -/
theorem smul_mem_branchCone {r c : ℝ} {s : BranchSymbol} {u : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 < c) (hu : u ∈ branchCone r s) : c • u ∈ branchCone r s := by
  have hsub (i : Fin 3) :
      restitutionAlpha r * (c • u) 1 - (c • u) i = c * (restitutionAlpha r * u 1 - u i) := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
  cases s
  · rcases hu with ⟨h0, h2, h1, hα⟩
    exact ⟨mul_pos hc h0, mul_neg_of_pos_of_neg hc h2, mul_pos hc h1,
      by rw [hsub 0]; exact mul_pos hc hα⟩
  · rcases hu with ⟨h0, h2, hα0, hα2⟩
    exact ⟨mul_pos hc h0, mul_neg_of_pos_of_neg hc h2,
      by rw [hsub 0]; exact mul_neg_of_pos_of_neg hc hα0,
      by rw [hsub 2]; exact mul_pos hc hα2⟩
  · rcases hu with ⟨h0, h2, h1, hα⟩
    exact ⟨mul_pos hc h0, mul_neg_of_pos_of_neg hc h2, mul_neg_of_pos_of_neg hc h1,
      by rw [hsub 2]; exact mul_neg_of_pos_of_neg hc hα⟩

/-! ### Canonical orientation, piecewise linear lift, and projective descent -/

/-- Canonical antipodal representative of $u \in \mathbb{R}^3$, choosing the representative in the
positive-first-coordinate half-space (with lexicographic tie-breaking on $u_0 = 0$) so that
`orientVec (-u) = orientVec u` for every $u$. -/
def orientVec (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if u 0 < 0 ∨ (u 0 = 0 ∧ 0 < u 2) ∨ (u 0 = 0 ∧ u 2 = 0 ∧ u 1 < 0) then -u else u
theorem orientVec_def (u : EuclideanSpace ℝ (Fin 3)) : orientVec u =
    if u 0 < 0 ∨ (u 0 = 0 ∧ 0 < u 2) ∨ (u 0 = 0 ∧ u 2 = 0 ∧ u 1 < 0) then -u else u := rfl

private abbrev orientNegCond (u : EuclideanSpace ℝ (Fin 3)) : Prop :=
  u 0 < 0 ∨ (u 0 = 0 ∧ 0 < u 2) ∨ (u 0 = 0 ∧ u 2 = 0 ∧ u 1 < 0)

private lemma not_orientNegCond_and_neg (u : EuclideanSpace ℝ (Fin 3)) :
    ¬ (orientNegCond u ∧ orientNegCond (-u)) := by
  rintro ⟨h1, h2⟩; simp only [orientNegCond, WithLp.ofLp_neg, Pi.neg_apply] at h1 h2
  rcases h1 with h | ⟨h0, h⟩ | ⟨h0, h2', h⟩ <;>
    rcases h2 with g | ⟨g0, g⟩ | ⟨g0, g2, g⟩ <;> linarith

private lemma eq_zero_of_not_orientNegCond {u : EuclideanSpace ℝ (Fin 3)}
    (h1 : ¬ orientNegCond u) (h2 : ¬ orientNegCond (-u)) : u = 0 := by
  simp only [orientNegCond, WithLp.ofLp_neg, Pi.neg_apply] at h1 h2; push Not at h1 h2
  have x0 : u 0 = 0 := by linarith [h1.1, h2.1]
  have x2 : u 2 = 0 := by linarith [h1.2.1 x0, h2.2.1 (neg_eq_zero.mpr x0)]
  have x1 : u 1 = 0 := by
    linarith [h1.2.2 x0 x2, h2.2.2 (neg_eq_zero.mpr x0) (neg_eq_zero.mpr x2)]
  exact vec3_ext x0 x1 x2

@[simp, grind =] theorem orientVec_zero : orientVec 0 = 0 := by simp [orientVec]

/-- Antipodal invariance `orientVec (-u) = orientVec u`. -/
@[simp, grind =] theorem orientVec_neg (u : EuclideanSpace ℝ (Fin 3)) :
    orientVec (-u) = orientVec u := by
  by_cases h1 : orientNegCond (-u) <;> by_cases h2 : orientNegCond u
  · exact absurd ⟨h2, h1⟩ (not_orientNegCond_and_neg u)
  · change (if orientNegCond (-u) then -(-u) else -u) = if orientNegCond u then -u else u
    simp [h1, h2]
  · change (if orientNegCond (-u) then -(-u) else -u) = if orientNegCond u then -u else u
    simp [h1, h2]
  · simp [eq_zero_of_not_orientNegCond h2 h1]

/-- Vectors with positive first coordinate are fixed by `orientVec`. -/
theorem orientVec_eq_self_of_pos {u : EuclideanSpace ℝ (Fin 3)} (hu : 0 < u 0) :
    orientVec u = u := by simp [orientVec, hu.not_gt, hu.ne']
/-- When $u_0 \neq 0$, `orientVec u` reduces to negating $u$ if and only if $u_0 < 0$. -/
theorem orientVec_eq_ite_of_ne_zero {u : EuclideanSpace ℝ (Fin 3)} (hu : u 0 ≠ 0) :
    orientVec u = if u 0 < 0 then -u else u := by simp [orientVec, hu]

private lemma orientNegCond_smul_of_pos {c : ℝ} (hc : 0 < c) (u : EuclideanSpace ℝ (Fin 3)) :
    orientNegCond (c • u) ↔ orientNegCond u := by
  simp only [orientNegCond, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
    hc.ne', false_or]
  constructor <;> rintro (h | ⟨h0, h⟩ | ⟨h0, h2, h⟩)
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl ⟨h0, by nlinarith⟩)
  · exact Or.inr (Or.inr ⟨h0, h2, by nlinarith⟩)
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl ⟨h0, by nlinarith⟩)
  · exact Or.inr (Or.inr ⟨h0, h2, by nlinarith⟩)

private lemma orientVec_smul_of_pos {c : ℝ} (hc : 0 < c) (u : EuclideanSpace ℝ (Fin 3)) :
    orientVec (c • u) = c • orientVec u := by
  change (if orientNegCond (c • u) then -(c • u) else c • u) =
    c • (if orientNegCond u then -u else u)
  by_cases h : orientNegCond u
  · have h' : orientNegCond (c • u) := (orientNegCond_smul_of_pos hc u).mpr h; simp [h, h']
  · have h' : ¬ orientNegCond (c • u) := mt (orientNegCond_smul_of_pos hc u).mp h; simp [h, h']

/-- Homogeneous scaling law `orientVec (c • u) = |c| • orientVec u`. -/
@[simp, grind =] theorem orientVec_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    orientVec (c • u) = |c| • orientVec u := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · calc
      orientVec (c • u) = orientVec (-((-c) • u)) := by rw [neg_smul, neg_neg]
      _ = orientVec ((-c) • u) := orientVec_neg _
      _ = (-c) • orientVec u := orientVec_smul_of_pos (neg_pos.mpr hc) u
      _ = |c| • orientVec u := by rw [abs_of_neg hc]
  · simp
  · rw [orientVec_smul_of_pos hc u, abs_of_pos hc]
@[simp, grind =] theorem orientVec_orientVec (u : EuclideanSpace ℝ (Fin 3)) :
    orientVec (orientVec u) = orientVec u := by
  by_cases h : orientNegCond u
  · have heq : orientVec u = -u := by
      change (if orientNegCond u then -u else u) = -u; simp [h]
    rw [heq, orientVec_neg, ← heq]
  · have heq : orientVec u = u := by
      change (if orientNegCond u then -u else u) = u; simp [h]
    rw [heq]; exact heq
@[simp, grind =] theorem norm_orientVec (u : EuclideanSpace ℝ (Fin 3)) :
    ‖orientVec u‖ = ‖u‖ := by rw [orientVec_def]; split_ifs <;> simp
@[simp, grind =] theorem orientVec_eq_zero_iff (u : EuclideanSpace ℝ (Fin 3)) :
    orientVec u = 0 ↔ u = 0 := by rw [← norm_eq_zero, norm_orientVec, norm_eq_zero]

/-- Canonical orientation maps `billiardDomainX` into `posBilliardDomainX`. -/
theorem orientVec_mem_posBilliardDomainX {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ billiardDomainX) : orientVec u ∈ posBilliardDomainX := by
  rw [mem_billiardDomainX_iff] at hu; rw [mem_posBilliardDomainX_iff, norm_orientVec]
  refine ⟨hu.1, ?_⟩
  change (if orientNegCond u then -u else u) 0 ≥ 0 ∧ (if orientNegCond u then -u else u) 2 ≤ 0
  split_ifs with h
  · simp only [WithLp.ofLp_neg, Pi.neg_apply, ge_iff_le, Left.nonneg_neg_iff, Left.neg_nonpos_iff]
    rcases hu.2 with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · rcases h with h0 | ⟨hx0, hz0⟩ | ⟨hx0, hz0, _⟩ <;> exact ⟨by linarith, by linarith⟩
    · exact ⟨hx, hz⟩
  · simp only [orientNegCond] at h; push Not at h
    rcases hu.2 with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · exact ⟨hx, hz⟩
    · have hx0 : u 0 = 0 := by linarith [h.1]
      exact ⟨by linarith, h.2.1 hx0⟩

/-- On angular initial data with $\theta \in (0, \pi / 2)$ and $\varphi \in (0, \pi)$, the
quadrant-oriented normal `orientVec (p_0 ∧ q_0)` equals `-(p_0 ∧ q_0)` and its velocity-angle
cosine `velCosPhi` recovers $\cos\varphi$. -/
theorem velCosPhi_orientVec_initAngle {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    velCosPhi (orientVec (euclidCross (initPosAngle θ) (initVelAngle θ φ))) = Real.cos φ := by
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo hφ
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  set w := euclidCross (initPosAngle θ) (initVelAngle θ φ)
  have hw : w = vec3Mk (-Real.sin φ * Real.cos θ) (Real.cos φ) (Real.sin φ * Real.sin θ) :=
    euclidCross_initPosAngle_initVelAngle θ φ
  have hw0 : w 0 < 0 := by rw [hw, vec3Mk_apply_zero]; nlinarith
  have horient : orientVec w = -w := by rw [orientVec_eq_ite_of_ne_zero hw0.ne]; simp [hw0]
  have hpos : 0 < (-w) 0 ^ 2 + (-w) 2 ^ 2 := by
    have hsum : (-w) 0 ^ 2 + (-w) 2 ^ 2 = Real.sin φ ^ 2 := by
      rw [hw]; simp only [vec3Mk_neg, vec3Mk_apply_zero, vec3Mk_apply_two]
      calc
        (-(-Real.sin φ * Real.cos θ)) ^ 2 + (-(Real.sin φ * Real.sin θ)) ^ 2 =
            Real.sin φ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = Real.sin φ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [hsum]; exact sq_pos_of_pos hsinφ
  have hnorm : ‖-w‖ = 1 := by
    have hsq : ‖-w‖ ^ 2 = 1 := by
      rw [norm_neg, norm_sq_eq_sum, hw]
      simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
      calc
        (-Real.sin φ * Real.cos θ) ^ 2 + Real.cos φ ^ 2 + (Real.sin φ * Real.sin θ) ^ 2 =
            Real.sin φ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + Real.cos φ ^ 2 := by ring
        _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (-w)]
  rw [horient, velCosPhi_eq_neg_div_norm hpos, hnorm, div_one, hw]; simp

/-- Symbolic branch selector associated with $u \in \mathbb{R}^3$ via its canonical representative
`orientVec u` (matching the branch selection of the piecewise linear algorithm). -/
def branchOf (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : BranchSymbol :=
  let u₀ := orientVec u
  if 0 < u₀ 1 ∧ 0 < restitutionAlpha r * u₀ 1 - u₀ 0 then .one
  else if u₀ 1 < 0 ∧ restitutionAlpha r * u₀ 1 - u₀ 2 < 0 then .three else .two
theorem branchOf_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : branchOf r u =
    let u₀ := orientVec u
    if 0 < u₀ 1 ∧ 0 < restitutionAlpha r * u₀ 1 - u₀ 0 then .one
    else if u₀ 1 < 0 ∧ restitutionAlpha r * u₀ 1 - u₀ 2 < 0 then .three else .two := rfl
@[simp, grind =] theorem branchOf_neg (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    branchOf r (-u) = branchOf r u := by simp [branchOf]
@[simp, grind =] theorem branchOf_orientVec (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    branchOf r (orientVec u) = branchOf r u := by simp [branchOf]

/-- Nonzero scalar invariance of the symbolic branch selector `branchOf`. -/
theorem branchOf_smul_of_ne_zero (r : ℝ) {c : ℝ} (hc : c ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) : branchOf r (c • u) = branchOf r u := by
  have habs : 0 < |c| := abs_pos.mpr hc
  have hA (v : EuclideanSpace ℝ (Fin 3)) :
      (0 < (|c| • v) 1 ∧ 0 < restitutionAlpha r * (|c| • v) 1 - (|c| • v) 0) ↔
        (0 < v 1 ∧ 0 < restitutionAlpha r * v 1 - v 0) := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hB (v : EuclideanSpace ℝ (Fin 3)) :
      ((|c| • v) 1 < 0 ∧ restitutionAlpha r * (|c| • v) 1 - (|c| • v) 2 < 0) ↔
        (v 1 < 0 ∧ restitutionAlpha r * v 1 - v 2 < 0) := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  simp only [branchOf, orientVec_smul, hA, hB]

/-- On each open branch cone `branchCone r s`, `branchOf r` selects `s`. -/
theorem branchOf_eq_of_mem_branchCone {r : ℝ} {s : BranchSymbol}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ branchCone r s) : branchOf r u = s := by
  have hu0 : orientVec u = u :=
    orientVec_eq_self_of_pos (branchCone_subset_openQuadrantCone r s hu).1
  rw [branchOf_def]; dsimp only; rw [hu0]
  cases s <;> split_ifs with h1 h3
  · rfl
  · exact absurd ⟨hu.2.2.1, hu.2.2.2⟩ h1
  · exact absurd ⟨hu.2.2.1, hu.2.2.2⟩ h1
  · linarith [hu.2.2.1, h1.2]
  · linarith [hu.2.2.2, h3.2]
  · rfl
  · linarith [hu.2.2.1, h1.1]
  · rfl
  · exact absurd ⟨hu.2.2.1, hu.2.2.2⟩ h3

/-- Unoriented quadrant piecewise linear $\mathfrak{b}$-to-$\mathfrak{b}$ map applying
`bToBMatrix r (branchOf r u)` directly to `u`. -/
def quadrantPiecewiseBToB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := matAct (bToBMatrix r (branchOf r u)) u
theorem quadrantPiecewiseBToB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    quadrantPiecewiseBToB r u = matAct (bToBMatrix r (branchOf r u)) u := rfl

/-- Piecewise linear $\mathfrak{b}$-to-$\mathfrak{b}$ map $\mathfrak{P}_r : \mathbb{R}^3 \to
\mathbb{R}^3$, extended to all of $\mathbb{R}^3$ via canonical antipodal orientation `orientVec`. -/
def piecewiseBToB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let u₀ := orientVec u; matAct (bToBMatrix r (branchOf r u₀)) u₀
theorem piecewiseBToB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    piecewiseBToB r u =
      let u₀ := orientVec u; matAct (bToBMatrix r (branchOf r u₀)) u₀ := rfl

/-- `piecewiseBToB` factors through `orientVec` followed by `quadrantPiecewiseBToB`. -/
theorem piecewiseBToB_eq_quadrantPiecewiseBToB_orientVec (r : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    piecewiseBToB r u = quadrantPiecewiseBToB r (orientVec u) := rfl

/-- On each open branch cone `branchCone r s`, `piecewiseBToB r` acts by the matrix
`bToBMatrix r s`. -/
theorem piecewiseBToB_eq_matAct_of_mem_branchCone {r : ℝ} {s : BranchSymbol}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ branchCone r s) :
    piecewiseBToB r u = matAct (bToBMatrix r s) u := by
  have hu0 : orientVec u = u :=
    orientVec_eq_self_of_pos (branchCone_subset_openQuadrantCone r s hu).1
  rw [piecewiseBToB_def]; dsimp only; rw [hu0, branchOf_eq_of_mem_branchCone hu]
@[simp, grind =] theorem piecewiseBToB_zero (r : ℝ) : piecewiseBToB r 0 = 0 := by
  simp [piecewiseBToB]
@[simp, grind =] theorem piecewiseBToB_neg (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    piecewiseBToB r (-u) = piecewiseBToB r u := by simp [piecewiseBToB]
@[simp, grind =] theorem piecewiseBToB_orientVec (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    piecewiseBToB r (orientVec u) = piecewiseBToB r u := by simp [piecewiseBToB]

/-- Homogeneous absolute-scaling law $\mathfrak{P}_r(c u) = |c| \mathfrak{P}_r(u)$. -/
@[simp, grind =] theorem piecewiseBToB_smul (r c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    piecewiseBToB r (c • u) = |c| • piecewiseBToB r u := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [piecewiseBToB_def, piecewiseBToB_def]; dsimp only
    rw [orientVec_smul, branchOf_smul_of_ne_zero r (abs_ne_zero.mpr hc), matAct_smul]

/-- For $r \neq 0$, `piecewiseBToB r` maps nonzero vectors to nonzero vectors. -/
theorem piecewiseBToB_ne_zero {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : r ≠ 0) (hu : u ≠ 0) : piecewiseBToB r u ≠ 0 :=
  matAct_ne_zero_of_det_ne_zero (det_bToBMatrix_ne_zero hr _)
    ((orientVec_eq_zero_iff u).not.mpr hu)

/-- For $0 < r$, `piecewiseBToB r` maps every open branch cone `branchCone r s` into
`openQuadrantCone`. -/
theorem piecewiseBToB_mem_openQuadrantCone_of_mem_branchCone {r : ℝ} {s : BranchSymbol}
    {u : EuclideanSpace ℝ (Fin 3)} (hr : 0 < r) (hu : u ∈ branchCone r s) :
    piecewiseBToB r u ∈ openQuadrantCone := by
  rw [piecewiseBToB_eq_matAct_of_mem_branchCone hu, mem_openQuadrantCone_iff]
  cases s
  · rw [bToBMatrix_one, matAct_bToBMatrix1]
    exact ⟨mul_pos hr hu.2.2.2, mul_neg_of_pos_of_neg (sq_pos_of_pos hr) hu.2.1⟩
  · rw [bToBMatrix_two, matAct_bToBMatrix2, vec3Mk_apply_zero, vec3Mk_apply_two]
    exact ⟨by nlinarith [hu.2.2.1], by nlinarith [hu.2.2.2]⟩
  · rw [bToBMatrix_three, matAct_bToBMatrix3]
    exact ⟨mul_pos (sq_pos_of_pos hr) hu.1, mul_neg_of_pos_of_neg hr hu.2.2.2⟩

/-- For $0 \leq r$, `piecewiseBToB r` preserves `quadrantCone` whenever
`orientVec u ∈ quadrantCone` (in particular for all $u \in X$). -/
theorem piecewiseBToB_mem_quadrantCone {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 ≤ r) (hu : orientVec u ∈ quadrantCone) : piecewiseBToB r u ∈ quadrantCone := by
  set u₀ := orientVec u
  have hα : 0 < restitutionAlpha r := restitutionAlpha_pos (by linarith)
  rw [piecewiseBToB_def]; dsimp only [u₀]; rw [branchOf_def]; dsimp only; rw [orientVec_orientVec]
  split_ifs with h1 h3
  · rw [bToBMatrix_one, matAct_bToBMatrix1, mem_quadrantCone_iff]
    exact ⟨mul_nonneg hr h1.2.le, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hu.2⟩
  · rw [bToBMatrix_three, matAct_bToBMatrix3, mem_quadrantCone_iff]
    exact ⟨mul_nonneg (sq_nonneg r) hu.1, mul_nonpos_of_nonneg_of_nonpos hr h3.2.le⟩
  · rw [bToBMatrix_two, matAct_bToBMatrix2, mem_quadrantCone_iff, vec3Mk_apply_zero,
      vec3Mk_apply_two]
    have hle0 : restitutionAlpha r * u₀ 1 - u₀ 0 ≤ 0 := by
      rcases le_or_gt (u₀ 1) 0 with hy | hy
      · nlinarith [hu.1]
      · exact le_of_not_gt fun hpos ↦ h1 ⟨hy, hpos⟩
    have hge2 : 0 ≤ restitutionAlpha r * u₀ 1 - u₀ 2 := by
      rcases le_or_gt 0 (u₀ 1) with hy | hy
      · nlinarith [hu.2]
      · exact le_of_not_gt fun hneg ↦ h3 ⟨hy, hneg⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Normalized spherical $\mathfrak{b}$-to-$\mathfrak{b}$ map
$\widehat{\mathfrak{P}}_r(u) = \mathfrak{P}_r(u) / \|\mathfrak{P}_r(u)\|$. -/
def sphericalBToB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖piecewiseBToB r u‖⁻¹ • piecewiseBToB r u

theorem sphericalBToB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    sphericalBToB r u = ‖piecewiseBToB r u‖⁻¹ • piecewiseBToB r u := rfl

@[simp, grind =] theorem sphericalBToB_zero (r : ℝ) : sphericalBToB r 0 = 0 := by
  simp [sphericalBToB]
@[simp, grind =] theorem sphericalBToB_neg (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    sphericalBToB r (-u) = sphericalBToB r u := by simp [sphericalBToB]
@[simp, grind =] theorem sphericalBToB_orientVec (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    sphericalBToB r (orientVec u) = sphericalBToB r u := by simp [sphericalBToB]

/-- Projective scale invariance $\widehat{\mathfrak{P}}_r(c u) = \widehat{\mathfrak{P}}_r(u)$ for
all $c \neq 0$. -/
theorem sphericalBToB_smul_of_ne_zero (r : ℝ) {c : ℝ} (hc : c ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) : sphericalBToB r (c • u) = sphericalBToB r u := by
  have habs : 0 < |c| := abs_pos.mpr hc
  rw [sphericalBToB_def, sphericalBToB_def, piecewiseBToB_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos habs, mul_inv, smul_smul]; congr 1; field_simp [habs.ne']

/-- For $r \neq 0$ and $u \neq 0$, `sphericalBToB r u` has unit Euclidean norm. -/
theorem norm_sphericalBToB {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : r ≠ 0) (hu : u ≠ 0) : ‖sphericalBToB r u‖ = 1 := by
  have hnorm : 0 < ‖piecewiseBToB r u‖ := norm_pos_iff.mpr (piecewiseBToB_ne_zero hr hu)
  rw [sphericalBToB_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
    inv_mul_cancel₀ hnorm.ne']

/-- For $r \neq 0$ and $u \neq 0$, `sphericalBToB r u` is nonzero. -/
theorem sphericalBToB_ne_zero {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : r ≠ 0) (hu : u ≠ 0) : sphericalBToB r u ≠ 0 := by
  rw [← norm_pos_iff, norm_sphericalBToB hr hu]; exact zero_lt_one

/-- For $0 < r$, `sphericalBToB r` maps `billiardDomainX` into `posBilliardDomainX`. -/
theorem sphericalBToB_mem_posBilliardDomainX {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hu : u ∈ billiardDomainX) : sphericalBToB r u ∈ posBilliardDomainX := by
  have hu_ne : u ≠ 0 := by
    rw [← norm_pos_iff, (mem_billiardDomainX_iff u).mp hu |>.1]; exact zero_lt_one
  have hp : piecewiseBToB r u ∈ quadrantCone :=
    piecewiseBToB_mem_quadrantCone hr.le (orientVec_mem_posBilliardDomainX hu).2
  have hc : 0 ≤ ‖piecewiseBToB r u‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rw [mem_posBilliardDomainX_iff, sphericalBToB_def]
  exact ⟨by rw [← sphericalBToB_def]; exact norm_sphericalBToB hr.ne' hu_ne,
    mul_nonneg hc hp.1, mul_nonpos_of_nonneg_of_nonpos hc hp.2⟩

/-- For $0 < r$, `billiardDomainX` is forward-invariant under `sphericalBToB r`. -/
theorem sphericalBToB_mem_billiardDomainX {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hu : u ∈ billiardDomainX) : sphericalBToB r u ∈ billiardDomainX :=
  posBilliardDomainX_subset_billiardDomainX (sphericalBToB_mem_posBilliardDomainX hr hu)

/-- Descent of $\widehat{\mathfrak{P}}_r$ to the real projective plane
$\mathbb{P}_2(\mathbb{R})$ for $r \neq 0$. -/
def projBToB (r : ℝ) (hr : r ≠ 0) :
    ℙ ℝ (EuclideanSpace ℝ (Fin 3)) → ℙ ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Projectivization.lift
    (fun v ↦ Projectivization.mk ℝ (piecewiseBToB r v.1) (piecewiseBToB_ne_zero hr v.2))
    (fun a b t hab ↦ (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
      ⟨|t|, by rw [hab, piecewiseBToB_smul]⟩)
theorem projBToB_def (r : ℝ) (hr : r ≠ 0) (x : ℙ ℝ (EuclideanSpace ℝ (Fin 3))) :
    projBToB r hr x = Projectivization.lift
      (fun v ↦ Projectivization.mk ℝ (piecewiseBToB r v.1) (piecewiseBToB_ne_zero hr v.2))
      (fun a b t hab ↦ (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        ⟨|t|, by rw [hab, piecewiseBToB_smul]⟩) x := rfl
@[simp, grind =] theorem projBToB_mk (r : ℝ) (hr : r ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    projBToB r hr (Projectivization.mk ℝ u hu) =
      Projectivization.mk ℝ (piecewiseBToB r u) (piecewiseBToB_ne_zero hr hu) := rfl

/-- On projective classes, `projBToB` agrees with the projectivization of `sphericalBToB`. -/
theorem projBToB_mk_eq_mk_spherical (r : ℝ) (hr : r ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    projBToB r hr (Projectivization.mk ℝ u hu) =
      Projectivization.mk ℝ (sphericalBToB r u) (sphericalBToB_ne_zero hr hu) := by
  rw [projBToB_mk, Projectivization.mk_eq_mk_iff']
  have hn : ‖piecewiseBToB r u‖ ≠ 0 := norm_ne_zero_iff.mpr (piecewiseBToB_ne_zero hr hu)
  exact ⟨‖piecewiseBToB r u‖, by rw [sphericalBToB_def, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

/-! ### Symbolic dynamics and two-dimensional strip representation -/

/-- Symbolic itinerary $k \mapsto \mathrm{branchOf}\,r\,(\widehat{\mathfrak{P}}_r^k(u))$ of an
initial vector $u \in \mathbb{R}^3$. -/
def itinerary (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ) : BranchSymbol :=
  branchOf r ((sphericalBToB r)^[k] u)
theorem itinerary_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    itinerary r u k = branchOf r ((sphericalBToB r)^[k] u) := rfl

/-- Symbolic cylinder $[w_0 \ldots w_{n-1}] \subseteq X$ of points whose oriented spherical
iterates follow the open branch cones `branchCone r (w[k])` for $0 \leq k < |w|$. -/
def symbolicCylinder (r : ℝ) (w : List BranchSymbol) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u ∈ billiardDomainX |
    ∀ k (hk : k < w.length), orientVec ((sphericalBToB r)^[k] u) ∈ branchCone r (w[k]'hk) }
theorem symbolicCylinder_def (r : ℝ) (w : List BranchSymbol) :
    symbolicCylinder r w = { u ∈ billiardDomainX | ∀ k (hk : k < w.length),
      orientVec ((sphericalBToB r)^[k] u) ∈ branchCone r (w[k]'hk) } := rfl
@[simp, grind =] theorem mem_symbolicCylinder_iff (r : ℝ) (w : List BranchSymbol)
    (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ symbolicCylinder r w ↔ u ∈ billiardDomainX ∧
      ∀ k (hk : k < w.length), orientVec ((sphericalBToB r)^[k] u) ∈ branchCone r (w[k]'hk) :=
  Iff.rfl

/-- Unnormalized cone-itinerary predicate stating that the first $|w|$ iterates of
`piecewiseBToB r` starting at $u$ remain inside the open branch cones `branchCone r (w[k])`. -/
def FollowsWord (r : ℝ) (w : List BranchSymbol) (u : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ k (hk : k < w.length), (piecewiseBToB r)^[k] u ∈ branchCone r (w[k]'hk)
theorem followsWord_def (r : ℝ) (w : List BranchSymbol) (u : EuclideanSpace ℝ (Fin 3)) :
    FollowsWord r w u ↔
      ∀ k (hk : k < w.length), (piecewiseBToB r)^[k] u ∈ branchCone r (w[k]'hk) := Iff.rfl
@[simp] theorem followsWord_nil (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : FollowsWord r [] u :=
  fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
@[simp, grind =] theorem followsWord_cons_iff (r : ℝ) (s : BranchSymbol) (w : List BranchSymbol)
    (u : EuclideanSpace ℝ (Fin 3)) :
    FollowsWord r (s :: w) u ↔ u ∈ branchCone r s ∧ FollowsWord r w (piecewiseBToB r u) := by
  refine ⟨fun h ↦ ⟨h 0 (Nat.zero_lt_succ _), fun k hk ↦ ?_⟩, fun ⟨h0, hw⟩ k hk ↦ ?_⟩
  · simpa [Function.iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)
  · cases k with
    | zero => exact h0
    | succ k => simpa [Function.iterate_succ_apply] using hw k (Nat.lt_of_succ_lt_succ hk)

/-- Along any trajectory satisfying `FollowsWord r w u`, the $|w|$-th iterate of `piecewiseBToB r`
equals the linear action of `wordMatrix r w`. -/
theorem piecewiseBToB_iterate_of_followsWord {r : ℝ} {w : List BranchSymbol}
    {u : EuclideanSpace ℝ (Fin 3)} (hw : FollowsWord r w u) :
    (piecewiseBToB r)^[w.length] u = matAct (wordMatrix r w) u := by
  induction w generalizing u with
  | nil => simp
  | cons s w ih =>
      rw [followsWord_cons_iff] at hw
      rw [List.length_cons, Function.iterate_succ_apply, ih hw.2,
        piecewiseBToB_eq_matAct_of_mem_branchCone hw.1, wordMatrix_cons, matAct_mul]

/-- Every positive iterate of `sphericalBToB r` coincides with the normalization of the
corresponding iterate of `piecewiseBToB r`. -/
theorem sphericalBToB_iterate_of_ne_zero (r : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {k : ℕ} (hk : k ≠ 0) :
    (sphericalBToB r)^[k] u = ‖(piecewiseBToB r)^[k] u‖⁻¹ • (piecewiseBToB r)^[k] u := by
  induction k with
  | zero => exact absurd rfl hk
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm; · rfl
      rw [Function.iterate_succ_apply' (sphericalBToB r), ih hm,
        Function.iterate_succ_apply' (piecewiseBToB r)]
      set v := (piecewiseBToB r)^[m] u
      by_cases hv : v = 0; · simp [hv]
      rw [sphericalBToB_smul_of_ne_zero r (inv_ne_zero (norm_ne_zero_iff.mpr hv)) v,
        sphericalBToB_def]

/-- For unit vectors $\|u\| = 1$, every iterate $k \in \mathbb{N}$ of `sphericalBToB r` equals the
normalization of the $k$-th iterate of `piecewiseBToB r`. -/
theorem sphericalBToB_iterate_of_norm_eq_one (r : ℝ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (k : ℕ) :
    (sphericalBToB r)^[k] u = ‖(piecewiseBToB r)^[k] u‖⁻¹ • (piecewiseBToB r)^[k] u := by
  rcases eq_or_ne k 0 with rfl | hk; · simp [hu]
  exact sphericalBToB_iterate_of_ne_zero r u hk

/-- Along any nonempty word $w \neq []$ with `FollowsWord r w u`, the $|w|$-th iterate of
`sphericalBToB r` is the normalization of `matAct (wordMatrix r w) u`. -/
theorem sphericalBToB_iterate_of_followsWord_ne_nil {r : ℝ} {w : List BranchSymbol}
    {u : EuclideanSpace ℝ (Fin 3)} (hw_ne : w ≠ []) (hw : FollowsWord r w u) :
    (sphericalBToB r)^[w.length] u =
      ‖matAct (wordMatrix r w) u‖⁻¹ • matAct (wordMatrix r w) u := by
  rw [sphericalBToB_iterate_of_ne_zero r u (List.length_pos_iff.mpr hw_ne).ne',
    piecewiseBToB_iterate_of_followsWord hw]

/-- Along any word $w$ with `FollowsWord r w u` starting at a unit vector $\|u\| = 1$, the
$|w|$-th iterate of `sphericalBToB r` is the normalization of `matAct (wordMatrix r w) u`. -/
theorem sphericalBToB_iterate_of_followsWord {r : ℝ} {w : List BranchSymbol}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hw : FollowsWord r w u) :
    (sphericalBToB r)^[w.length] u =
      ‖matAct (wordMatrix r w) u‖⁻¹ • matAct (wordMatrix r w) u := by
  rw [sphericalBToB_iterate_of_norm_eq_one r hu w.length, piecewiseBToB_iterate_of_followsWord hw]

/-- Equivalence between `symbolicCylinder r w` and `FollowsWord r w (orientVec u)` when $0 < r$. -/
theorem mem_symbolicCylinder_iff_followsWord {r : ℝ} (hr : 0 < r) (w : List BranchSymbol)
    (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ symbolicCylinder r w ↔ u ∈ billiardDomainX ∧ FollowsWord r w (orientVec u) := by
  refine and_congr_right fun huX ↦ ?_
  have hu_norm : ‖orientVec u‖ = 1 := by
    rw [norm_orientVec]; exact (mem_billiardDomainX_iff u).mp huX |>.1
  have hu_ne : orientVec u ≠ 0 := by rw [← norm_pos_iff, hu_norm]; exact zero_lt_one
  have hiter_eq (k : ℕ) : orientVec ((sphericalBToB r)^[k] u) =
      orientVec (‖(piecewiseBToB r)^[k] (orientVec u)‖⁻¹ •
        (piecewiseBToB r)^[k] (orientVec u)) := by
    cases k with
    | zero => simp [hu_norm]
    | succ m =>
        have hstep : (sphericalBToB r)^[m + 1] u = (sphericalBToB r)^[m + 1] (orientVec u) := by
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sphericalBToB_orientVec]
        rw [hstep, sphericalBToB_iterate_of_ne_zero r (orientVec u) (Nat.succ_ne_zero m)]
  have hp_ne (k : ℕ) : (piecewiseBToB r)^[k] (orientVec u) ≠ 0 := by
    induction k with
    | zero => exact hu_ne
    | succ k ih => rw [Function.iterate_succ_apply']; exact piecewiseBToB_ne_zero hr.ne' ih
  constructor
  · intro hcyl k hk
    induction k with
    | zero => simpa [hu_norm] using hcyl 0 hk
    | succ m ih =>
        have hopen : (piecewiseBToB r)^[m + 1] (orientVec u) ∈ openQuadrantCone := by
          rw [Function.iterate_succ_apply']
          exact piecewiseBToB_mem_openQuadrantCone_of_mem_branchCone hr (ih (Nat.lt_of_succ_lt hk))
        have hc : 0 < ‖(piecewiseBToB r)^[m + 1] (orientVec u)‖ := norm_pos_iff.mpr (hp_ne (m + 1))
        have hpos0 : 0 < (‖(piecewiseBToB r)^[m + 1] (orientVec u)‖⁻¹ •
            (piecewiseBToB r)^[m + 1] (orientVec u)) 0 := mul_pos (inv_pos.mpr hc) hopen.1
        have hstep := hcyl (m + 1) hk
        rw [hiter_eq (m + 1), orientVec_eq_self_of_pos hpos0] at hstep
        have hmul := smul_mem_branchCone hc hstep
        rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hmul
  · intro hfw k hk
    have hc : 0 < ‖(piecewiseBToB r)^[k] (orientVec u)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (hp_ne k))
    have hsmul := smul_mem_branchCone hc (hfw k hk)
    rw [hiter_eq k, orientVec_eq_self_of_pos (branchCone_subset_openQuadrantCone r _ hsmul).1]
    exact hsmul

/-- Planar strip coordinates $(w_1, w_2) = \frac{1}{u_0 - u_2}(u_1, u_0 + u_2)$ representing the
intersection of $\mathrm{Span}(u)$ with the affine plane $\{x - z = 1\}$. -/
def stripCoord (u : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  ((u 0 - u 2)⁻¹ * u 1, (u 0 - u 2)⁻¹ * (u 0 + u 2))
theorem stripCoord_def (u : EuclideanSpace ℝ (Fin 3)) :
    stripCoord u = ((u 0 - u 2)⁻¹ * u 1, (u 0 - u 2)⁻¹ * (u 0 + u 2)) := rfl
@[simp, grind =] theorem stripCoord_fst (u : EuclideanSpace ℝ (Fin 3)) :
    (stripCoord u).1 = (u 0 - u 2)⁻¹ * u 1 := rfl
@[simp, grind =] theorem stripCoord_snd (u : EuclideanSpace ℝ (Fin 3)) :
    (stripCoord u).2 = (u 0 - u 2)⁻¹ * (u 0 + u 2) := rfl

/-- Inverse parameterization lifting strip coordinates $(w_1, w_2) \in \mathbb{R}^2$ to the affine
slice $\{x - z = 1\} \subseteq \mathbb{R}^3$. -/
def fromStripCoord (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk ((1 + w.2) / 2) w.1 ((w.2 - 1) / 2)
theorem fromStripCoord_def (w : ℝ × ℝ) :
    fromStripCoord w = vec3Mk ((1 + w.2) / 2) w.1 ((w.2 - 1) / 2) := rfl
@[simp, grind =] theorem fromStripCoord_sub_zero_two (w : ℝ × ℝ) :
    fromStripCoord w 0 - fromStripCoord w 2 = 1 := by
  simp only [fromStripCoord, vec3Mk_apply_zero, vec3Mk_apply_two]; ring
@[simp, grind =] theorem stripCoord_fromStripCoord (w : ℝ × ℝ) :
    stripCoord (fromStripCoord w) = w := by
  ext <;> simp only [stripCoord, fromStripCoord, vec3Mk_apply_zero, vec3Mk_apply_one,
    vec3Mk_apply_two] <;> ring

/-- Whenever $u_0 - u_2 \neq 0$, `fromStripCoord (stripCoord u)` recovers the unique
representative $(u_0 - u_2)^{-1} u$ of $\mathrm{Span}(u)$ on $\{x - z = 1\}$. -/
theorem fromStripCoord_stripCoord {u : EuclideanSpace ℝ (Fin 3)} (hu : u 0 - u 2 ≠ 0) :
    fromStripCoord (stripCoord u) = (u 0 - u 2)⁻¹ • u := by
  apply vec3_ext <;>
    simp only [fromStripCoord, stripCoord, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
      PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu] <;> ring

/-- Projective scale invariance of `stripCoord`: `stripCoord (c • u) = stripCoord u` for
$c \neq 0$. -/
theorem stripCoord_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin 3)) :
    stripCoord (c • u) = stripCoord u := by
  by_cases hd : u 0 - u 2 = 0
  · have hcd : c * u 0 - c * u 2 = 0 := by linear_combination c * hd
    ext <;> simp [stripCoord, hd, hcd]
  · have hcd : c * u 0 - c * u 2 ≠ 0 :=
      fun h0 ↦ hd (mul_left_cancel₀ hc (by linear_combination h0))
    ext <;> simp only [stripCoord, PiLp.smul_apply, smul_eq_mul] <;> field_simp [hc, hd, hcd]

@[grind =] theorem fromStripCoord_mem_branchCone_one_iff (r : ℝ) (w : ℝ × ℝ) :
    fromStripCoord w ∈ branchCone r .one ↔
      w.2 ∈ Set.Ioo (-1) 1 ∧ 0 < w.1 ∧ w.2 < 2 * restitutionAlpha r * w.1 - 1 := by
  simp only [mem_branchCone_one_iff, fromStripCoord, vec3Mk_apply_zero, vec3Mk_apply_one,
    vec3Mk_apply_two, Set.mem_Ioo]
  exact ⟨fun ⟨h0, h2, h1, hα⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1, by linarith⟩,
    fun ⟨⟨h2l, h2u⟩, h1, hα⟩ ↦ ⟨by linarith, by linarith, h1, by linarith⟩⟩
@[grind =] theorem fromStripCoord_mem_branchCone_two_iff (r : ℝ) (w : ℝ × ℝ) :
    fromStripCoord w ∈ branchCone r .two ↔
      w.2 ∈ Set.Ioo (-1) 1 ∧
        2 * restitutionAlpha r * w.1 - 1 < w.2 ∧ w.2 < 2 * restitutionAlpha r * w.1 + 1 := by
  simp only [mem_branchCone_two_iff, fromStripCoord, vec3Mk_apply_zero, vec3Mk_apply_one,
    vec3Mk_apply_two, Set.mem_Ioo]
  exact ⟨fun ⟨h0, h2, hα0, hα2⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    fun ⟨⟨h2l, h2u⟩, hα0, hα2⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
@[grind =] theorem fromStripCoord_mem_branchCone_three_iff (r : ℝ) (w : ℝ × ℝ) :
    fromStripCoord w ∈ branchCone r .three ↔
      w.2 ∈ Set.Ioo (-1) 1 ∧ w.1 < 0 ∧ 2 * restitutionAlpha r * w.1 + 1 < w.2 := by
  simp only [mem_branchCone_three_iff, fromStripCoord, vec3Mk_apply_zero, vec3Mk_apply_one,
    vec3Mk_apply_two, Set.mem_Ioo]
  exact ⟨fun ⟨h0, h2, h1, hα⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1, by linarith⟩,
    fun ⟨⟨h2l, h2u⟩, h1, hα⟩ ↦ ⟨by linarith, by linarith, h1, by linarith⟩⟩


end

end Papers.arxiv_2512_24812
