module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17535.Recomputation

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Adaptive Octrees, Interpolation Check, and Projected Nonuniform Merging

Formalization under standard Lean axioms of the 3D adaptive octree spatial refinement,
parent-to-children Chebyshev interpolation check, 2:1 level restriction, and 4-to-1
Gauss--Legendre coarse-interface projected merging (`arXiv:2503.17535`, Section 4.2):

* **Adaptive octrees, `L_{8f1}` interpolation, and refinement check** (Section 4.2.1):
  `AdaptiveOctree` (`SemilatticeSup` union, `hasLeafAt`, `maxDepth`), `Box3D` (`boxSet`,
  `octantSubbox`, `octreeLeafBox`), `domainSupNorm`, `interpParentToChildren3D` (`L_{8f1}`),
  `IsLeafSufficientlyRefined` (`eq:refinement_check`, `x^3` witness), `IsTreeSufficientlyRefined`,
  and bounded `adaptiveRefine`.
* **2:1 restriction and 4-to-1 projected merge** (Sections 4.2.1, 4.2.3–4.2.4):
  `IsTwoToOneLevelRestricted`, `OctreeLeafNeighbor`, `IsTwoToOneLeafRestricted` (uniform, 2:1
  nonuniform, and non-2:1 witnesses), `glPanelProlong1To4_2D`, `glPanelProject4To1_2D`, and
  `projectedMergeSystem_iff_schurOutputs`.

## Source correspondence

* `hardware_acceleration.tex` (Section 4.2, `eq:refinement_check`,
  lines 279–361).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 3: Adaptive 3D Octrees, `L_{8f1}` Interpolation, and Refinement Criterion -/

/-- Equivalence between `Bool` and `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl
theorem boolEquivFin2_def (b : Bool) : boolEquivFin2 b = if b then 1 else 0 := rfl
@[simp, grind =] theorem boolEquivFin2_apply (b : Bool) :
    boolEquivFin2 b = if b then 1 else 0 := rfl

/-- Equivalence between 2D sub-panel quadrants `Bool × Bool` and `Fin 4`. -/
def quadrantEquiv : Bool × Bool ≃ Fin 4 :=
  ((boolEquivFin2.prodCongr boolEquivFin2).trans finProdFinEquiv).trans (finCongr (by decide))
theorem quadrantEquiv_def : quadrantEquiv =
    ((boolEquivFin2.prodCongr boolEquivFin2).trans finProdFinEquiv).trans
      (finCongr (by decide)) := rfl
@[simp, grind =] theorem quadrantEquiv_apply (bb : Bool × Bool) : quadrantEquiv bb =
    (((boolEquivFin2.prodCongr boolEquivFin2).trans finProdFinEquiv).trans
      (finCongr (by decide))) bb := rfl

/-- Equivalence between 3D octant bit triples `(Bool × Bool) × Bool` and `Fin 8`. -/
def octantEquiv : (Bool × Bool) × Bool ≃ Fin 8 :=
  ((quadrantEquiv.prodCongr boolEquivFin2).trans finProdFinEquiv).trans (finCongr (by decide))
theorem octantEquiv_def : octantEquiv =
    ((quadrantEquiv.prodCongr boolEquivFin2).trans finProdFinEquiv).trans
      (finCongr (by decide)) := rfl
@[simp, grind =] theorem octantEquiv_apply (bbb : (Bool × Bool) × Bool) : octantEquiv bbb =
    (((quadrantEquiv.prodCongr boolEquivFin2).trans finProdFinEquiv).trans
      (finCongr (by decide))) bbb := rfl

/-- Adaptive 3D octree spatial partition (`hardware_acceleration.tex:322-335`). -/
inductive AdaptiveOctree : Type where
  /-- Unsplit cubic leaf element. -/
  | leaf : AdaptiveOctree
  /-- Subdivided element with eight octant child subtrees. -/
  | branch : (Fin 8 → AdaptiveOctree) → AdaptiveOctree

/-- Number of leaves in an `AdaptiveOctree`. -/
def AdaptiveOctree.leafCount : AdaptiveOctree → ℕ
  | .leaf => 1
  | .branch children => ∑ o : Fin 8, (children o).leafCount
@[simp, grind =] theorem AdaptiveOctree.leafCount_leaf : AdaptiveOctree.leaf.leafCount = 1 := rfl
@[simp, grind =] theorem AdaptiveOctree.leafCount_branch (children : Fin 8 → AdaptiveOctree) :
    (AdaptiveOctree.branch children).leafCount = ∑ o : Fin 8, (children o).leafCount := rfl

/-- Every adaptive octree contains at least one leaf. -/
theorem AdaptiveOctree.one_le_leafCount (t : AdaptiveOctree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => decide
  | branch _ ih =>
    exact (by simp : 1 ≤ ∑ _o : Fin 8, 1).trans (Finset.sum_le_sum fun o _ ↦ ih o)

/-- Maximum refinement depth of an `AdaptiveOctree`. -/
def AdaptiveOctree.maxDepth : AdaptiveOctree → ℕ
  | .leaf => 0
  | .branch children => 1 + Finset.univ.sup fun o : Fin 8 ↦ (children o).maxDepth
@[simp, grind =] theorem AdaptiveOctree.maxDepth_leaf : AdaptiveOctree.leaf.maxDepth = 0 := rfl
@[simp, grind =] theorem AdaptiveOctree.maxDepth_branch (children : Fin 8 → AdaptiveOctree) :
    (AdaptiveOctree.branch children).maxDepth =
      1 + Finset.univ.sup fun o : Fin 8 ↦ (children o).maxDepth := rfl

/-- Uniform depth-`L` 3D octree embedded in `AdaptiveOctree`. -/
def AdaptiveOctree.uniform : ℕ → AdaptiveOctree
  | 0 => .leaf
  | L + 1 => .branch fun _ ↦ AdaptiveOctree.uniform L
@[simp, grind =] theorem AdaptiveOctree.uniform_zero : AdaptiveOctree.uniform 0 = .leaf := rfl
@[simp, grind =] theorem AdaptiveOctree.uniform_succ (L : ℕ) :
    AdaptiveOctree.uniform (L + 1) = .branch fun _ ↦ AdaptiveOctree.uniform L := rfl

/-- A uniform depth-`L` octree has `uniformLeafCount 3 L = 8 ^ L` leaves and depth `L`. -/
theorem AdaptiveOctree.uniform_leafCount_and_maxDepth (L : ℕ) :
    (AdaptiveOctree.uniform L).leafCount = uniformLeafCount 3 L ∧
      (AdaptiveOctree.uniform L).maxDepth = L := by
  rw [uniformLeafCount_three]
  induction L with
  | zero => simp
  | succ m ih =>
    refine ⟨by simp [ih.1, pow_succ'], ?_⟩
    simp only [AdaptiveOctree.uniform_succ, AdaptiveOctree.maxDepth_branch, ih.2]
    rw [Finset.sup_const Finset.univ_nonempty m, add_comm]

/-- Refinement partial order on `AdaptiveOctree`. -/
def AdaptiveOctree.Refines : AdaptiveOctree → AdaptiveOctree → Prop
  | .leaf, _ => True
  | .branch _, .leaf => False
  | .branch c₁, .branch c₂ => ∀ o : Fin 8, AdaptiveOctree.Refines (c₁ o) (c₂ o)

/-- Common refinement union of two octrees (`hardware_acceleration.tex:333`). -/
def AdaptiveOctree.union : AdaptiveOctree → AdaptiveOctree → AdaptiveOctree
  | .leaf, t₂ => t₂
  | .branch c₁, .leaf => .branch c₁
  | .branch c₁, .branch c₂ => .branch fun o ↦ AdaptiveOctree.union (c₁ o) (c₂ o)
@[simp, grind =] theorem AdaptiveOctree.leaf_union (t : AdaptiveOctree) :
    AdaptiveOctree.leaf.union t = t := rfl
@[simp, grind =] theorem AdaptiveOctree.union_leaf (t : AdaptiveOctree) :
    t.union .leaf = t := by cases t <;> rfl
@[simp, grind =] theorem AdaptiveOctree.branch_union_branch (c₁ c₂ : Fin 8 → AdaptiveOctree) :
    (AdaptiveOctree.branch c₁).union (.branch c₂) = .branch fun o ↦ (c₁ o).union (c₂ o) := rfl

/-- `SemilatticeSup` instance on `AdaptiveOctree` with join `AdaptiveOctree.union`. -/
instance instSemilatticeSupAdaptiveOctree : SemilatticeSup AdaptiveOctree where
  le := AdaptiveOctree.Refines
  le_refl t := by induction t with | leaf => trivial | branch _ ih => exact ih
  le_trans t₁ t₂ t₃ h₁₂ h₂₃ := by
    induction t₁ generalizing t₂ t₃ with
    | leaf => trivial
    | branch _ ih =>
      cases t₂ with | leaf => exact False.elim h₁₂ | branch _ =>
      cases t₃ with
      | leaf => exact False.elim h₂₃
      | branch _ => exact fun o ↦ ih o _ _ (h₁₂ o) (h₂₃ o)
  le_antisymm t₁ t₂ h₁₂ h₂₁ := by
    induction t₁ generalizing t₂ with
    | leaf => cases t₂ with | leaf => rfl | branch _ => exact False.elim h₂₁
    | branch _ ih =>
      cases t₂ with
      | leaf => exact False.elim h₁₂
      | branch _ => congr 1; funext o; exact ih o _ (h₁₂ o) (h₂₁ o)
  sup := AdaptiveOctree.union
  le_sup_left t₁ t₂ := by
    induction t₁ generalizing t₂ with
    | leaf => trivial
    | branch c₁ ih =>
      cases t₂ with
      | leaf => intro o; induction c₁ o with | leaf => trivial | branch _ ih' => exact ih'
      | branch c₂ => exact fun o ↦ ih o (c₂ o)
  le_sup_right t₁ t₂ := by
    induction t₁ generalizing t₂ with
    | leaf => induction t₂ with | leaf => trivial | branch _ ih' => exact ih'
    | branch _ ih => cases t₂ with | leaf => trivial | branch c₂ => exact fun o ↦ ih o (c₂ o)
  sup_le t₁ t₂ t₃ h₁ h₂ := by
    induction t₁ generalizing t₂ t₃ with
    | leaf => exact h₂
    | branch _ ih =>
      cases t₃ with
      | leaf => exact False.elim h₁
      | branch _ =>
        cases t₂ with | leaf => exact h₁ | branch _ => exact fun o ↦ ih o _ _ (h₁ o) (h₂ o)

/-- Algebraic join laws (`union_idem`, `union_comm`, `union_assoc`) and refinement monotonicity
for `AdaptiveOctree.union`, `leafCount`, and `maxDepth`. -/
theorem AdaptiveOctree.union_properties (t₁ t₂ t₃ : AdaptiveOctree) :
    t₁ ≤ t₁.union t₂ ∧ t₂ ≤ t₁.union t₂ ∧
      t₁.union t₁ = t₁ ∧ t₁.union t₂ = t₂.union t₁ ∧
      (t₁.union t₂).union t₃ = t₁.union (t₂.union t₃) ∧
      (t₁ ≤ t₂ → t₁.leafCount ≤ t₂.leafCount) ∧
      (t₁.union t₂).maxDepth = max t₁.maxDepth t₂.maxDepth := by
  refine ⟨le_sup_left, le_sup_right, sup_idem (a := t₁), sup_comm t₁ t₂, sup_assoc t₁ t₂ t₃,
    ?_, ?_⟩
  · intro hle
    induction t₁ generalizing t₂ with
    | leaf => exact t₂.one_le_leafCount
    | branch _ ih =>
      cases t₂ with
      | leaf => exact False.elim hle
      | branch _ => exact Finset.sum_le_sum fun o _ ↦ ih o _ (hle o)
  · induction t₁ generalizing t₂ with
    | leaf => simp
    | branch c₁ ih =>
      cases t₂ with
      | leaf => simp
      | branch c₂ =>
        simp only [branch_union_branch, maxDepth_branch, ih]
        rw [Nat.add_max_add_left]; congr 1; apply le_antisymm
        · exact Finset.sup_le fun o _ ↦
            max_le_max (Finset.le_sup (f := fun o ↦ (c₁ o).maxDepth) (Finset.mem_univ o))
              (Finset.le_sup (f := fun o ↦ (c₂ o).maxDepth) (Finset.mem_univ o))
        · have hsup : ∀ o : Fin 8, max (c₁ o).maxDepth (c₂ o).maxDepth ≤
              Finset.univ.sup fun o ↦ max (c₁ o).maxDepth (c₂ o).maxDepth := fun o ↦
            Finset.le_sup (f := fun o ↦ max (c₁ o).maxDepth (c₂ o).maxDepth) (Finset.mem_univ o)
          exact max_le (Finset.sup_le fun o _ ↦ (le_max_left _ _).trans (hsup o))
            (Finset.sup_le fun o _ ↦ (le_max_right _ _).trans (hsup o))

/-- Axis-aligned 3D cuboid `[x₀, x₁] × [y₀, y₁] × [z₀, z₁]`. -/
@[ext]
structure Box3D where
  /-- Lower `x`-coordinate. -/ x₀ : ℝ
  /-- Upper `x`-coordinate. -/ x₁ : ℝ
  /-- Lower `y`-coordinate. -/ y₀ : ℝ
  /-- Upper `y`-coordinate. -/ y₁ : ℝ
  /-- Lower `z`-coordinate. -/ z₀ : ℝ
  /-- Upper `z`-coordinate. -/ z₁ : ℝ

/-- Volume `(x₁ - x₀) * (y₁ - y₀) * (z₁ - z₀)` of a `Box3D`. -/
def Box3D.volume (b : Box3D) : ℝ := (b.x₁ - b.x₀) * (b.y₁ - b.y₀) * (b.z₁ - b.z₀)
theorem Box3D.volume_def (b : Box3D) :
    b.volume = (b.x₁ - b.x₀) * (b.y₁ - b.y₀) * (b.z₁ - b.z₀) := rfl
@[simp, grind =] theorem Box3D.volume_apply (b : Box3D) :
    b.volume = (b.x₁ - b.x₀) * (b.y₁ - b.y₀) * (b.z₁ - b.z₀) := rfl

/-- Lower endpoint of the lower (`false`) or upper (`true`) half of `[a, b]`. -/
noncomputable def halfIntervalLo (a b : ℝ) (half : Bool) : ℝ := if half then (a + b) / 2 else a
theorem halfIntervalLo_def (a b : ℝ) (half : Bool) :
    halfIntervalLo a b half = if half then (a + b) / 2 else a := rfl
@[simp, grind =] theorem halfIntervalLo_apply (a b : ℝ) (half : Bool) :
    halfIntervalLo a b half = if half then (a + b) / 2 else a := rfl

/-- Upper endpoint of the lower (`false`) or upper (`true`) half of `[a, b]`. -/
noncomputable def halfIntervalHi (a b : ℝ) (half : Bool) : ℝ := if half then b else (a + b) / 2
theorem halfIntervalHi_def (a b : ℝ) (half : Bool) :
    halfIntervalHi a b half = if half then b else (a + b) / 2 := rfl
@[simp, grind =] theorem halfIntervalHi_apply (a b : ℝ) (half : Bool) :
    halfIntervalHi a b half = if half then b else (a + b) / 2 := rfl

private lemma halfInterval_width (a b : ℝ) (half : Bool) :
    halfIntervalHi a b half - halfIntervalLo a b half = (b - a) / 2 := by
  cases half <;> simp <;> ring

/-- Subcube `oct : Fin 8` obtained by splitting `b : Box3D` at its coordinate midpoints. -/
noncomputable def octantSubbox (oct : Fin 8) (b : Box3D) : Box3D :=
  { x₀ := halfIntervalLo b.x₀ b.x₁ (octantEquiv.symm oct).1.1
    x₁ := halfIntervalHi b.x₀ b.x₁ (octantEquiv.symm oct).1.1
    y₀ := halfIntervalLo b.y₀ b.y₁ (octantEquiv.symm oct).1.2
    y₁ := halfIntervalHi b.y₀ b.y₁ (octantEquiv.symm oct).1.2
    z₀ := halfIntervalLo b.z₀ b.z₁ (octantEquiv.symm oct).2
    z₁ := halfIntervalHi b.z₀ b.z₁ (octantEquiv.symm oct).2 }

/-- Each octant subbox halves every coordinate side length and has volume `b.volume / 8`, so all
8 octants sum to `b.volume`. -/
theorem octantSubbox_side_and_volume (oct : Fin 8) (b : Box3D) :
    (octantSubbox oct b).x₁ - (octantSubbox oct b).x₀ = (b.x₁ - b.x₀) / 2 ∧
      (octantSubbox oct b).y₁ - (octantSubbox oct b).y₀ = (b.y₁ - b.y₀) / 2 ∧
      (octantSubbox oct b).z₁ - (octantSubbox oct b).z₀ = (b.z₁ - b.z₀) / 2 ∧
      (octantSubbox oct b).volume = b.volume / 8 ∧
      (∑ o : Fin 8, (octantSubbox o b).volume) = b.volume := by
  have hvol : ∀ o : Fin 8, (octantSubbox o b).volume = b.volume / 8 := fun o ↦ by
    simp only [Box3D.volume_apply, octantSubbox, halfInterval_width]; ring
  exact ⟨by simpa [octantSubbox] using halfInterval_width b.x₀ b.x₁ (octantEquiv.symm oct).1.1,
    by simpa [octantSubbox] using halfInterval_width b.y₀ b.y₁ (octantEquiv.symm oct).1.2,
    by simpa [octantSubbox] using halfInterval_width b.z₀ b.z₁ (octantEquiv.symm oct).2,
    hvol oct, by
      simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩

/-- Canonical reference cube `[-1, 1]^3` as a `Box3D`. -/
def unitBox3D : Box3D := ⟨-1, 1, -1, 1, -1, 1⟩
theorem unitBox3D_def : unitBox3D = ⟨-1, 1, -1, 1, -1, 1⟩ := rfl
@[simp, grind =] theorem unitBox3D_x₀ : unitBox3D.x₀ = -1 := rfl
@[simp, grind =] theorem unitBox3D_x₁ : unitBox3D.x₁ = 1 := rfl
@[simp, grind =] theorem unitBox3D_y₀ : unitBox3D.y₀ = -1 := rfl
@[simp, grind =] theorem unitBox3D_y₁ : unitBox3D.y₁ = 1 := rfl
@[simp, grind =] theorem unitBox3D_z₀ : unitBox3D.z₀ = -1 := rfl
@[simp, grind =] theorem unitBox3D_z₁ : unitBox3D.z₁ = 1 := rfl

/-- Compact Euclidean cuboid `[x₀, x₁] × [y₀, y₁] × [z₀, z₁]` represented by `b : Box3D`. -/
def Box3D.boxSet (b : Box3D) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc b.x₀ b.x₁ ×ˢ (Set.Icc b.y₀ b.y₁ ×ˢ Set.Icc b.z₀ b.z₁)
theorem Box3D.boxSet_def (b : Box3D) :
    b.boxSet = Set.Icc b.x₀ b.x₁ ×ˢ (Set.Icc b.y₀ b.y₁ ×ˢ Set.Icc b.z₀ b.z₁) := rfl
@[simp, grind =] theorem Box3D.mem_boxSet_iff (b : Box3D) (xyz : ℝ × ℝ × ℝ) :
    xyz ∈ b.boxSet ↔ b.x₀ ≤ xyz.1 ∧ xyz.1 ≤ b.x₁ ∧ b.y₀ ≤ xyz.2.1 ∧
      xyz.2.1 ≤ b.y₁ ∧ b.z₀ ≤ xyz.2.2 ∧ xyz.2.2 ≤ b.z₁ := by
  simp only [Box3D.boxSet, Set.mem_prod, Set.mem_Icc, and_assoc]

/-- Every `Box3D` represents a compact subset of `ℝ × ℝ × ℝ`. -/
theorem Box3D.isCompact_boxSet (b : Box3D) : IsCompact b.boxSet :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- A `Box3D` with ordered endpoints represents a nonempty cuboid. -/
theorem Box3D.boxSet_nonempty {b : Box3D} (hx : b.x₀ ≤ b.x₁) (hy : b.y₀ ≤ b.y₁)
    (hz : b.z₀ ≤ b.z₁) : b.boxSet.Nonempty := ⟨(b.x₀, b.y₀, b.z₀), by simp [hx, hy, hz]⟩

/-- Global domain sup-norm `‖f‖_∞ = sup_{x ∈ rootBox} |f(x)|` (`eq:refinement_check`). -/
noncomputable def domainSupNorm (rootBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun xyz ↦ |f xyz|) '' rootBox.boxSet)
theorem domainSupNorm_def (rootBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ) :
    domainSupNorm rootBox f = sSup ((fun xyz ↦ |f xyz|) '' rootBox.boxSet) := rfl
@[simp, grind =] theorem domainSupNorm_apply (rootBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ) :
    domainSupNorm rootBox f = sSup ((fun xyz ↦ |f xyz|) '' rootBox.boxSet) := rfl

/-- `domainSupNorm` is always nonnegative. -/
theorem domainSupNorm_nonneg (rootBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ) :
    0 ≤ domainSupNorm rootBox f := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- Boundedness above of `|f|` on `rootBox.boxSet` for continuous `f`. -/
theorem domainSupNorm_bddAbove {rootBox : Box3D} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f rootBox.boxSet) : BddAbove ((fun xyz ↦ |f xyz|) '' rootBox.boxSet) :=
  (rootBox.isCompact_boxSet.image_of_continuousOn hf.abs).bddAbove

/-- Pointwise bound `|f xyz| ≤ domainSupNorm rootBox f` on `rootBox.boxSet`. -/
theorem abs_le_domainSupNorm {rootBox : Box3D} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f rootBox.boxSet) {xyz : ℝ × ℝ × ℝ} (hxyz : xyz ∈ rootBox.boxSet) :
    |f xyz| ≤ domainSupNorm rootBox f :=
  le_csSup (domainSupNorm_bddAbove hf) (Set.mem_image_of_mem _ hxyz)

/-- Strict positivity of `domainSupNorm rootBox f` when continuous `f` is nonzero on `rootBox`. -/
theorem domainSupNorm_pos {rootBox : Box3D} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f rootBox.boxSet) (hnz : ∃ xyz ∈ rootBox.boxSet, f xyz ≠ 0) :
    0 < domainSupNorm rootBox f := by
  obtain ⟨xyz, hxyz, hne⟩ := hnz
  exact lt_of_lt_of_le (abs_pos.mpr hne) (abs_le_domainSupNorm hf hxyz)

/-- Upper bound `domainSupNorm rootBox f ≤ M` from `0 ≤ M` and a pointwise bound on `rootBox`. -/
theorem domainSupNorm_le {rootBox : Box3D} {f : ℝ × ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ xyz ∈ rootBox.boxSet, |f xyz| ≤ M) : domainSupNorm rootBox f ≤ M :=
  Real.sSup_le (fun _ ⟨xyz, hxyz, hy⟩ ↦ hy ▸ hbound xyz hxyz) hM

/-- Reference half-interval CGL node on `[-1, 0]` (`false`) or `[0, 1]` (`true`). -/
noncomputable def cglHalfNode (p : ℕ) (half : Bool) (i : Fin p) : ℝ :=
  affineNode (halfIntervalLo (-1) 1 half) (halfIntervalHi (-1) 1 half)
    (Polynomial.Chebyshev.cglNode p i)
theorem cglHalfNode_def (p : ℕ) (half : Bool) (i : Fin p) : cglHalfNode p half i =
    affineNode (halfIntervalLo (-1) 1 half) (halfIntervalHi (-1) 1 half)
      (Polynomial.Chebyshev.cglNode p i) := rfl
@[simp, grind =] theorem cglHalfNode_apply (p : ℕ) (half : Bool) (i : Fin p) :
    cglHalfNode p half i = affineNode (halfIntervalLo (-1) 1 half) (halfIntervalHi (-1) 1 half)
      (Polynomial.Chebyshev.cglNode p i) := rfl

/-- One-dimensional CGL parent-to-half-interval Lagrange interpolation matrix. -/
noncomputable def cglHalfInterp1D (p : ℕ) (half : Bool) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    (Lagrange.basis Finset.univ (Polynomial.Chebyshev.cglNode p) j).eval (cglHalfNode p half i)
theorem cglHalfInterp1D_def (p : ℕ) (half : Bool) : cglHalfInterp1D p half = Matrix.of fun i j ↦
    (Lagrange.basis Finset.univ (Polynomial.Chebyshev.cglNode p) j).eval
      (cglHalfNode p half i) := rfl
@[simp, grind =] theorem cglHalfInterp1D_apply (p : ℕ) (half : Bool) (i j : Fin p) :
    cglHalfInterp1D p half i j =
      (Lagrange.basis Finset.univ (Polynomial.Chebyshev.cglNode p) j).eval
        (cglHalfNode p half i) := rfl

/-- Exact polynomial reproduction of `cglHalfInterp1D` for every polynomial of degree `< p`. -/
theorem cglHalfInterp1D_mulVec_eval_poly {p : ℕ} (hp : 1 ≤ p) (half : Bool) {poly : ℝ[X]}
    (hdeg : poly.natDegree < p) :
    cglHalfInterp1D p half *ᵥ (fun j ↦ poly.eval (Polynomial.Chebyshev.cglNode p j)) =
      fun i ↦ poly.eval (cglHalfNode p half i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp; ext i
  have hrec := Lagrange.nodalReconstruct_eval_poly (injective_cglNode_of_one_le (Nat.succ_pos m))
    (by omega : poly.natDegree ≤ m) (cglHalfNode (m + 1) half i)
  simpa [Matrix.mulVec, dotProduct, cglHalfInterp1D_apply, Lagrange.nodalReconstruct_apply,
    smul_eq_mul, mul_comm] using hrec

private lemma affineNode_halfInterval_comp (a b : ℝ) (half : Bool) (t : ℝ) :
    affineNode (halfIntervalLo a b half) (halfIntervalHi a b half) t =
      affineNode a b
        (affineNode (halfIntervalLo (-1) 1 half) (halfIntervalHi (-1) 1 half) t) := by
  cases half <;> simp only [halfIntervalLo_apply, halfIntervalHi_apply, affineNode_apply,
    ↓reduceIte, Bool.false_eq_true] <;> ring

private noncomputable def affinePoly (a b : ℝ) : ℝ[X] :=
  Polynomial.C ((a + b) / 2) + Polynomial.C ((b - a) / 2) * Polynomial.X

private lemma eval_affinePoly (a b t : ℝ) : (affinePoly a b).eval t = affineNode a b t := by
  simp [affinePoly, affineNode_apply]

private lemma natDegree_comp_affinePoly_lt {p : ℕ} {poly : ℝ[X]} (a b : ℝ)
    (hdeg : poly.natDegree < p) : (poly.comp (affinePoly a b)).natDegree < p := by
  have h1 : (affinePoly a b).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans <| by
    simpa [Polynomial.natDegree_C] using
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have := (Polynomial.natDegree_comp_le (p := poly) (q := affinePoly a b)).trans
    (Nat.mul_le_mul_left _ h1)
  omega

private lemma reindex3D_kronecker_mulVec_sep (p : ℕ) (A B C : Matrix (Fin p) (Fin p) ℝ)
    (u v w : Fin p → ℝ) :
    (Matrix.reindex (gridEquiv3D p) (gridEquiv3D p) ((A ⊗ₖ B) ⊗ₖ C)) *ᵥ
        (fun idx ↦ u ((gridEquiv3D p).symm idx).1.1 *
          v ((gridEquiv3D p).symm idx).1.2 * w ((gridEquiv3D p).symm idx).2) =
      fun idx ↦ (A *ᵥ u) ((gridEquiv3D p).symm idx).1.1 *
        (B *ᵥ v) ((gridEquiv3D p).symm idx).1.2 * (C *ᵥ w) ((gridEquiv3D p).symm idx).2 := by
  ext idx
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (gridEquiv3D p)]
  simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [show ∀ i j k a b c : Fin p, ((A i a * B j b) * C k c) * (u a * v b * w c) =
      (A i a * u a) * ((B j b * v b) * (C k c * w c)) from fun _ _ _ _ _ _ ↦ by ring]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- 3D parent-to-octant tensor-product CGL interpolation block (`p ^ 3 × p ^ 3`). -/
noncomputable def interpOctant3D (p : ℕ) (oct : Fin 8) : Matrix (Fin (p ^ 3)) (Fin (p ^ 3)) ℝ :=
  Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
    ((cglHalfInterp1D p (octantEquiv.symm oct).1.1 ⊗ₖ
      cglHalfInterp1D p (octantEquiv.symm oct).1.2) ⊗ₖ cglHalfInterp1D p (octantEquiv.symm oct).2)
theorem interpOctant3D_def (p : ℕ) (oct : Fin 8) : interpOctant3D p oct =
    Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
      ((cglHalfInterp1D p (octantEquiv.symm oct).1.1 ⊗ₖ
        cglHalfInterp1D p (octantEquiv.symm oct).1.2) ⊗ₖ
          cglHalfInterp1D p (octantEquiv.symm oct).2) := rfl
@[simp, grind =] theorem interpOctant3D_apply (p : ℕ) (oct : Fin 8) (r c : Fin (p ^ 3)) :
    interpOctant3D p oct r c = (Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
      ((cglHalfInterp1D p (octantEquiv.symm oct).1.1 ⊗ₖ
        cglHalfInterp1D p (octantEquiv.symm oct).1.2) ⊗ₖ
          cglHalfInterp1D p (octantEquiv.symm oct).2)) r c := rfl

/-- Full `8 p^3 × p^3` parent-to-8-children interpolation operator `L_{8f1}`
(`hardware_acceleration.tex:325`). -/
noncomputable def interpParentToChildren3D (p : ℕ) :
    Matrix (Fin 8 × Fin (p ^ 3)) (Fin (p ^ 3)) ℝ :=
  Matrix.of fun oi col ↦ interpOctant3D p oi.1 oi.2 col
theorem interpParentToChildren3D_def (p : ℕ) :
    interpParentToChildren3D p = Matrix.of fun oi col ↦ interpOctant3D p oi.1 oi.2 col := rfl
@[simp, grind =] theorem interpParentToChildren3D_apply (p : ℕ)
    (oi : Fin 8 × Fin (p ^ 3)) (col : Fin (p ^ 3)) :
    interpParentToChildren3D p oi col = interpOctant3D p oi.1 oi.2 col := rfl

/-- Evaluates `f : ℝ × ℝ × ℝ → ℝ` on the `p^3` CGL nodes `x_0` of `b : Box3D`. -/
noncomputable def evalOnLeaf3D (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ) : Fin (p ^ 3) → ℝ :=
  fun idx ↦ f (cglGrid3D p b.x₀ b.x₁ b.y₀ b.y₁ b.z₀ b.z₁ idx)
theorem evalOnLeaf3D_def (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ) :
    evalOnLeaf3D p b f = fun idx ↦ f (cglGrid3D p b.x₀ b.x₁ b.y₀ b.y₁ b.z₀ b.z₁ idx) := rfl
@[simp, grind =] theorem evalOnLeaf3D_apply (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ)
    (idx : Fin (p ^ 3)) :
    evalOnLeaf3D p b f idx = f (cglGrid3D p b.x₀ b.x₁ b.y₀ b.y₁ b.z₀ b.z₁ idx) := rfl

/-- Evaluates `f` on the `8 p^3` child CGL nodes `x_1` of the 8 octant subboxes of `b`. -/
noncomputable def evalOnChildren3D (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ) :
    Fin 8 × Fin (p ^ 3) → ℝ := fun oi ↦ evalOnLeaf3D p (octantSubbox oi.1 b) f oi.2
theorem evalOnChildren3D_def (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ) :
    evalOnChildren3D p b f = fun oi ↦ evalOnLeaf3D p (octantSubbox oi.1 b) f oi.2 := rfl
@[simp, grind =] theorem evalOnChildren3D_apply (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ)
    (oi : Fin 8 × Fin (p ^ 3)) :
    evalOnChildren3D p b f oi = evalOnLeaf3D p (octantSubbox oi.1 b) f oi.2 := rfl

/-- Adaptive refinement residual vector `f(x_1) - L_{8f1} f(x_0)` on leaf `b`
(`eq:refinement_check`, `hardware_acceleration.tex:328`). -/
noncomputable def leafInterpResidual3D (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ) :
    Fin 8 × Fin (p ^ 3) → ℝ :=
  evalOnChildren3D p b f - interpParentToChildren3D p *ᵥ evalOnLeaf3D p b f
theorem leafInterpResidual3D_def (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ) :
    leafInterpResidual3D p b f =
      evalOnChildren3D p b f - interpParentToChildren3D p *ᵥ evalOnLeaf3D p b f := rfl
@[simp, grind =] theorem leafInterpResidual3D_apply (p : ℕ) (b : Box3D) (f : ℝ × ℝ × ℝ → ℝ)
    (oi : Fin 8 × Fin (p ^ 3)) :
    leafInterpResidual3D p b f oi =
      evalOnChildren3D p b f oi - (interpParentToChildren3D p *ᵥ evalOnLeaf3D p b f) oi := rfl

private lemma leafInterpResidual3D_add (p : ℕ) (b : Box3D) (f g : ℝ × ℝ × ℝ → ℝ) :
    leafInterpResidual3D p b (f + g) =
      leafInterpResidual3D p b f + leafInterpResidual3D p b g := by
  ext oi
  change (evalOnChildren3D p b f + evalOnChildren3D p b g) oi -
    (interpParentToChildren3D p *ᵥ (evalOnLeaf3D p b f + evalOnLeaf3D p b g)) oi = _
  simp only [leafInterpResidual3D_apply, Matrix.mulVec_add, Pi.add_apply]; ring

private lemma leafInterpResidual3D_smul (p : ℕ) (b : Box3D) (c : ℝ) (f : ℝ × ℝ × ℝ → ℝ) :
    leafInterpResidual3D p b (c • f) = c • leafInterpResidual3D p b f := by
  ext oi
  change (c • evalOnChildren3D p b f) oi -
    (interpParentToChildren3D p *ᵥ (c • evalOnLeaf3D p b f)) oi = _
  simp only [leafInterpResidual3D_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact vanishing of `f(x_1) - L_{8f1} f(x_0)` on any separable 3D polynomial
`P(x) Q(y) R(z)` of coordinate degree `< p` on any box `b : Box3D`. -/
theorem leafInterpResidual3D_sep_poly_eq_zero {p : ℕ} (hp : 1 ≤ p) (b : Box3D)
    {P Q R : ℝ[X]} (hP : P.natDegree < p) (hQ : Q.natDegree < p) (hR : R.natDegree < p) :
    leafInterpResidual3D p b (fun xyz ↦ P.eval xyz.1 * Q.eval xyz.2.1 * R.eval xyz.2.2) = 0 := by
  ext ⟨oct, idx⟩
  rw [leafInterpResidual3D_apply, Pi.zero_apply, sub_eq_zero]
  change _ = (interpOctant3D p oct *ᵥ _) idx
  rw [interpOctant3D_def]
  set Px := P.comp (affinePoly b.x₀ b.x₁)
  set Qy := Q.comp (affinePoly b.y₀ b.y₁)
  set Rz := R.comp (affinePoly b.z₀ b.z₁)
  have hleafEq : evalOnLeaf3D p b (fun xyz ↦ P.eval xyz.1 * Q.eval xyz.2.1 * R.eval xyz.2.2) =
      fun m ↦ Px.eval (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm m).1.1) *
        Qy.eval (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm m).1.2) *
        Rz.eval (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm m).2) := by
    ext m; simp [evalOnLeaf3D_apply, cglGrid3D_apply, Px, Qy, Rz, eval_affinePoly]
  rw [hleafEq, reindex3D_kronecker_mulVec_sep p _ _ _
      (fun i ↦ Px.eval (Polynomial.Chebyshev.cglNode p i))
      (fun j ↦ Qy.eval (Polynomial.Chebyshev.cglNode p j))
      (fun k ↦ Rz.eval (Polynomial.Chebyshev.cglNode p k)),
    cglHalfInterp1D_mulVec_eval_poly hp _ (natDegree_comp_affinePoly_lt b.x₀ b.x₁ hP),
    cglHalfInterp1D_mulVec_eval_poly hp _ (natDegree_comp_affinePoly_lt b.y₀ b.y₁ hQ),
    cglHalfInterp1D_mulVec_eval_poly hp _ (natDegree_comp_affinePoly_lt b.z₀ b.z₁ hR)]
  simp only [evalOnChildren3D_apply, evalOnLeaf3D_apply, cglGrid3D_apply, octantSubbox]
  rw [affineNode_halfInterval_comp b.x₀ b.x₁, affineNode_halfInterval_comp b.y₀ b.y₁,
    affineNode_halfInterval_comp b.z₀ b.z₁]
  simp only [Polynomial.eval_comp, eval_affinePoly, cglHalfNode_apply]

/-- Relative-`ℓ_∞` adaptive refinement check `‖f(x_1) - L_{8f1} f(x_0)‖_∞ / ‖f‖_∞ < ε` with
domain sup-norm `0 < domainSupNorm rootBox f` (`eq:refinement_check`). -/
def IsLeafSufficientlyRefined (p : ℕ) (rootBox leafBox : Box3D)
    (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) : Prop :=
  0 < domainSupNorm rootBox f ∧ ‖leafInterpResidual3D p leafBox f‖ / domainSupNorm rootBox f < ε
theorem IsLeafSufficientlyRefined_def (p : ℕ) (rootBox leafBox : Box3D)
    (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) : IsLeafSufficientlyRefined p rootBox leafBox f ε =
      (0 < domainSupNorm rootBox f ∧
        ‖leafInterpResidual3D p leafBox f‖ / domainSupNorm rootBox f < ε) := rfl
@[simp, grind =] theorem isLeafSufficientlyRefined_iff (p : ℕ) (rootBox leafBox : Box3D)
    (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) : IsLeafSufficientlyRefined p rootBox leafBox f ε ↔
      0 < domainSupNorm rootBox f ∧
        ‖leafInterpResidual3D p leafBox f‖ / domainSupNorm rootBox f < ε := Iff.rfl

/-- Division-free form of `IsLeafSufficientlyRefined` when `0 < domainSupNorm rootBox f`. -/
theorem isLeafSufficientlyRefined_iff_norm_lt_mul {p : ℕ} {rootBox leafBox : Box3D}
    {f : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hfPos : 0 < domainSupNorm rootBox f) :
    IsLeafSufficientlyRefined p rootBox leafBox f ε ↔
      ‖leafInterpResidual3D p leafBox f‖ < ε * domainSupNorm rootBox f := by
  rw [isLeafSufficientlyRefined_iff, and_iff_right hfPos, div_lt_iff₀ hfPos]

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous (fun x : ℝ ↦ P.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (P.hasDerivAt x).continuousAt

private lemma continuous_sum_sep_poly {ιTerm : Type*} (s : Finset ιTerm)
    (coeff : ιTerm → ℝ) (P Q R : ιTerm → ℝ[X]) :
    Continuous (∑ k ∈ s, coeff k • (fun xyz : ℝ × ℝ × ℝ ↦
      (P k).eval xyz.1 * (Q k).eval xyz.2.1 * (R k).eval xyz.2.2)) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | cons a t _ ih =>
    rw [Finset.sum_cons]
    exact (continuous_const.mul ((((continuous_poly_eval (P a)).comp continuous_fst).mul
      ((continuous_poly_eval (Q a)).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_poly_eval (R a)).comp (continuous_snd.comp continuous_snd)))).add ih

/-- **Exact Tensor-Product Polynomial Satisfaction of `eq:refinement_check`**:
Any finite sum `∑ k ∈ s, c_k P_k(x) Q_k(y) R_k(z)` of coordinate degree `< p` (`1 ≤ p`) nonzero
on `rootBox.boxSet` has zero residual on any `leafBox`, satisfying `IsLeafSufficientlyRefined`. -/
theorem isLeafSufficientlyRefined_sum_sep_poly {ιTerm : Type*} (s : Finset ιTerm)
    {p : ℕ} (hp : 1 ≤ p) (rootBox leafBox : Box3D) (coeff : ιTerm → ℝ) (P Q R : ιTerm → ℝ[X])
    (hP : ∀ k ∈ s, (P k).natDegree < p) (hQ : ∀ k ∈ s, (Q k).natDegree < p)
    (hR : ∀ k ∈ s, (R k).natDegree < p)
    (hnz : ∃ xyz ∈ rootBox.boxSet, (∑ k ∈ s, coeff k • (fun xyz : ℝ × ℝ × ℝ ↦
      (P k).eval xyz.1 * (Q k).eval xyz.2.1 * (R k).eval xyz.2.2)) xyz ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let f : ℝ × ℝ × ℝ → ℝ := ∑ k ∈ s, coeff k • (fun xyz : ℝ × ℝ × ℝ ↦
      (P k).eval xyz.1 * (Q k).eval xyz.2.1 * (R k).eval xyz.2.2)
    leafInterpResidual3D p leafBox f = 0 ∧ IsLeafSufficientlyRefined p rootBox leafBox f ε := by
  intro f
  have hzero : leafInterpResidual3D p leafBox f = 0 := by
    dsimp only [f]; clear hnz
    induction s using Finset.cons_induction with
    | empty => ext ⟨_, _⟩; simp [leafInterpResidual3D_apply, Matrix.mulVec, dotProduct]
    | cons a t _ ih =>
      rw [Finset.sum_cons, leafInterpResidual3D_add, leafInterpResidual3D_smul,
        leafInterpResidual3D_sep_poly_eq_zero hp leafBox (hP a (Finset.mem_cons_self a t))
          (hQ a (Finset.mem_cons_self a t)) (hR a (Finset.mem_cons_self a t)),
        ih (fun k hk ↦ hP k (Finset.mem_cons_of_mem hk)) (fun k hk ↦ hQ k
          (Finset.mem_cons_of_mem hk)) (fun k hk ↦ hR k (Finset.mem_cons_of_mem hk)),
        smul_zero, add_zero]
  exact ⟨hzero, domainSupNorm_pos (continuous_sum_sep_poly s coeff P Q R).continuousOn hnz,
    by rw [hzero, norm_zero, zero_div]; exact hε⟩

/-- **Negative Non-Polynomial Refinement Witness (`eq:refinement_check`)**:
For `f(x, y, z) = x ^ 3` on `unitBox3D = [-1, 1]^3` with `p = 3`, `domainSupNorm unitBox3D f = 1`
and `3 / 8 ≤ ‖leafInterpResidual3D 3 unitBox3D f‖`, failing `IsLeafSufficientlyRefined` for
all `ε ≤ 3 / 8` (in particular `ε = 1 / 16`). -/
theorem not_isLeafSufficientlyRefined_cubic :
    let f : ℝ × ℝ × ℝ → ℝ := fun xyz ↦ xyz.1 ^ 3
    domainSupNorm unitBox3D f = 1 ∧ (3 / 8 : ℝ) ≤ ‖leafInterpResidual3D 3 unitBox3D f‖ ∧
      ∀ ε : ℝ, ε ≤ 3 / 8 → ¬ IsLeafSufficientlyRefined 3 unitBox3D unitBox3D f ε := by
  intro f
  have hsup : domainSupNorm unitBox3D f = 1 := by
    refine le_antisymm (domainSupNorm_le (by norm_num) fun xyz hxyz ↦ ?_) ?_
    · simp only [Box3D.mem_boxSet_iff, unitBox3D_x₀, unitBox3D_x₁] at hxyz
      simpa [f, abs_pow] using
        pow_le_pow_left₀ (abs_nonneg xyz.1) (abs_le.mpr ⟨hxyz.1, hxyz.2.1⟩) 3
    · have hle := abs_le_domainSupNorm (rootBox := unitBox3D) (f := f)
        (continuous_fst.pow 3).continuousOn (xyz := (1, 0, 0)) (by simp)
      rwa [show |f (1, 0, 0)| = 1 by norm_num [f]] at hle
  let g : ℝ × ℝ × ℝ → ℝ := fun xyz ↦
    Polynomial.X.eval xyz.1 * (1 : ℝ[X]).eval xyz.2.1 * (1 : ℝ[X]).eval xyz.2.2
  have heval : evalOnLeaf3D 3 unitBox3D f = evalOnLeaf3D 3 unitBox3D g := by
    ext idx
    simp only [evalOnLeaf3D_apply, cglGrid3D_apply, unitBox3D_x₀, unitBox3D_x₁, affineNode_apply,
      Polynomial.eval_X, Polynomial.eval_one, mul_one, f, g]
    have haff : ∀ t : ℝ, (-1 + 1) / 2 + (1 - -1) / 2 * t = t := fun t ↦ by ring
    simp only [haff, Polynomial.Chebyshev.cglNode_three_eq.1]
    generalize ((gridEquiv3D 3).symm idx).1.1 = k; fin_cases k <;> norm_num
  have hmulG : interpParentToChildren3D 3 *ᵥ evalOnLeaf3D 3 unitBox3D g =
      evalOnChildren3D 3 unitBox3D g :=
    (sub_eq_zero.mp (leafInterpResidual3D_sep_poly_eq_zero (by omega) unitBox3D
      (by simp) (by simp) (by simp))).symm
  have hpt : leafInterpResidual3D 3 unitBox3D f
      (octantEquiv ((true, true), true), gridEquiv3D 3 ((1, 1), 1)) = -(3 / 8 : ℝ) := by
    rw [leafInterpResidual3D_apply, heval, hmulG, evalOnChildren3D_apply, evalOnLeaf3D_apply,
      evalOnChildren3D_apply, evalOnLeaf3D_apply, cglGrid3D_apply,
      Polynomial.Chebyshev.cglNode_three_eq.1]
    simp only [octantSubbox, Equiv.symm_apply_apply, halfIntervalLo_apply, halfIntervalHi_apply,
      unitBox3D_x₀, unitBox3D_x₁, ↓reduceIte, affineNode_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Polynomial.eval_X, Polynomial.eval_one, mul_one, f, g]
    norm_num
  have hnorm : (3 / 8 : ℝ) ≤ ‖leafInterpResidual3D 3 unitBox3D f‖ := by
    have hle := norm_le_pi_norm (leafInterpResidual3D 3 unitBox3D f)
      (octantEquiv ((true, true), true), gridEquiv3D 3 ((1, 1), 1))
    rw [hpt, Real.norm_eq_abs] at hle; linarith [show |-(3 / 8 : ℝ)| = 3 / 8 by norm_num]
  exact ⟨hsup, hnorm, fun ε hε hRef ↦ by
    rw [isLeafSufficientlyRefined_iff, hsup, div_one] at hRef; linarith⟩

/-- Root-to-node octant address in an `AdaptiveOctree`. -/
abbrev OctreePath : Type := List (Fin 8)

/-- Predicate asserting that `path : OctreePath` terminates at a leaf of `t : AdaptiveOctree`. -/
def AdaptiveOctree.hasLeafAt : AdaptiveOctree → OctreePath → Prop
  | .leaf, [] => True | .leaf, _ :: _ => False
  | .branch _, [] => False | .branch c, o :: rest => (c o).hasLeafAt rest
@[simp] theorem AdaptiveOctree.hasLeafAt_leaf_nil : AdaptiveOctree.leaf.hasLeafAt [] := trivial
@[simp] theorem AdaptiveOctree.hasLeafAt_leaf_cons (o : Fin 8) (rest : OctreePath) :
    ¬ AdaptiveOctree.leaf.hasLeafAt (o :: rest) := False.elim
@[simp] theorem AdaptiveOctree.hasLeafAt_branch_nil (c : Fin 8 → AdaptiveOctree) :
    ¬ (AdaptiveOctree.branch c).hasLeafAt [] := False.elim
@[simp, grind =] theorem AdaptiveOctree.hasLeafAt_branch_cons (c : Fin 8 → AdaptiveOctree)
    (o : Fin 8) (rest : OctreePath) :
    (AdaptiveOctree.branch c).hasLeafAt (o :: rest) ↔ (c o).hasLeafAt rest := Iff.rfl

instance instDecidableHasLeafAt :
    ∀ (t : AdaptiveOctree) (path : OctreePath), Decidable (t.hasLeafAt path)
  | .leaf, [] => isTrue trivial
  | .leaf, _ :: _ => isFalse False.elim
  | .branch _, [] => isFalse False.elim
  | .branch c, o :: rest => instDecidableHasLeafAt (c o) rest

/-- Every leaf path of `t : AdaptiveOctree` has length at most `t.maxDepth`. -/
theorem AdaptiveOctree.hasLeafAt_length_le_maxDepth {t : AdaptiveOctree} {path : OctreePath}
    (h : t.hasLeafAt path) : path.length ≤ t.maxDepth := by
  induction t generalizing path with
  | leaf => cases path with | nil => simp | cons _ _ => exact False.elim h
  | branch c ih =>
    cases path with
    | nil => exact False.elim h
    | cons o rest =>
      have hle := ih o h
      have hsup := Finset.le_sup (f := fun o' : Fin 8 ↦ (c o').maxDepth) (Finset.mem_univ o)
      simp only [List.length_cons, maxDepth_branch]; omega

/-- Exact characterization of leaf paths of `AdaptiveOctree.uniform L`. -/
theorem AdaptiveOctree.hasLeafAt_uniform_iff (L : ℕ) (path : OctreePath) :
    (AdaptiveOctree.uniform L).hasLeafAt path ↔ path.length = L := by
  induction L generalizing path with
  | zero => cases path <;> simp
  | succ m ih => cases path with | nil => simp | cons _ rest => simp [ih rest]

/-- If `t₁ ≤ t₂` (`Refines`), every leaf path of `t₂` extends a leaf path of `t₁`. -/
theorem AdaptiveOctree.hasLeafAt_exists_prefix_of_le {t₁ t₂ : AdaptiveOctree} (hle : t₁ ≤ t₂)
    {path : OctreePath} (h₂ : t₂.hasLeafAt path) :
    ∃ p₁ r : OctreePath, path = p₁ ++ r ∧ t₁.hasLeafAt p₁ := by
  induction t₁ generalizing t₂ path with
  | leaf => exact ⟨[], path, rfl, trivial⟩
  | branch _ ih =>
    cases t₂ with | leaf => exact False.elim hle | branch _ =>
    cases path with | nil => exact False.elim h₂ | cons o rest =>
    obtain ⟨p₁, r, hEq, hp₁⟩ := ih o (hle o) h₂
    exact ⟨o :: p₁, r, by rw [hEq]; rfl, hp₁⟩

/-- Every leaf path of `t₁.union t₂` extends both a leaf path of `t₁` and a leaf path of `t₂`. -/
theorem AdaptiveOctree.hasLeafAt_union_extends {t₁ t₂ : AdaptiveOctree} {path : OctreePath}
    (hu : (t₁.union t₂).hasLeafAt path) :
    (∃ p₁ r₁ : OctreePath, path = p₁ ++ r₁ ∧ t₁.hasLeafAt p₁) ∧
      (∃ p₂ r₂ : OctreePath, path = p₂ ++ r₂ ∧ t₂.hasLeafAt p₂) :=
  ⟨AdaptiveOctree.hasLeafAt_exists_prefix_of_le (le_sup_left : t₁ ≤ t₁.union t₂) hu,
   AdaptiveOctree.hasLeafAt_exists_prefix_of_le (le_sup_right : t₂ ≤ t₁.union t₂) hu⟩

/-- Physical 3D cuboid reached by descending `path : OctreePath` inside `b : Box3D`. -/
noncomputable def octreeLeafBox : Box3D → OctreePath → Box3D
  | b, [] => b
  | b, o :: rest => octreeLeafBox (octantSubbox o b) rest
@[simp, grind =] theorem octreeLeafBox_nil (b : Box3D) : octreeLeafBox b [] = b := rfl
@[simp, grind =] theorem octreeLeafBox_cons (b : Box3D) (o : Fin 8) (rest : OctreePath) :
    octreeLeafBox b (o :: rest) = octreeLeafBox (octantSubbox o b) rest := rfl

/-- Descending `octreeLeafBox` along `p₁ ++ p₂` composes leaf-box descent. -/
theorem octreeLeafBox_append (b : Box3D) (p₁ p₂ : OctreePath) :
    octreeLeafBox b (p₁ ++ p₂) = octreeLeafBox (octreeLeafBox b p₁) p₂ := by
  induction p₁ generalizing b with | nil => rfl | cons o rest ih => simp [ih]

/-- Descending `path` of length `ℓ` divides each coordinate width by `2 ^ ℓ` and volume by
`8 ^ ℓ`. -/
theorem octreeLeafBox_side_and_volume (b : Box3D) (path : OctreePath) :
    (octreeLeafBox b path).x₁ - (octreeLeafBox b path).x₀ =
        (b.x₁ - b.x₀) / (2 : ℝ) ^ path.length ∧
      (octreeLeafBox b path).y₁ - (octreeLeafBox b path).y₀ =
        (b.y₁ - b.y₀) / (2 : ℝ) ^ path.length ∧
      (octreeLeafBox b path).z₁ - (octreeLeafBox b path).z₀ =
        (b.z₁ - b.z₀) / (2 : ℝ) ^ path.length ∧
      (octreeLeafBox b path).volume = b.volume / (8 : ℝ) ^ path.length := by
  induction path generalizing b with
  | nil => simp
  | cons o rest ih =>
    obtain ⟨hx, hy, hz, hv⟩ := ih (octantSubbox o b)
    obtain ⟨hsx, hsy, hsz, hsv, _⟩ := octantSubbox_side_and_volume o b
    simp only [octreeLeafBox_cons, List.length_cons, pow_succ']
    exact ⟨by rw [hx, hsx, div_div, mul_comm 2], by rw [hy, hsy, div_div, mul_comm 2],
      by rw [hz, hsz, div_div, mul_comm 2], by rw [hv, hsv, div_div, mul_comm 8]⟩

/-- Tree-level adaptive refinement predicate asserting `IsLeafSufficientlyRefined` on every leaf
of `t` inside `rootBox` (`eq:refinement_check`). -/
def IsTreeSufficientlyRefined (p : ℕ) (rootBox : Box3D) (t : AdaptiveOctree)
    (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ path : OctreePath, t.hasLeafAt path →
    IsLeafSufficientlyRefined p rootBox (octreeLeafBox rootBox path) f ε
theorem IsTreeSufficientlyRefined_def (p : ℕ) (rootBox : Box3D) (t : AdaptiveOctree)
    (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) : IsTreeSufficientlyRefined p rootBox t f ε =
      (∀ path : OctreePath, t.hasLeafAt path →
        IsLeafSufficientlyRefined p rootBox (octreeLeafBox rootBox path) f ε) := rfl
@[simp, grind =] theorem isTreeSufficientlyRefined_iff (p : ℕ) (rootBox : Box3D)
    (t : AdaptiveOctree) (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) :
    IsTreeSufficientlyRefined p rootBox t f ε ↔ ∀ path : OctreePath, t.hasLeafAt path →
      IsLeafSufficientlyRefined p rootBox (octreeLeafBox rootBox path) f ε := Iff.rfl

/-- Every `t₁.union t₂` satisfies `IsTreeSufficientlyRefined` with zero leaf residual for any
nonzero linear combination of separable degree-`< p` polynomials. -/
theorem isTreeSufficientlyRefined_union_sep_poly {ιTerm : Type*} (s : Finset ιTerm)
    {p : ℕ} (hp : 1 ≤ p) (rootBox : Box3D) (t₁ t₂ : AdaptiveOctree) (coeff : ιTerm → ℝ)
    (P Q R : ιTerm → ℝ[X]) (hP : ∀ k ∈ s, (P k).natDegree < p)
    (hQ : ∀ k ∈ s, (Q k).natDegree < p) (hR : ∀ k ∈ s, (R k).natDegree < p)
    (hnz : ∃ xyz ∈ rootBox.boxSet, (∑ k ∈ s, coeff k • (fun xyz : ℝ × ℝ × ℝ ↦
      (P k).eval xyz.1 * (Q k).eval xyz.2.1 * (R k).eval xyz.2.2)) xyz ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let f : ℝ × ℝ × ℝ → ℝ := ∑ k ∈ s, coeff k • (fun xyz : ℝ × ℝ × ℝ ↦
      (P k).eval xyz.1 * (Q k).eval xyz.2.1 * (R k).eval xyz.2.2)
    (∀ path : OctreePath, (t₁.union t₂).hasLeafAt path →
        leafInterpResidual3D p (octreeLeafBox rootBox path) f = 0) ∧
      IsTreeSufficientlyRefined p rootBox (t₁.union t₂) f ε := by
  intro f
  exact ⟨fun path _ ↦ (isLeafSufficientlyRefined_sum_sep_poly s hp rootBox
      (octreeLeafBox rootBox path) coeff P Q R hP hQ hR hnz hε).1,
    fun path _ ↦ (isLeafSufficientlyRefined_sum_sep_poly s hp rootBox
      (octreeLeafBox rootBox path) coeff P Q R hP hQ hR hnz hε).2⟩

/-- Recursive subtree helper for bounded top-down adaptive octree refinement. -/
noncomputable def adaptiveRefineAux (p : ℕ) (rootBox curBox : Box3D)
    (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) : ℕ → AdaptiveOctree
  | 0 => .leaf
  | d + 1 => @ite AdaptiveOctree (IsLeafSufficientlyRefined p rootBox curBox f ε)
      (Classical.propDecidable _) .leaf
      (.branch fun o ↦ adaptiveRefineAux p rootBox (octantSubbox o curBox) f ε d)
@[simp, grind =] theorem adaptiveRefineAux_zero (p : ℕ) (rootBox curBox : Box3D)
    (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) : adaptiveRefineAux p rootBox curBox f ε 0 = .leaf := rfl
@[simp, grind =] theorem adaptiveRefineAux_succ (p : ℕ) (rootBox curBox : Box3D)
    (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) (d : ℕ) :
    adaptiveRefineAux p rootBox curBox f ε (d + 1) =
      @ite AdaptiveOctree (IsLeafSufficientlyRefined p rootBox curBox f ε)
        (Classical.propDecidable _) .leaf
        (.branch fun o ↦ adaptiveRefineAux p rootBox (octantSubbox o curBox) f ε d) := rfl

/-- Bounded top-down adaptive octree refinement splitting leaves failing
`IsLeafSufficientlyRefined` up to `maxDepth` (`hardware_acceleration.tex:331-333`). -/
noncomputable def adaptiveRefine (p : ℕ) (rootBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ)
    (ε : ℝ) (maxDepth : ℕ) : AdaptiveOctree := adaptiveRefineAux p rootBox rootBox f ε maxDepth
theorem adaptiveRefine_def (p : ℕ) (rootBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ) (ε : ℝ)
    (maxDepth : ℕ) :
    adaptiveRefine p rootBox f ε maxDepth =
      adaptiveRefineAux p rootBox rootBox f ε maxDepth := rfl
@[simp, grind =] theorem adaptiveRefine_apply (p : ℕ) (rootBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ)
    (ε : ℝ) (maxDepth : ℕ) :
    adaptiveRefine p rootBox f ε maxDepth =
      adaptiveRefineAux p rootBox rootBox f ε maxDepth := rfl

private lemma adaptiveRefineAux_spec (p : ℕ) (rootBox curBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ)
    (ε : ℝ) (d : ℕ) :
    (adaptiveRefineAux p rootBox curBox f ε d).maxDepth ≤ d ∧
      ∀ path : OctreePath, (adaptiveRefineAux p rootBox curBox f ε d).hasLeafAt path →
        path.length = d ∨
          IsLeafSufficientlyRefined p rootBox (octreeLeafBox curBox path) f ε := by
  classical
  induction d generalizing curBox with
  | zero =>
    refine ⟨by simp, fun path hp ↦ ?_⟩
    cases path with | nil => exact Or.inl rfl | cons _ _ => exact False.elim hp
  | succ m ih =>
    rw [adaptiveRefineAux_succ]; split_ifs with hRef
    · refine ⟨by simp, fun path hp ↦ ?_⟩
      cases path with | nil => exact Or.inr hRef | cons _ _ => exact False.elim hp
    · simp only [AdaptiveOctree.maxDepth_branch]
      refine ⟨(Nat.add_le_add_left (Finset.sup_le fun o _ ↦
          (ih (octantSubbox o curBox)).1) 1).trans_eq (Nat.add_comm 1 m), fun path hp ↦ ?_⟩
      cases path with
      | nil => exact False.elim hp
      | cons o rest =>
        rcases (ih (octantSubbox o curBox)).2 rest hp with hlen | hleaf
        · exact Or.inl (by simp [hlen])
        · exact Or.inr (by simpa [octreeLeafBox_cons] using hleaf)

/-- Termination and depth bound for `adaptiveRefine`: every leaf reaches `maxDepth` or satisfies
`IsLeafSufficientlyRefined`; if `maxDepth` is not reached, `IsTreeSufficientlyRefined` holds. -/
theorem adaptiveRefine_terminates (p : ℕ) (rootBox : Box3D) (f : ℝ × ℝ × ℝ → ℝ)
    (ε : ℝ) (maxDepth : ℕ) :
    (adaptiveRefine p rootBox f ε maxDepth).maxDepth ≤ maxDepth ∧
      (∀ path : OctreePath, (adaptiveRefine p rootBox f ε maxDepth).hasLeafAt path →
        path.length = maxDepth ∨
          IsLeafSufficientlyRefined p rootBox (octreeLeafBox rootBox path) f ε) ∧
      ((adaptiveRefine p rootBox f ε maxDepth).maxDepth < maxDepth →
        IsTreeSufficientlyRefined p rootBox (adaptiveRefine p rootBox f ε maxDepth) f ε) := by
  obtain ⟨hmax, hleaf⟩ := adaptiveRefineAux_spec p rootBox rootBox f ε maxDepth
  refine ⟨hmax, hleaf, fun hlt path hp ↦ (hleaf path hp).resolve_left fun hlen ↦ ?_⟩
  have hle := AdaptiveOctree.hasLeafAt_length_le_maxDepth hp
  rw [adaptiveRefine_apply] at hle hlt; omega

/-! ### Section 4: 2:1 Level Restriction and 4-to-1 Coarse-Interface Projected Merge -/

/-- The 2:1 octree level-restriction predicate `|(ℓ₁ : ℤ) - (ℓ₂ : ℤ)| ≤ 1`
(`hardware_acceleration.tex:334,357`). -/
def IsTwoToOneLevelRestricted (ℓ₁ ℓ₂ : ℕ) : Prop := |(ℓ₁ : ℤ) - (ℓ₂ : ℤ)| ≤ 1
theorem IsTwoToOneLevelRestricted_def (ℓ₁ ℓ₂ : ℕ) :
    IsTwoToOneLevelRestricted ℓ₁ ℓ₂ = (|(ℓ₁ : ℤ) - (ℓ₂ : ℤ)| ≤ 1) := rfl
@[simp, grind =] theorem isTwoToOneLevelRestricted_iff (ℓ₁ ℓ₂ : ℕ) :
    IsTwoToOneLevelRestricted ℓ₁ ℓ₂ ↔ |(ℓ₁ : ℤ) - (ℓ₂ : ℤ)| ≤ 1 := Iff.rfl

/-- Side length `rootSide / 2 ^ ℓ` of an octree leaf at depth `ℓ`. -/
noncomputable def octreeSideLength (rootSide : ℝ) (ℓ : ℕ) : ℝ := rootSide / (2 : ℝ) ^ ℓ
theorem octreeSideLength_def (rootSide : ℝ) (ℓ : ℕ) :
    octreeSideLength rootSide ℓ = rootSide / (2 : ℝ) ^ ℓ := rfl
@[simp, grind =] theorem octreeSideLength_apply (rootSide : ℝ) (ℓ : ℕ) :
    octreeSideLength rootSide ℓ = rootSide / (2 : ℝ) ^ ℓ := rfl

/-- On a cube of side `rootSide`, `octreeLeafBox rootBox path` has side
`octreeSideLength rootSide path.length` and volume `octreeSideLength rootSide path.length ^ 3`. -/
theorem octreeLeafBox_sideLength {rootBox : Box3D} {rootSide : ℝ}
    (hx : rootBox.x₁ - rootBox.x₀ = rootSide) (hy : rootBox.y₁ - rootBox.y₀ = rootSide)
    (hz : rootBox.z₁ - rootBox.z₀ = rootSide) (path : OctreePath) :
    (octreeLeafBox rootBox path).x₁ - (octreeLeafBox rootBox path).x₀ =
        octreeSideLength rootSide path.length ∧
      (octreeLeafBox rootBox path).y₁ - (octreeLeafBox rootBox path).y₀ =
        octreeSideLength rootSide path.length ∧
      (octreeLeafBox rootBox path).z₁ - (octreeLeafBox rootBox path).z₀ =
        octreeSideLength rootSide path.length ∧
      (octreeLeafBox rootBox path).volume = octreeSideLength rootSide path.length ^ 3 := by
  obtain ⟨hx', hy', hz', hv'⟩ := octreeLeafBox_side_and_volume rootBox path
  exact ⟨by rw [hx', hx, octreeSideLength_apply], by rw [hy', hy, octreeSideLength_apply],
    by rw [hz', hz, octreeSideLength_apply], by
      rw [hv', Box3D.volume_apply, hx, hy, hz, octreeSideLength_apply, div_pow, ← pow_mul,
        mul_comm path.length 3, pow_mul]
      norm_num; ring⟩

/-- **2:1 Level-Restriction Side-Length Equivalence (`hardware_acceleration.tex:334`)**:
For `0 < rootSide`, neighboring leaves at depths `ℓ₁, ℓ₂` satisfy `IsTwoToOneLevelRestricted` iff
`ℓ₁ ≤ ℓ₂ + 1 ∧ ℓ₂ ≤ ℓ₁ + 1`, iff neither leaf's side length exceeds twice the other's. -/
theorem isTwoToOneLevelRestricted_iff_sideLength {rootSide : ℝ} (hRoot : 0 < rootSide)
    (ℓ₁ ℓ₂ : ℕ) :
    (IsTwoToOneLevelRestricted ℓ₁ ℓ₂ ↔ ℓ₁ ≤ ℓ₂ + 1 ∧ ℓ₂ ≤ ℓ₁ + 1) ∧
      (IsTwoToOneLevelRestricted ℓ₁ ℓ₂ ↔
        octreeSideLength rootSide ℓ₁ ≤ 2 * octreeSideLength rootSide ℓ₂ ∧
          octreeSideLength rootSide ℓ₂ ≤ 2 * octreeSideLength rootSide ℓ₁) := by
  have hnat : IsTwoToOneLevelRestricted ℓ₁ ℓ₂ ↔ ℓ₁ ≤ ℓ₂ + 1 ∧ ℓ₂ ≤ ℓ₁ + 1 := by
    rw [isTwoToOneLevelRestricted_iff, abs_le]; omega
  have hside : ∀ a b : ℕ,
      octreeSideLength rootSide a ≤ 2 * octreeSideLength rootSide b ↔ b ≤ a + 1 := fun a b ↦ by
    rw [octreeSideLength_apply, octreeSideLength_apply, mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by positivity),
      show rootSide * (2 : ℝ) ^ b ≤ 2 * rootSide * (2 : ℝ) ^ a ↔
          (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (a + 1) from by
        rw [pow_succ']; exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hRoot,
          fun h ↦ by nlinarith⟩,
      pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
  exact ⟨hnat, by rw [hnat, hside ℓ₁ ℓ₂, hside ℓ₂ ℓ₁, and_comm]⟩

/-- **Exact 4-to-1 Fine-to-Coarse Panel Ratio (`hardware_acceleration.tex:357`)**:
Under `IsTwoToOneLevelRestricted ℓCoarse ℓFine` with `ℓCoarse < ℓFine`, `ℓFine = ℓCoarse + 1` and
`(2 ^ (ℓFine - ℓCoarse)) ^ 2 = 4`. -/
theorem twoToOne_panel_ratio_four {ℓCoarse ℓFine : ℕ} (hlt : ℓCoarse < ℓFine)
    (h21 : IsTwoToOneLevelRestricted ℓCoarse ℓFine) :
    ℓFine = ℓCoarse + 1 ∧ (2 ^ (ℓFine - ℓCoarse)) ^ 2 = 4 := by
  have heq : ℓFine = ℓCoarse + 1 := by rw [isTwoToOneLevelRestricted_iff, abs_le] at h21; omega
  exact ⟨heq, by rw [heq, Nat.add_sub_cancel_left]; norm_num⟩

/-- Two `Box3D` cuboids share a non-degenerate face portion along `x`, `y`, or `z`. -/
def BoxesShareFace (b₁ b₂ : Box3D) : Prop :=
  ((b₁.x₁ = b₂.x₀ ∨ b₂.x₁ = b₁.x₀) ∧
      max b₁.y₀ b₂.y₀ < min b₁.y₁ b₂.y₁ ∧ max b₁.z₀ b₂.z₀ < min b₁.z₁ b₂.z₁) ∨
    ((b₁.y₁ = b₂.y₀ ∨ b₂.y₁ = b₁.y₀) ∧
      max b₁.x₀ b₂.x₀ < min b₁.x₁ b₂.x₁ ∧ max b₁.z₀ b₂.z₀ < min b₁.z₁ b₂.z₁) ∨
    ((b₁.z₁ = b₂.z₀ ∨ b₂.z₁ = b₁.z₀) ∧
      max b₁.x₀ b₂.x₀ < min b₁.x₁ b₂.x₁ ∧ max b₁.y₀ b₂.y₀ < min b₁.y₁ b₂.y₁)
theorem BoxesShareFace_def (b₁ b₂ : Box3D) : BoxesShareFace b₁ b₂ =
    (((b₁.x₁ = b₂.x₀ ∨ b₂.x₁ = b₁.x₀) ∧ max b₁.y₀ b₂.y₀ < min b₁.y₁ b₂.y₁ ∧
        max b₁.z₀ b₂.z₀ < min b₁.z₁ b₂.z₁) ∨
      ((b₁.y₁ = b₂.y₀ ∨ b₂.y₁ = b₁.y₀) ∧ max b₁.x₀ b₂.x₀ < min b₁.x₁ b₂.x₁ ∧
        max b₁.z₀ b₂.z₀ < min b₁.z₁ b₂.z₁) ∨
      ((b₁.z₁ = b₂.z₀ ∨ b₂.z₁ = b₁.z₀) ∧ max b₁.x₀ b₂.x₀ < min b₁.x₁ b₂.x₁ ∧
        max b₁.y₀ b₂.y₀ < min b₁.y₁ b₂.y₁)) := rfl
@[simp, grind =] theorem boxesShareFace_iff (b₁ b₂ : Box3D) : BoxesShareFace b₁ b₂ ↔
    ((b₁.x₁ = b₂.x₀ ∨ b₂.x₁ = b₁.x₀) ∧ max b₁.y₀ b₂.y₀ < min b₁.y₁ b₂.y₁ ∧
        max b₁.z₀ b₂.z₀ < min b₁.z₁ b₂.z₁) ∨
      ((b₁.y₁ = b₂.y₀ ∨ b₂.y₁ = b₁.y₀) ∧ max b₁.x₀ b₂.x₀ < min b₁.x₁ b₂.x₁ ∧
        max b₁.z₀ b₂.z₀ < min b₁.z₁ b₂.z₁) ∨
      ((b₁.z₁ = b₂.z₀ ∨ b₂.z₁ = b₁.z₀) ∧ max b₁.x₀ b₂.x₀ < min b₁.x₁ b₂.x₁ ∧
        max b₁.y₀ b₂.y₀ < min b₁.y₁ b₂.y₁) := Iff.rfl

/-- Two distinct leaves `p₁, p₂` of `t` are spatial face-adjacent neighbors in `rootBox`. -/
def OctreeLeafNeighbor (t : AdaptiveOctree) (rootBox : Box3D)
    (p₁ p₂ : OctreePath) : Prop :=
  t.hasLeafAt p₁ ∧ t.hasLeafAt p₂ ∧ p₁ ≠ p₂ ∧
    BoxesShareFace (octreeLeafBox rootBox p₁) (octreeLeafBox rootBox p₂)
theorem OctreeLeafNeighbor_def (t : AdaptiveOctree) (rootBox : Box3D) (p₁ p₂ : OctreePath) :
    OctreeLeafNeighbor t rootBox p₁ p₂ = (t.hasLeafAt p₁ ∧ t.hasLeafAt p₂ ∧ p₁ ≠ p₂ ∧
      BoxesShareFace (octreeLeafBox rootBox p₁) (octreeLeafBox rootBox p₂)) := rfl
@[simp, grind =] theorem octreeLeafNeighbor_iff (t : AdaptiveOctree) (rootBox : Box3D)
    (p₁ p₂ : OctreePath) :
    OctreeLeafNeighbor t rootBox p₁ p₂ ↔ t.hasLeafAt p₁ ∧ t.hasLeafAt p₂ ∧ p₁ ≠ p₂ ∧
      BoxesShareFace (octreeLeafBox rootBox p₁) (octreeLeafBox rootBox p₂) := Iff.rfl

/-- Spatial 2:1 level-restriction property on `t : AdaptiveOctree` over `rootBox`. -/
def AdaptiveOctree.IsTwoToOneLeafRestricted (t : AdaptiveOctree) (rootBox : Box3D) : Prop :=
  ∀ p₁ p₂ : OctreePath, OctreeLeafNeighbor t rootBox p₁ p₂ →
    IsTwoToOneLevelRestricted p₁.length p₂.length
theorem AdaptiveOctree.IsTwoToOneLeafRestricted_def (t : AdaptiveOctree) (rootBox : Box3D) :
    t.IsTwoToOneLeafRestricted rootBox = (∀ p₁ p₂ : OctreePath,
      OctreeLeafNeighbor t rootBox p₁ p₂ → IsTwoToOneLevelRestricted p₁.length p₂.length) := rfl
@[simp, grind =] theorem AdaptiveOctree.isTwoToOneLeafRestricted_iff (t : AdaptiveOctree)
    (rootBox : Box3D) :
    t.IsTwoToOneLeafRestricted rootBox ↔ ∀ p₁ p₂ : OctreePath,
      OctreeLeafNeighbor t rootBox p₁ p₂ →
        IsTwoToOneLevelRestricted p₁.length p₂.length := Iff.rfl

/-- Every uniform depth-`L` octree satisfies `IsTwoToOneLeafRestricted` over any `rootBox`. -/
theorem AdaptiveOctree.isTwoToOneLeafRestricted_uniform (L : ℕ) (rootBox : Box3D) :
    (AdaptiveOctree.uniform L).IsTwoToOneLeafRestricted rootBox := by
  intro p₁ p₂ ⟨h₁, h₂, _, _⟩
  rw [AdaptiveOctree.hasLeafAt_uniform_iff] at h₁ h₂
  rw [isTwoToOneLevelRestricted_iff, h₁, h₂, sub_self, abs_zero]; norm_num

/-- Concrete 2-level nonuniform 2:1-restricted octree (`15` leaves of depths `1` and `2`). -/
def nonuniformTwoToOneOctree : AdaptiveOctree :=
  .branch fun o ↦ if o = 1 then AdaptiveOctree.uniform 1 else .leaf
theorem nonuniformTwoToOneOctree_def : nonuniformTwoToOneOctree =
    .branch fun o ↦ if o = 1 then AdaptiveOctree.uniform 1 else .leaf := rfl
@[simp, grind =] theorem nonuniformTwoToOneOctree_hasLeafAt_iff (path : OctreePath) :
    nonuniformTwoToOneOctree.hasLeafAt path ↔
      (∃ o : Fin 8, o ≠ 1 ∧ path = [o]) ∨ (∃ o₂ : Fin 8, path = [1, o₂]) := by
  cases path with
  | nil => simp [nonuniformTwoToOneOctree]
  | cons o rest =>
    by_cases ho : o = 1
    · subst ho; simp only [nonuniformTwoToOneOctree, AdaptiveOctree.hasLeafAt_branch_cons,
        ↓reduceIte, AdaptiveOctree.hasLeafAt_uniform_iff, List.cons.injEq]
      cases rest with | nil => simp | cons _ r => cases r <;> simp
    · simp only [nonuniformTwoToOneOctree, AdaptiveOctree.hasLeafAt_branch_cons, ho, ↓reduceIte,
        List.cons.injEq]
      cases rest <;> simp [ho]

private lemma oct01_symm : octantEquiv.symm (0 : Fin 8) = ((false, false), false) ∧
    octantEquiv.symm (1 : Fin 8) = ((false, false), true) := by decide

/-- **Concrete Nonuniform 2:1-Restricted Octree Witness**: `nonuniformTwoToOneOctree` is
nonuniform (`leafCount = 15`, `maxDepth = 2`), satisfies `IsTwoToOneLeafRestricted` over every
`rootBox`, has face-adjacent neighbors `[0]` and `[1, 0]` on `unitBox3D` with side ratio `2 : 1`,
and yields 4-to-1 panel ratio `4`. -/
theorem nonuniformTwoToOneOctree_witness (rootBox : Box3D) :
    nonuniformTwoToOneOctree.leafCount = 15 ∧ nonuniformTwoToOneOctree.maxDepth = 2 ∧
      nonuniformTwoToOneOctree.IsTwoToOneLeafRestricted rootBox ∧
      OctreeLeafNeighbor nonuniformTwoToOneOctree unitBox3D [0] [1, 0] ∧
      (octreeLeafBox unitBox3D [0]).x₁ - (octreeLeafBox unitBox3D [0]).x₀ =
        2 * ((octreeLeafBox unitBox3D [1, 0]).x₁ - (octreeLeafBox unitBox3D [1, 0]).x₀) ∧
      ([1, 0] : OctreePath).length = ([0] : OctreePath).length + 1 ∧
      (2 ^ (([1, 0] : OctreePath).length - ([0] : OctreePath).length)) ^ 2 = 4 := by
  have hmd : nonuniformTwoToOneOctree.maxDepth = 2 := by
    have hsup : (Finset.univ.sup fun o : Fin 8 ↦
        (if o = (1 : Fin 8) then AdaptiveOctree.uniform 1 else .leaf).maxDepth) = 1 :=
      le_antisymm (Finset.sup_le fun o _ ↦ by split_ifs <;> simp)
        (Finset.le_sup_of_le (Finset.mem_univ (1 : Fin 8)) (by simp))
    simp only [nonuniformTwoToOneOctree, AdaptiveOctree.maxDepth_branch, hsup]
  have h21 : ∀ rb : Box3D, nonuniformTwoToOneOctree.IsTwoToOneLeafRestricted rb := by
    intro rb p₁ p₂ ⟨hp₁, hp₂, _, _⟩; rw [nonuniformTwoToOneOctree_hasLeafAt_iff] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rcases hp₂ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [isTwoToOneLevelRestricted_iff]
  have hnbr : OctreeLeafNeighbor nonuniformTwoToOneOctree unitBox3D [0] [1, 0] := by
    refine ⟨by simp, by simp, by decide, ?_⟩
    simp only [boxesShareFace_iff, octreeLeafBox_cons, octreeLeafBox_nil, octantSubbox,
      oct01_symm.1, oct01_symm.2, halfIntervalLo_apply, halfIntervalHi_apply, unitBox3D_x₀,
      unitBox3D_x₁, unitBox3D_y₀, unitBox3D_y₁, unitBox3D_z₀, unitBox3D_z₁, Bool.false_eq_true,
      ↓reduceIte]
    right; right; norm_num
  have hpanel := twoToOne_panel_ratio_four (by simp : ([0] : OctreePath).length < ([1, 0] :
    OctreePath).length) (h21 unitBox3D [0] [1, 0] hnbr)
  exact ⟨by simp [nonuniformTwoToOneOctree, AdaptiveOctree.leafCount_branch, Fin.sum_univ_eight],
    hmd, h21 rootBox, hnbr, by
      simp only [octreeLeafBox_cons, octreeLeafBox_nil, octantSubbox, oct01_symm.1, oct01_symm.2,
        halfIntervalLo_apply, halfIntervalHi_apply, unitBox3D_x₀, unitBox3D_x₁,
        Bool.false_eq_true, ↓reduceIte]; norm_num, hpanel.1, hpanel.2⟩

/-- Non-2:1-restricted octree placing an unrefined octant (`[0]`, subtree depth `0`) adjacent to
a twice-refined octant leaf (`[1, 0, 0]`, subtree depth `2`). -/
def nonTwoToOneOctree : AdaptiveOctree :=
  .branch fun o ↦
    if o = 1 then .branch (fun o' ↦ if o' = 0 then AdaptiveOctree.uniform 1 else .leaf) else .leaf
theorem nonTwoToOneOctree_def : nonTwoToOneOctree =
    .branch fun o ↦ if o = 1 then .branch (fun o' ↦
      if o' = 0 then AdaptiveOctree.uniform 1 else .leaf) else .leaf := rfl

/-- **Negative Non-2:1-Restricted Counterexample**: `[0]` (depth `1`, subtree depth `0`) and
`[1, 0, 0]` (depth `3`, subtree depth `2`) are neighbors refuting `IsTwoToOneLeafRestricted`. -/
theorem not_isTwoToOneLeafRestricted_nonTwoToOneOctree :
    OctreeLeafNeighbor nonTwoToOneOctree unitBox3D [0] [1, 0, 0] ∧
      ¬ IsTwoToOneLevelRestricted ([0] : OctreePath).length ([1, 0, 0] : OctreePath).length ∧
      ¬ nonTwoToOneOctree.IsTwoToOneLeafRestricted unitBox3D := by
  have hnbr : OctreeLeafNeighbor nonTwoToOneOctree unitBox3D [0] [1, 0, 0] := by
    refine ⟨by simp [nonTwoToOneOctree], by simp [nonTwoToOneOctree], by decide, ?_⟩
    simp only [boxesShareFace_iff, octreeLeafBox_cons, octreeLeafBox_nil, octantSubbox,
      oct01_symm.1, oct01_symm.2, halfIntervalLo_apply, halfIntervalHi_apply, unitBox3D_x₀,
      unitBox3D_x₁, unitBox3D_y₀, unitBox3D_y₁, unitBox3D_z₀, unitBox3D_z₁, Bool.false_eq_true,
      ↓reduceIte]
    right; right; norm_num
  have hnot : ¬ IsTwoToOneLevelRestricted ([0] : OctreePath).length
      ([1, 0, 0] : OctreePath).length := by simp [isTwoToOneLevelRestricted_iff]
  exact ⟨hnbr, hnot, fun h21 ↦ hnot (h21 [0] [1, 0, 0] hnbr)⟩

/-- Half-interval Gauss--Legendre node on `[-1, 0]` (`false`) or `[0, 1]` (`true`). -/
noncomputable def glHalfNode (q : ℕ) (half : Bool) (i : Fin q) : ℝ :=
  affineNode (halfIntervalLo (-1) 1 half) (halfIntervalHi (-1) 1 half) (glNode q i)
theorem glHalfNode_def (q : ℕ) (half : Bool) (i : Fin q) : glHalfNode q half i =
    affineNode (halfIntervalLo (-1) 1 half) (halfIntervalHi (-1) 1 half) (glNode q i) := rfl
@[simp, grind =] theorem glHalfNode_apply (q : ℕ) (half : Bool) (i : Fin q) :
    glHalfNode q half i =
      affineNode (halfIntervalLo (-1) 1 half) (halfIntervalHi (-1) 1 half) (glNode q i) := rfl

/-- One-dimensional Gauss--Legendre 1-to-2 half-panel prolongation block. -/
noncomputable def glHalfInterp1D (q : ℕ) (half : Bool) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ (Lagrange.basis Finset.univ (glNode q) j).eval (glHalfNode q half i)
theorem glHalfInterp1D_def (q : ℕ) (half : Bool) : glHalfInterp1D q half = Matrix.of fun i j ↦
    (Lagrange.basis Finset.univ (glNode q) j).eval (glHalfNode q half i) := rfl
@[simp, grind =] theorem glHalfInterp1D_apply (q : ℕ) (half : Bool) (i j : Fin q) :
    glHalfInterp1D q half i j =
      (Lagrange.basis Finset.univ (glNode q) j).eval (glHalfNode q half i) := rfl

/-- Exact polynomial reproduction for `glHalfInterp1D` on polynomials of degree `< q`
(`1 ≤ q`). -/
theorem glHalfInterp1D_mulVec_eval_poly {q : ℕ} (hq : 1 ≤ q) (half : Bool) {poly : ℝ[X]}
    (hdeg : poly.natDegree < q) :
    glHalfInterp1D q half *ᵥ (fun j ↦ poly.eval (glNode q j)) =
      fun i ↦ poly.eval (glHalfNode q half i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq; ext i
  have hrec := Lagrange.nodalReconstruct_eval_poly (injective_glNode (m + 1))
    (by omega : poly.natDegree ≤ m) (glHalfNode (m + 1) half i)
  simpa [Matrix.mulVec, dotProduct, glHalfInterp1D_apply, Lagrange.nodalReconstruct_apply,
    smul_eq_mul, mul_comm] using hrec

/-- Unit-interval Gauss--Legendre quadrature weight `w_k > 0` associated to `glNode q k`. -/
noncomputable def glUnitWeight (q : ℕ) (k : Fin q) : ℝ :=
  (Quadrature.gaussLegendreUnitRule (q - 1)).weights ⟨k.val, by omega⟩
theorem glUnitWeight_def (q : ℕ) (k : Fin q) :
    glUnitWeight q k = (Quadrature.gaussLegendreUnitRule (q - 1)).weights ⟨k.val, by omega⟩ := rfl
@[simp, grind =] theorem glUnitWeight_apply (q : ℕ) (k : Fin q) :
    glUnitWeight q k = (Quadrature.gaussLegendreUnitRule (q - 1)).weights ⟨k.val, by omega⟩ := rfl

/-- One-dimensional quadrature-weighted `L^2` half-panel projection block. -/
noncomputable def glHalfProject1D (q : ℕ) (half : Bool) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i k ↦ (glUnitWeight q k / (2 * glUnitWeight q i)) * glHalfInterp1D q half k i
theorem glHalfProject1D_def (q : ℕ) (half : Bool) : glHalfProject1D q half = Matrix.of fun i k ↦
    (glUnitWeight q k / (2 * glUnitWeight q i)) * glHalfInterp1D q half k i := rfl
@[simp, grind =] theorem glHalfProject1D_apply (q : ℕ) (half : Bool) (i k : Fin q) :
    glHalfProject1D q half i k =
      (glUnitWeight q k / (2 * glUnitWeight q i)) * glHalfInterp1D q half k i := rfl

private lemma glHalfProject1D_mul_interp_sum_eq_one {q : ℕ} (hq : 1 ≤ q) :
    glHalfProject1D q false * glHalfInterp1D q false +
      glHalfProject1D q true * glHalfInterp1D q true = 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hq
  set Q := Quadrature.gaussLegendreUnitRule M
  have hExact := Quadrature.isExactOfDegree_gaussLegendreUnitRule M
  have hPos := Quadrature.isPositive_gaussLegendreUnitRule M
  have hinj := injective_glNode (M + 1)
  ext i j
  set bi := Lagrange.basis Finset.univ (glNode (M + 1)) i
  set bj := Lagrange.basis Finset.univ (glNode (M + 1)) j
  set prodPoly := bi * bj
  have hdeg_b : ∀ r : Fin (M + 1),
      (Lagrange.basis Finset.univ (glNode (M + 1)) r).natDegree ≤ M := fun r ↦ by
    apply Polynomial.natDegree_le_of_degree_le
    rw [Lagrange.degree_basis hinj.injOn (Finset.mem_univ r)]; simp
  have hdeg_prod : prodPoly.natDegree ≤ 2 * M + 1 :=
    Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hdeg_b i) (hdeg_b j)).trans (by omega))
  have hint_coarse := hExact.evalInterval_poly (-1) 2 hdeg_prod
  have hint_lo := hExact.evalInterval_poly (-1) 1 hdeg_prod
  have hint_hi := hExact.evalInterval_poly 0 1 hdeg_prod
  have hglUnit : ∀ m : Fin (M + 1),
      glNode (M + 1) m = 2 * Quadrature.gaussLegendreUnitNodes M m - 1 := fun m ↦ by
    rw [glNode_apply]; rfl
  have hnode_coarse : ∀ m : Fin (M + 1), -1 + 2 * Q.nodes m = glNode (M + 1) m := fun m ↦ by
    dsimp only [Q]; rw [Quadrature.gaussLegendreUnitRule_nodes, hglUnit]; ring
  have hnode : ∀ (half : Bool) (m : Fin (M + 1)),
      (if half then 0 else -1) + Q.nodes m = glHalfNode (M + 1) half m := fun half m ↦ by
    dsimp only [Q, glHalfNode, halfIntervalLo, halfIntervalHi]
    rw [Quadrature.gaussLegendreUnitRule_nodes, affineNode_apply, hglUnit]
    cases half <;> simp <;> ring
  have hsum_coarse : Q.evalInterval (-1) 2 (fun t ↦ prodPoly.eval t) =
      2 * (if i = j then Q.weights i else 0) := by
    rw [Quadrature.UnitRule.evalInterval_apply]
    simp only [smul_eq_mul, hnode_coarse, prodPoly, Polynomial.eval_mul]
    congr 1
    refine (Finset.sum_eq_single i (fun m _ hmi ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
    · rw [show bi.eval (glNode (M + 1) m) = 0 from
        Lagrange.eval_basis_of_ne (Ne.symm hmi) (Finset.mem_univ m), zero_mul, mul_zero]
    · rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i), one_mul]
      by_cases hij : i = j
      · subst hij; rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i), mul_one]; simp
      · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i), mul_zero]; simp [hij]
  have hEqSum : Q.evalInterval (-1) 1 (fun t ↦ prodPoly.eval t) +
      Q.evalInterval 0 1 (fun t ↦ prodPoly.eval t) =
        2 * (if i = j then Q.weights i else 0) := by
    have hcont : Continuous (fun t : ℝ ↦ prodPoly.eval t) :=
      continuous_iff_continuousAt.mpr fun x ↦ (prodPoly.hasDerivAt x).continuousAt
    rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hint_coarse
    rw [hint_lo, hint_hi, show (-1 : ℝ) + 1 = 0 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num,
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _), ← hint_coarse, hsum_coarse]
  have h2wi_ne : 2 * Q.weights i ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (hPos i))
  have hterm_eq : ∀ half : Bool,
      (∑ k : Fin (M + 1), glHalfProject1D (M + 1) half i k * glHalfInterp1D (M + 1) half k j) =
      Q.evalInterval (if half then 0 else -1) 1 (fun t ↦ prodPoly.eval t) /
        (2 * Q.weights i) := fun half ↦ by
    rw [Quadrature.UnitRule.evalInterval_apply, one_smul, Finset.sum_div]
    simp only [glHalfProject1D_apply, glHalfInterp1D_apply, glUnitWeight_apply]
    change (∑ k : Fin (M + 1), Q.weights k / (2 * Q.weights i) *
        bi.eval (glHalfNode (M + 1) half k) * bj.eval (glHalfNode (M + 1) half k)) = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hnode half k]; cases half <;> simp [prodPoly, one_mul, smul_eq_mul] <;> ring
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
  rw [hterm_eq false, hterm_eq true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← add_div, hEqSum]
  split_ifs <;> simp [div_self h2wi_ne]

/-- Precomputed 2D Gauss--Legendre 1-to-4 panel prolongation matrix
(`hardware_acceleration.tex:357`). -/
noncomputable def glPanelProlong1To4_2D (q : ℕ) : Matrix (Fin 4 × Fin (q ^ 2)) (Fin (q ^ 2)) ℝ :=
  Matrix.of fun qi col ↦
    (Matrix.reindex (gridEquiv2D q) (gridEquiv2D q)
      (glHalfInterp1D q (quadrantEquiv.symm qi.1).1 ⊗ₖ
        glHalfInterp1D q (quadrantEquiv.symm qi.1).2)) qi.2 col
theorem glPanelProlong1To4_2D_def (q : ℕ) : glPanelProlong1To4_2D q = Matrix.of fun qi col ↦
    (Matrix.reindex (gridEquiv2D q) (gridEquiv2D q)
      (glHalfInterp1D q (quadrantEquiv.symm qi.1).1 ⊗ₖ
        glHalfInterp1D q (quadrantEquiv.symm qi.1).2)) qi.2 col := rfl
@[simp, grind =] theorem glPanelProlong1To4_2D_apply (q : ℕ)
    (qi : Fin 4 × Fin (q ^ 2)) (col : Fin (q ^ 2)) :
    glPanelProlong1To4_2D q qi col = (Matrix.reindex (gridEquiv2D q) (gridEquiv2D q)
      (glHalfInterp1D q (quadrantEquiv.symm qi.1).1 ⊗ₖ
        glHalfInterp1D q (quadrantEquiv.symm qi.1).2)) qi.2 col := rfl

/-- Precomputed 2D Gauss--Legendre 4-to-1 panel `L^2`-projection matrix
(`hardware_acceleration.tex:357`). -/
noncomputable def glPanelProject4To1_2D (q : ℕ) : Matrix (Fin (q ^ 2)) (Fin 4 × Fin (q ^ 2)) ℝ :=
  Matrix.of fun row qi ↦
    (Matrix.reindex (gridEquiv2D q) (gridEquiv2D q)
      (glHalfProject1D q (quadrantEquiv.symm qi.1).1 ⊗ₖ
        glHalfProject1D q (quadrantEquiv.symm qi.1).2)) row qi.2
theorem glPanelProject4To1_2D_def (q : ℕ) : glPanelProject4To1_2D q = Matrix.of fun row qi ↦
    (Matrix.reindex (gridEquiv2D q) (gridEquiv2D q)
      (glHalfProject1D q (quadrantEquiv.symm qi.1).1 ⊗ₖ
        glHalfProject1D q (quadrantEquiv.symm qi.1).2)) row qi.2 := rfl
@[simp, grind =] theorem glPanelProject4To1_2D_apply (q : ℕ) (row : Fin (q ^ 2))
    (qi : Fin 4 × Fin (q ^ 2)) :
    glPanelProject4To1_2D q row qi = (Matrix.reindex (gridEquiv2D q) (gridEquiv2D q)
      (glHalfProject1D q (quadrantEquiv.symm qi.1).1 ⊗ₖ
        glHalfProject1D q (quadrantEquiv.symm qi.1).2)) row qi.2 := rfl

/-- **Exact 2D Gauss--Legendre 4-to-1 Projection Left-Inverse & Polynomial Reproduction**:
For every `1 ≤ q`:
1. `glPanelProject4To1_2D q * glPanelProlong1To4_2D q = 1`;
2. `glPanelProlong1To4_2D q` reproduces constant vectors `1` across all four child sub-panels;
3. Prolongation followed by 4-to-1 projection recovers every coarse vector `gCoarse`. -/
theorem glPanelProject4To1_2D_mul_prolong {q : ℕ} (hq : 1 ≤ q) :
    glPanelProject4To1_2D q * glPanelProlong1To4_2D q = 1 ∧
      glPanelProlong1To4_2D q *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      ∀ gCoarse : Fin (q ^ 2) → ℝ,
        glPanelProject4To1_2D q *ᵥ (glPanelProlong1To4_2D q *ᵥ gCoarse) = gCoarse := by
  have hLeftInv : glPanelProject4To1_2D q * glPanelProlong1To4_2D q = 1 := by
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    let idxR := (gridEquiv2D q).symm r
    let idxC := (gridEquiv2D q).symm c
    have hquad : ∀ quad : Fin 4,
        (∑ m : Fin (q ^ 2), glPanelProject4To1_2D q r (quad, m) *
          glPanelProlong1To4_2D q (quad, m) c) =
        (glHalfProject1D q (quadrantEquiv.symm quad).1 *
            glHalfInterp1D q (quadrantEquiv.symm quad).1) idxR.1 idxC.1 *
          (glHalfProject1D q (quadrantEquiv.symm quad).2 *
            glHalfInterp1D q (quadrantEquiv.symm quad).2) idxR.2 idxC.2 := fun quad ↦ by
      rw [← Equiv.sum_comp (gridEquiv2D q)]
      simp only [glPanelProject4To1_2D_apply, glPanelProlong1To4_2D_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hquad]
    rw [← Equiv.sum_comp quadrantEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfactor : ∀ A B : Matrix (Fin q) (Fin q) ℝ,
        (A idxR.1 idxC.1 * A idxR.2 idxC.2 + A idxR.1 idxC.1 * B idxR.2 idxC.2) +
          (B idxR.1 idxC.1 * A idxR.2 idxC.2 + B idxR.1 idxC.1 * B idxR.2 idxC.2) =
          (B + A) idxR.1 idxC.1 * (B + A) idxR.2 idxC.2 := fun _ _ ↦ by
      simp only [Matrix.add_apply]; ring
    rw [hfactor, glHalfProject1D_mul_interp_sum_eq_one hq]
    simp only [Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp [idxR, idxC]
    · simp only [hrc, ↓reduceIte]
      by_cases h1 : idxR.1 = idxC.1
      · have h2 : idxR.2 ≠ idxC.2 := fun h2 ↦
          hrc ((gridEquiv2D q).symm.injective (Prod.ext h1 h2))
        simp [h1, h2]
      · simp [h1]
  have hConst : glPanelProlong1To4_2D q *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    have hOne1D : ∀ half : Bool, glHalfInterp1D q half *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := fun b ↦ by
      simpa using glHalfInterp1D_mulVec_eval_poly hq b (poly := 1)
        (by rw [Polynomial.natDegree_one]; omega)
    ext ⟨quad, idx⟩
    simp only [Matrix.mulVec, dotProduct, glPanelProlong1To4_2D_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, mul_one]
    rw [← Equiv.sum_comp (gridEquiv2D q)]
    simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hA := congrFun (hOne1D (quadrantEquiv.symm quad).1) ((gridEquiv2D q).symm idx).1
    have hB := congrFun (hOne1D (quadrantEquiv.symm quad).2) ((gridEquiv2D q).symm idx).2
    simp only [Matrix.mulVec, dotProduct, mul_one] at hA hB; rw [hA, hB, mul_one]
  exact ⟨hLeftInv, hConst, fun gCoarse ↦ by
    rw [Matrix.mulVec_mulVec, hLeftInv, Matrix.one_mulVec]⟩

section ProjectedMerge

variable {𝕜 : Type*} [CommRing 𝕜] {ιExt ιFine ιCoarse : Type*}

/-- Coarse-interface projected block `B_proj = B * P_{1→4}` (`hardware_acceleration.tex:355`). -/
def projectedMergeB [Fintype ιFine] (B : Matrix ιExt ιFine 𝕜) (prolong : Matrix ιFine ιCoarse 𝕜) :
    Matrix ιExt ιCoarse 𝕜 := B * prolong
theorem projectedMergeB_def [Fintype ιFine] (B : Matrix ιExt ιFine 𝕜)
    (prolong : Matrix ιFine ιCoarse 𝕜) : projectedMergeB B prolong = B * prolong := rfl
@[simp, grind =] theorem projectedMergeB_apply [Fintype ιFine] (B : Matrix ιExt ιFine 𝕜)
    (prolong : Matrix ιFine ιCoarse 𝕜) (r : ιExt) (c : ιCoarse) :
    projectedMergeB B prolong r c = (B * prolong) r c := rfl

/-- Coarse-interface projected block `C_proj = P_{4→1} * C` (`hardware_acceleration.tex:355`). -/
def projectedMergeC [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜) (C : Matrix ιFine ιExt 𝕜) :
    Matrix ιCoarse ιExt 𝕜 := proj * C
theorem projectedMergeC_def [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜)
    (C : Matrix ιFine ιExt 𝕜) : projectedMergeC proj C = proj * C := rfl
@[simp, grind =] theorem projectedMergeC_apply [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜)
    (C : Matrix ιFine ιExt 𝕜) (r : ιCoarse) (c : ιExt) :
    projectedMergeC proj C r c = (proj * C) r c := rfl

/-- Coarse-interface `D_proj = P_{4→1} * D * P_{1→4}` (`hardware_acceleration.tex:355`). -/
def projectedMergeD [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜) (D : Matrix ιFine ιFine 𝕜)
    (prolong : Matrix ιFine ιCoarse 𝕜) : Matrix ιCoarse ιCoarse 𝕜 := proj * D * prolong
theorem projectedMergeD_def [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜)
    (D : Matrix ιFine ιFine 𝕜) (prolong : Matrix ιFine ιCoarse 𝕜) :
    projectedMergeD proj D prolong = proj * D * prolong := rfl
@[simp, grind =] theorem projectedMergeD_apply [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜)
    (D : Matrix ιFine ιFine 𝕜) (prolong : Matrix ιFine ιCoarse 𝕜) (r c : ιCoarse) :
    projectedMergeD proj D prolong r c = (proj * D * prolong) r c := rfl

/-- Coarse-interface projected particular jump `h_{int, proj} = P_{4→1} h_{int}`. -/
def projectedMergeHInt [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜) (hInt : ιFine → 𝕜) :
    ιCoarse → 𝕜 := proj *ᵥ hInt
theorem projectedMergeHInt_def [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜)
    (hInt : ιFine → 𝕜) : projectedMergeHInt proj hInt = proj *ᵥ hInt := rfl
@[simp, grind =] theorem projectedMergeHInt_apply [Fintype ιFine] (proj : Matrix ιCoarse ιFine 𝕜)
    (hInt : ιFine → 𝕜) (r : ιCoarse) : projectedMergeHInt proj hInt r = (proj *ᵥ hInt) r := rfl

/-- Fine prolongation `g_{fine} = P_{1→4} g_{coarse}` (`hardware_acceleration.tex:359`). -/
def prolongCoarseInterface [Fintype ιCoarse] (prolong : Matrix ιFine ιCoarse 𝕜)
    (gCoarse : ιCoarse → 𝕜) : ιFine → 𝕜 := prolong *ᵥ gCoarse
theorem prolongCoarseInterface_def [Fintype ιCoarse] (prolong : Matrix ιFine ιCoarse 𝕜)
    (gCoarse : ιCoarse → 𝕜) : prolongCoarseInterface prolong gCoarse = prolong *ᵥ gCoarse := rfl
@[simp, grind =] theorem prolongCoarseInterface_apply [Fintype ιCoarse]
    (prolong : Matrix ιFine ιCoarse 𝕜) (gCoarse : ιCoarse → 𝕜) (r : ιFine) :
    prolongCoarseInterface prolong gCoarse r = (prolong *ᵥ gCoarse) r := rfl

/-- **Nonuniform Coarse-Interface Projected Schur-Complement Theorem (Sections 4.2.3–4.2.4)**:
Whenever `IsUnit (projectedMergeD proj D prolong)`, setting
`gFine = prolongCoarseInterface prolong gCoarse`, the coarse-projected merge system is equivalent
to the Schur-complement relations for `(A, B_proj, C_proj, D_proj, h_ext, h_{int, proj})`. -/
theorem projectedMergeSystem_iff_schurOutputs [Fintype ιExt] [Fintype ιFine] [Fintype ιCoarse]
    [DecidableEq ιCoarse] (A : Matrix ιExt ιExt 𝕜) (B : Matrix ιExt ιFine 𝕜)
    (C : Matrix ιFine ιExt 𝕜) (D : Matrix ιFine ιFine 𝕜)
    (prolong : Matrix ιFine ιCoarse 𝕜) (proj : Matrix ιCoarse ιFine 𝕜)
    (hD : IsUnit (projectedMergeD proj D prolong))
    (hExt : ιExt → 𝕜) (hInt : ιFine → 𝕜) (gExt uExt : ιExt → 𝕜) (gCoarse : ιCoarse → 𝕜) :
    (A *ᵥ gExt + B *ᵥ prolongCoarseInterface prolong gCoarse = uExt - hExt ∧
      proj *ᵥ (C *ᵥ gExt + D *ᵥ prolongCoarseInterface prolong gCoarse) =
        -projectedMergeHInt proj hInt) ↔
      (uExt = mergeT A (projectedMergeB B prolong) (projectedMergeC proj C)
          (projectedMergeD proj D prolong) *ᵥ gExt +
          mergeH (projectedMergeB B prolong) (projectedMergeD proj D prolong)
            hExt (projectedMergeHInt proj hInt) ∧
        gCoarse = mergeS (projectedMergeC proj C) (projectedMergeD proj D prolong) *ᵥ gExt +
          mergeGTilde (projectedMergeD proj D prolong) (projectedMergeHInt proj hInt)) := by
  rw [show B *ᵥ prolongCoarseInterface prolong gCoarse = projectedMergeB B prolong *ᵥ gCoarse by
        rw [prolongCoarseInterface_def, projectedMergeB_def, Matrix.mulVec_mulVec],
    show proj *ᵥ (C *ᵥ gExt + D *ᵥ prolongCoarseInterface prolong gCoarse) =
        projectedMergeC proj C *ᵥ gExt + projectedMergeD proj D prolong *ᵥ gCoarse by
      rw [Matrix.mulVec_add, prolongCoarseInterface_def, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← projectedMergeC_def, ← projectedMergeD_def]]
  exact mergeSystem_iff_schurOutputs A (projectedMergeB B prolong) (projectedMergeC proj C)
    (projectedMergeD proj D prolong) hD hExt (projectedMergeHInt proj hInt) gExt uExt gCoarse

/-- Non-vacuity and exact fine-grid recovery for the 2D GL 4-to-1 projected merge (`1 ≤ q`):
`projectedMergeD (glPanelProject4To1_2D q) 1 (glPanelProlong1To4_2D q)` is `IsUnit`, and any
fine jump in `range (glPanelProlong1To4_2D q)` vanishes when its 4-to-1 projection vanishes. -/
theorem glPanelProjectedMerge_unit_and_exact {q : ℕ} (hq : 1 ≤ q) :
    IsUnit (projectedMergeD (glPanelProject4To1_2D q) 1 (glPanelProlong1To4_2D q)) ∧
      ∀ r : Fin (q ^ 2) → ℝ,
        glPanelProject4To1_2D q *ᵥ (glPanelProlong1To4_2D q *ᵥ r) = 0 →
          glPanelProlong1To4_2D q *ᵥ r = 0 := by
  obtain ⟨hInv, _, hRound⟩ := glPanelProject4To1_2D_mul_prolong hq
  exact ⟨by rw [projectedMergeD_def, Matrix.mul_one, hInv]; exact isUnit_one,
    fun r hr ↦ by rw [hRound r] at hr; rw [hr, Matrix.mulVec_zero]⟩

end ProjectedMerge

end Papers.arxiv_2503_17535
