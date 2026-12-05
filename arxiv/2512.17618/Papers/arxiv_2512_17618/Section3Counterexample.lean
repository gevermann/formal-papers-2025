module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baskov, "Isomorphic Loday functors of
   non-homeomorphic spaces", arXiv:2512.17618 (v1), https://arxiv.org/abs/2512.17618. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17618.CylinderMobiusTopology
public import Papers.arxiv_2512_17618.ProjectionsAndTwists

import Mathlib.Topology.ContinuousOn

/-!
# Section 3 Counterexample: Non-Existence of Projections and Twists

This module formalizes the refutation of Section 3 of Igor Baskov's *Isomorphic Loday functors of
non-homeomorphic spaces* (arXiv:2512.17618v1) in two complementary ways:

1. **General topological obstruction**: Any pair of Hausdorff spaces `X` and `Y` connected by a
   `ProjectionsAndTwists X Y` system must be homeomorphic (`homeomorphOfProjectionsAndTwists`),
   because `Disjoint (movingSet (pt.p 1)) (movingSet (pt.p 2))` forces `pt.p 1` and `pt.p 2` to
   have closed fixed-point sets covering `X` on which `pt.h 1` and `pt.h 2` glue continuously.
   Since `cylinder` and `mobiusStrip` are Hausdorff and not homeomorphic,
   `IsEmpty (ProjectionsAndTwists cylinder mobiusStrip)` holds unconditionally.
2. **Exact Section 3 construction, non-vacuity, and off-diagonal failure**: We formalize Baskov's
   centers `baskovCenter n = 1 / (n + 1)`, disjointness condition `IsDisjointCenterIntervals`,
   pinched rectangles `pinchedRectangle`, symmetric vertical retractions
   `IsSymmetricVerticalRetraction`, half-twists `baskovTwistFun`, and the descended families
   `baskovP`, `baskovQ`, `baskovH`, `baskovHbar`. We prove non-vacuity via explicit
   `canonicalEpsilon` and `canonicalPinchRetraction` (including a nontrivial self-system on
   `cylinder`), and prove that for every valid choice of `(ε, r)` the off-diagonal composition
   identities `hbar 2 ∘ h 1 = p 2 ∘ p 1` and `h 1 ∘ hbar 2 = q 1 ∘ q 2` fail at
   `x_* = 1 / 3 + ε 2`.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17618

open scoped unitInterval

/-! ### Part 1: Hausdorff spaces connected by projections and twists are homeomorphic -/

section HausdorffObstruction

/-- On the intersection of the fixed-point sets of `pt.p i` and `pt.p j`, the twists `pt.h i`
and `pt.h j` agree. -/
theorem ProjectionsAndTwists.h_eq_of_p_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {i j : ℕ+} {x : X}
    (hi : pt.p i x = x) (hj : pt.p j x = x) :
    pt.h i x = pt.h j x := by
  calc
    pt.h i x = pt.h i (pt.p j x) := by rw [hj]
    _ = pt.q j (pt.h i x) := (pt.q_comp_h_apply i j x).symm
    _ = pt.q j (pt.q j (pt.h i x)) := (pt.q_idem_apply j (pt.h i x)).symm
    _ = pt.h j (pt.hbar j (pt.h i x)) := (pt.h_comp_hbar_apply j j (pt.h i x)).symm
    _ = pt.h j (pt.p j (pt.p i x)) := by rw [pt.hbar_comp_h_apply i j x]
    _ = pt.h j x := by rw [hi, hj]

/-- Every point `x : X` is fixed by at least one of `pt.p 1` or `pt.p 2`. -/
theorem ProjectionsAndTwists.p_one_eq_or_p_two_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) (x : X) :
    pt.p 1 x = x ∨ pt.p 2 x = x := by
  by_contra h
  push Not at h
  have hdisj := pt.p_mov_disjoint (by decide : (1 : ℕ+) ≠ 2)
  exact Set.disjoint_left.mp hdisj
    ((mem_movingSet_iff (pt.p 1) x).mpr h.1) ((mem_movingSet_iff (pt.p 2) x).mpr h.2)

/-- Piecewise twist map `X → Y` gluing `pt.h 1` on `Fix(pt.p 1)` and `pt.h 2` on `Fix(pt.p 2)`. -/
noncomputable def projTwistFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (x : X) : Y :=
  @ite Y (pt.p 1 x = x) (Classical.propDecidable _) (pt.h 1 x) (pt.h 2 x)

private lemma projTwistFun_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (x : X) :
    projTwistFun pt x =
      @ite Y (pt.p 1 x = x) (Classical.propDecidable _) (pt.h 1 x) (pt.h 2 x) := by rfl

/-- Definitional characterization of `projTwistFun` for any decidability predicate. -/
theorem projTwistFun_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) [DecidablePred fun x ↦ pt.p 1 x = x] :
    projTwistFun pt = fun x ↦ if pt.p 1 x = x then pt.h 1 x else pt.h 2 x := by
  ext x
  rw [projTwistFun_eq]
  by_cases h : pt.p 1 x = x <;> simp [h]

/-- Whenever `pt.p i x = x`, `projTwistFun pt x` agrees with `pt.h i x`. -/
theorem projTwistFun_eq_h_of_p_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {i : ℕ+} {x : X} (hi : pt.p i x = x) :
    projTwistFun pt x = pt.h i x := by
  rw [projTwistFun_eq]
  split_ifs with h1
  · exact pt.h_eq_of_p_eq h1 hi
  · exact pt.h_eq_of_p_eq ((pt.p_one_eq_or_p_two_eq x).resolve_left h1) hi

/-- `projTwistFun pt.symm` is a left inverse to `projTwistFun pt`. -/
@[simp]
theorem projTwistFun_symm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (x : X) :
    projTwistFun pt.symm (projTwistFun pt x) = x := by
  have ⟨i, hi⟩ : ∃ i : ℕ+, pt.p i x = x := by
    rcases pt.p_one_eq_or_p_two_eq x with h1 | h2
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  have hq : pt.symm.p i (pt.h i x) = pt.h i x := by
    simp only [ProjectionsAndTwists.symm_p]
    rw [pt.q_comp_h_apply, hi]
  rw [projTwistFun_eq_h_of_p_eq pt hi, projTwistFun_eq_h_of_p_eq pt.symm hq]
  simp only [ProjectionsAndTwists.symm_h]
  rw [pt.hbar_comp_h_apply, hi, hi]

/-- `projTwistFun pt.symm` is a right inverse to `projTwistFun pt`. -/
@[simp]
theorem projTwistFun_apply_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (y : Y) :
    projTwistFun pt (projTwistFun pt.symm y) = y := by
  simpa only [ProjectionsAndTwists.symm_symm] using projTwistFun_symm_apply pt.symm y

/-- When `X` is Hausdorff, `projTwistFun pt` is continuous by pasting on the closed fixed-point
sets of `pt.p 1` and `pt.p 2`. -/
theorem continuous_projTwistFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] (pt : ProjectionsAndTwists X Y) : Continuous (projTwistFun pt) := by
  rw [← continuousOn_univ]
  let S₁ : Set X := {x | pt.p 1 x = x}
  let S₂ : Set X := {x | pt.p 2 x = x}
  have hS₁ : IsClosed S₁ := isClosed_eq (pt.p 1).continuous continuous_id
  have hS₂ : IsClosed S₂ := isClosed_eq (pt.p 2).continuous continuous_id
  have huniv : S₁ ∪ S₂ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
    exact pt.p_one_eq_or_p_two_eq x
  rw [← huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
  · exact (pt.h 1).continuous.continuousOn.congr fun x hx ↦ projTwistFun_eq_h_of_p_eq pt hx
  · exact (pt.h 2).continuous.continuousOn.congr fun x hx ↦ projTwistFun_eq_h_of_p_eq pt hx

/-- Any two Hausdorff spaces connected by a `ProjectionsAndTwists` system are homeomorphic. -/
noncomputable def homeomorphOfProjectionsAndTwists {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (pt : ProjectionsAndTwists X Y) :
    X ≃ₜ Y where
  toFun := projTwistFun pt
  invFun := projTwistFun pt.symm
  left_inv := projTwistFun_symm_apply pt
  right_inv := projTwistFun_apply_symm pt
  continuous_toFun := continuous_projTwistFun pt
  continuous_invFun := continuous_projTwistFun pt.symm

/-- Pointwise evaluation of `homeomorphOfProjectionsAndTwists pt`. -/
@[simp]
theorem homeomorphOfProjectionsAndTwists_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (pt : ProjectionsAndTwists X Y) (x : X) :
    homeomorphOfProjectionsAndTwists pt x = projTwistFun pt x := by rfl

/-- Pointwise evaluation of `(homeomorphOfProjectionsAndTwists pt).symm`. -/
@[simp]
theorem homeomorphOfProjectionsAndTwists_symm_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (pt : ProjectionsAndTwists X Y) (y : Y) :
    (homeomorphOfProjectionsAndTwists pt).symm y = projTwistFun pt.symm y := by rfl

/-- Existence of a homeomorphism between Hausdorff spaces connected by projections and twists. -/
theorem nonempty_homeomorph_of_projectionsAndTwists {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (pt : ProjectionsAndTwists X Y) :
    Nonempty (X ≃ₜ Y) :=
  ⟨homeomorphOfProjectionsAndTwists pt⟩

/-- Unconditional refutation of Baskov Section 3: there is no `ProjectionsAndTwists` system
connecting `cylinder` and `mobiusStrip`. -/
theorem isEmpty_projectionsAndTwists_cylinder_mobiusStrip :
    IsEmpty (ProjectionsAndTwists cylinder mobiusStrip) :=
  ⟨fun pt ↦ isEmpty_homeomorph_cylinder_mobiusStrip.false
    (homeomorphOfProjectionsAndTwists pt)⟩

/-- Negation form of `isEmpty_projectionsAndTwists_cylinder_mobiusStrip`. -/
theorem not_nonempty_projectionsAndTwists_cylinder_mobiusStrip :
    ¬ Nonempty (ProjectionsAndTwists cylinder mobiusStrip) :=
  not_nonempty_iff.mpr isEmpty_projectionsAndTwists_cylinder_mobiusStrip

end HausdorffObstruction

/-! ### Part 2: Exact Section 3 construction, non-vacuity, and off-diagonal failure -/

section Section3Construction

/-- Baskov's center sequence $x_n = \frac{1}{n + 1}$ for $n \in \mathbb{N}_+$. -/
noncomputable def baskovCenter (n : ℕ+) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- Definitional characterization of `baskovCenter`. -/
theorem baskovCenter_def :
    baskovCenter = fun n : ℕ+ ↦ 1 / ((n : ℝ) + 1) := by rfl

/-- Pointwise evaluation of `baskovCenter`. -/
@[simp]
theorem baskovCenter_apply (n : ℕ+) :
    baskovCenter n = 1 / ((n : ℝ) + 1) := by rfl

/-- Each center `baskovCenter n` is strictly positive. -/
theorem baskovCenter_pos (n : ℕ+) : 0 < baskovCenter n := by
  rw [baskovCenter_apply]
  positivity

/-- Each center `baskovCenter n` is strictly less than `1`. -/
theorem baskovCenter_lt_one (n : ℕ+) : baskovCenter n < 1 := by
  rw [baskovCenter_apply, div_lt_one (by positivity)]
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (one_le : (1 : ℕ+) ≤ n)
  linarith

/-- The center sequence `baskovCenter` is strictly decreasing. -/
theorem baskovCenter_strictAnti : StrictAnti baskovCenter := by
  intro m n hmn
  rw [baskovCenter_apply, baskovCenter_apply]
  apply one_div_lt_one_div_of_lt (by positivity)
  have hm : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  linarith

/-- Baskov's disjointness condition on radii `ε : ℕ+ → ℝ`: every `ε n > 0` and the open
intervals `(x_n - ε_n, x_n + ε_n)` are pairwise disjoint. -/
def IsDisjointCenterIntervals (ε : ℕ+ → ℝ) : Prop :=
  (∀ n, 0 < ε n) ∧
    Pairwise fun m n ↦
      Disjoint (Set.Ioo (baskovCenter m - ε m) (baskovCenter m + ε m))
        (Set.Ioo (baskovCenter n - ε n) (baskovCenter n + ε n))

/-- Definitional characterization of `IsDisjointCenterIntervals`. -/
theorem isDisjointCenterIntervals_def :
    IsDisjointCenterIntervals = fun ε : ℕ+ → ℝ ↦
      (∀ n, 0 < ε n) ∧
        Pairwise fun m n ↦
          Disjoint (Set.Ioo (baskovCenter m - ε m) (baskovCenter m + ε m))
            (Set.Ioo (baskovCenter n - ε n) (baskovCenter n + ε n)) := by rfl

/-- Unfolded characterization of `IsDisjointCenterIntervals ε`. -/
@[simp]
theorem isDisjointCenterIntervals_iff (ε : ℕ+ → ℝ) :
    IsDisjointCenterIntervals ε ↔
      (∀ n, 0 < ε n) ∧
        Pairwise fun m n ↦
          Disjoint (Set.Ioo (baskovCenter m - ε m) (baskovCenter m + ε m))
            (Set.Ioo (baskovCenter n - ε n) (baskovCenter n + ε n)) := by rfl

/-- If `n < m` and the center intervals are disjoint, then the right endpoint of interval `m`
lies at or to the left of the left endpoint of interval `n`. -/
theorem add_le_sub_of_lt_of_isDisjointCenterIntervals {ε : ℕ+ → ℝ}
    (hε : IsDisjointCenterIntervals ε) {m n : ℕ+} (hnm : n < m) :
    baskovCenter m + ε m ≤ baskovCenter n - ε n := by
  by_contra hlt
  push Not at hlt
  have hxm := baskovCenter_strictAnti hnm
  have hεm := hε.1 m
  have hεn := hε.1 n
  let a : ℝ := max (baskovCenter m - ε m) (baskovCenter n - ε n)
  let b : ℝ := min (baskovCenter m + ε m) (baskovCenter n + ε n)
  have hab : a < b :=
    max_lt (lt_min (by linarith) (by linarith)) (lt_min hlt (by linarith))
  let z : ℝ := (a + b) / 2
  have hza : a < z := by dsimp [z]; linarith
  have hzb : z < b := by dsimp [z]; linarith
  exact Set.disjoint_left.mp (hε.2 hnm.ne')
    ⟨lt_of_le_of_lt (le_max_left _ _) hza, lt_of_lt_of_le hzb (min_le_left _ _)⟩
    ⟨lt_of_le_of_lt (le_max_right _ _) hza, lt_of_lt_of_le hzb (min_le_right _ _)⟩

/-- Automatic ordering `x_2 + ε_2 ≤ x_1 - ε_1` from `IsDisjointCenterIntervals ε`. -/
theorem baskovCenter_two_add_le_one_sub {ε : ℕ+ → ℝ} (hε : IsDisjointCenterIntervals ε) :
    baskovCenter 2 + ε 2 ≤ baskovCenter 1 - ε 1 :=
  add_le_sub_of_lt_of_isDisjointCenterIntervals hε (by decide : (1 : ℕ+) < 2)

/-- Every interval `(x_n - ε_n, x_n + ε_n)` in a disjoint family automatically satisfies
`0 < x_n - ε_n` and `x_n + ε_n < 1`. -/
theorem baskovCenter_sub_pos_and_add_lt_one {ε : ℕ+ → ℝ} (hε : IsDisjointCenterIntervals ε)
    (n : ℕ+) :
    0 < baskovCenter n - ε n ∧ baskovCenter n + ε n < 1 := by
  have hlt_next : n < n + 1 := by change (n : ℕ) < (n : ℕ) + 1; omega
  have hnext := add_le_sub_of_lt_of_isDisjointCenterIntervals hε hlt_next
  have hlow : 0 < baskovCenter n - ε n := by
    linarith [baskovCenter_pos (n + 1), hε.1 (n + 1)]
  refine ⟨hlow, ?_⟩
  have hx1 : baskovCenter 1 = 1 / 2 := by rw [baskovCenter_apply]; norm_num
  rcases eq_or_lt_of_le (one_le : (1 : ℕ+) ≤ n) with hn1 | hn1
  · have hn : n = 1 := hn1.symm
    subst hn
    linarith
  · have hle := add_le_sub_of_lt_of_isDisjointCenterIntervals hε hn1
    linarith [hε.1 1]

/-- The pinched subspace `R_n ⊆ [0, 1] × [0, 1]` centered at `x₀` with half-width `ε`. -/
noncomputable def pinchedRectangle (x₀ ε : ℝ) : Set (unitInterval × unitInterval) :=
  {p | |(p.2 : ℝ) - 1 / 2| ≤ (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε)}

/-- Definitional characterization of `pinchedRectangle`. -/
theorem pinchedRectangle_def (x₀ ε : ℝ) :
    pinchedRectangle x₀ ε =
      {p : unitInterval × unitInterval |
        |(p.2 : ℝ) - 1 / 2| ≤ (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε)} := by rfl

/-- Membership characterization for `pinchedRectangle`. -/
@[simp]
theorem mem_pinchedRectangle_iff (x₀ ε : ℝ) (p : unitInterval × unitInterval) :
    p ∈ pinchedRectangle x₀ ε ↔
      |(p.2 : ℝ) - 1 / 2| ≤ (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε) := by rfl

/-- Any point with `|x - x₀| ≥ ε` belongs to `pinchedRectangle x₀ ε`. -/
theorem mem_pinchedRectangle_of_abs_sub_ge {x₀ ε : ℝ} (hε : 0 < ε)
    {p : unitInterval × unitInterval} (hp : ε ≤ |(p.1 : ℝ) - x₀|) :
    p ∈ pinchedRectangle x₀ ε := by
  rw [mem_pinchedRectangle_iff, min_eq_left ((one_le_div hε).mpr hp), mul_one]
  exact abs_le.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩

/-- Every point of `pinchedRectangle x₀ ε` with first coordinate `x₀` has second coordinate
`1 / 2`. -/
theorem snd_eq_half_of_fst_eq_of_mem_pinchedRectangle {x₀ ε : ℝ}
    {p : unitInterval × unitInterval} (hx : (p.1 : ℝ) = x₀) (hp : p ∈ pinchedRectangle x₀ ε) :
    (p.2 : ℝ) = 1 / 2 := by
  rw [mem_pinchedRectangle_iff] at hp
  have hmin : min 1 (|(p.1 : ℝ) - x₀| / ε) = 0 := by simp [hx]
  rw [hmin, mul_zero] at hp
  linarith [abs_eq_zero.mp (le_antisymm hp (abs_nonneg _))]

/-- Any point outside `pinchedRectangle x₀ ε` lies strictly inside `(x₀ - ε, x₀ + ε)`. -/
theorem abs_sub_lt_of_not_mem_pinchedRectangle {x₀ ε : ℝ} (hε : 0 < ε)
    {p : unitInterval × unitInterval} (hp : p ∉ pinchedRectangle x₀ ε) :
    |(p.1 : ℝ) - x₀| < ε := by
  by_contra hge
  push Not at hge
  exact hp (mem_pinchedRectangle_of_abs_sub_ge hε hge)

/-- A continuous map `r : [0, 1]^2 → [0, 1]^2` is a symmetric vertical retraction onto
`pinchedRectangle x₀ ε` if it preserves the first coordinate, retracts onto
`pinchedRectangle x₀ ε`, and commutes with reflection `y ↦ 1 - y`. -/
def IsSymmetricVerticalRetraction (x₀ ε : ℝ)
    (r : C(unitInterval × unitInterval, unitInterval × unitInterval)) : Prop :=
  (∀ p, (r p).1 = p.1) ∧
    (∀ p, r p ∈ pinchedRectangle x₀ ε) ∧
    (∀ p ∈ pinchedRectangle x₀ ε, r p = p) ∧
    (∀ x y : unitInterval,
      r (x, unitInterval.symm y) = ((r (x, y)).1, unitInterval.symm (r (x, y)).2))

/-- Definitional characterization of `IsSymmetricVerticalRetraction`. -/
theorem isSymmetricVerticalRetraction_def (x₀ ε : ℝ)
    (r : C(unitInterval × unitInterval, unitInterval × unitInterval)) :
    IsSymmetricVerticalRetraction x₀ ε r ↔
      (∀ p, (r p).1 = p.1) ∧
        (∀ p, r p ∈ pinchedRectangle x₀ ε) ∧
        (∀ p ∈ pinchedRectangle x₀ ε, r p = p) ∧
        (∀ x y : unitInterval,
          r (x, unitInterval.symm y) = ((r (x, y)).1, unitInterval.symm (r (x, y)).2)) := by rfl

/-- Unfolded characterization of `IsSymmetricVerticalRetraction`. -/
@[simp]
theorem isSymmetricVerticalRetraction_iff (x₀ ε : ℝ)
    (r : C(unitInterval × unitInterval, unitInterval × unitInterval)) :
    IsSymmetricVerticalRetraction x₀ ε r ↔
      (∀ p, (r p).1 = p.1) ∧
        (∀ p, r p ∈ pinchedRectangle x₀ ε) ∧
        (∀ p ∈ pinchedRectangle x₀ ε, r p = p) ∧
        (∀ x y : unitInterval,
          r (x, unitInterval.symm y) = ((r (x, y)).1, unitInterval.symm (r (x, y)).2)) := by rfl

private lemma retraction_idempotent {x₀ ε : ℝ}
    {r : C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hr : IsSymmetricVerticalRetraction x₀ ε r) (p : unitInterval × unitInterval) :
    r (r p) = r p :=
  hr.2.2.1 (r p) (hr.2.1 p)

private lemma retraction_eq_self_of_abs_sub_ge {x₀ ε : ℝ} (hε : 0 < ε)
    {r : C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hr : IsSymmetricVerticalRetraction x₀ ε r) {p : unitInterval × unitInterval}
    (hp : ε ≤ |(p.1 : ℝ) - x₀|) :
    r p = p :=
  hr.2.2.1 p (mem_pinchedRectangle_of_abs_sub_ge hε hp)

/-- Half-twist map `γ_{x₀}` on `[0, 1] × [0, 1]` fixing `x ≤ x₀` and flipping `y ↦ 1 - y` for
`x > x₀`. -/
noncomputable def baskovTwistFun (x₀ : ℝ) (p : unitInterval × unitInterval) :
    unitInterval × unitInterval :=
  (p.1, if (p.1 : ℝ) ≤ x₀ then p.2 else unitInterval.symm p.2)

/-- Definitional characterization of `baskovTwistFun`. -/
theorem baskovTwistFun_def (x₀ : ℝ) :
    baskovTwistFun x₀ = fun p ↦ (p.1, if (p.1 : ℝ) ≤ x₀ then p.2 else unitInterval.symm p.2) := by
  rfl

/-- Pointwise evaluation of `baskovTwistFun`. -/
@[simp]
theorem baskovTwistFun_apply (x₀ : ℝ) (p : unitInterval × unitInterval) :
    baskovTwistFun x₀ p = (p.1, if (p.1 : ℝ) ≤ x₀ then p.2 else unitInterval.symm p.2) := by rfl

/-- On `{p | (p.1 : ℝ) ≤ x₀}`, `baskovTwistFun x₀` acts as the identity. -/
theorem baskovTwistFun_of_le {x₀ : ℝ} {p : unitInterval × unitInterval} (hp : (p.1 : ℝ) ≤ x₀) :
    baskovTwistFun x₀ p = p := by
  rw [baskovTwistFun_apply]
  exact Prod.ext rfl (ite_eq_left_iff.mpr fun h ↦ absurd hp h)

/-- On `{p | x₀ < (p.1 : ℝ)}`, `baskovTwistFun x₀` flips the vertical coordinate. -/
theorem baskovTwistFun_of_gt {x₀ : ℝ} {p : unitInterval × unitInterval} (hp : x₀ < (p.1 : ℝ)) :
    baskovTwistFun x₀ p = (p.1, unitInterval.symm p.2) := by
  rw [baskovTwistFun_apply]
  exact Prod.ext rfl (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hp))

/-- For any symmetric vertical retraction `r` onto `pinchedRectangle x₀ ε`, the composite
`baskovTwistFun x₀ ∘ r` is continuous. -/
theorem continuous_baskovTwistFun_comp {x₀ ε : ℝ}
    {r : C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hr : IsSymmetricVerticalRetraction x₀ ε r) :
    Continuous (fun p ↦ baskovTwistFun x₀ (r p)) := by
  rw [← continuousOn_univ]
  let S₁ : Set (unitInterval × unitInterval) := {p | (p.1 : ℝ) ≤ x₀}
  let S₂ : Set (unitInterval × unitInterval) := {p | x₀ ≤ (p.1 : ℝ)}
  have hS₁ : IsClosed S₁ :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hS₂ : IsClosed S₂ :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have huniv : S₁ ∪ S₂ = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
    exact le_total (p.1 : ℝ) x₀
  rw [← huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
  · refine r.continuous.continuousOn.congr fun p hp ↦ ?_
    exact baskovTwistFun_of_le (by rw [hr.1 p]; exact hp)
  · refine ContinuousOn.congr (f := fun p ↦ ((r p).1, unitInterval.symm (r p).2))
      (by fun_prop) fun p hp ↦ ?_
    have hp' : x₀ ≤ (p.1 : ℝ) := hp
    rcases eq_or_lt_of_le hp' with heq | hlt
    · have hreq : ((r p).1 : ℝ) = x₀ := by rw [hr.1 p]; exact heq.symm
      rw [baskovTwistFun_of_le hreq.le]
      have hy : ((r p).2 : ℝ) = 1 / 2 :=
        snd_eq_half_of_fst_eq_of_mem_pinchedRectangle hreq (hr.2.1 p)
      have hsym : unitInterval.symm (r p).2 = (r p).2 := Subtype.ext <| by
        rw [unitInterval.coe_symm_eq, hy]; norm_num
      exact Prod.ext rfl hsym.symm
    · exact baskovTwistFun_of_gt (by rw [hr.1 p]; exact hlt)

private lemma retraction_boundary_zero {x₀ ε : ℝ} (hε : 0 < ε) (hlow : 0 < x₀ - ε)
    {r : C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hr : IsSymmetricVerticalRetraction x₀ ε r) (y : unitInterval) :
    r (0, y) = (0, y) := by
  refine retraction_eq_self_of_abs_sub_ge hε hr ?_
  simp only [Set.Icc.coe_zero, zero_sub, abs_neg]
  rw [abs_of_pos (by linarith)]
  linarith

private lemma retraction_boundary_one {x₀ ε : ℝ} (hε : 0 < ε) (hhigh : x₀ + ε < 1)
    {r : C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hr : IsSymmetricVerticalRetraction x₀ ε r) (y : unitInterval) :
    r (1, y) = (1, y) := by
  refine retraction_eq_self_of_abs_sub_ge hε hr ?_
  simp only [Set.Icc.coe_one]
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma zero_le_baskovCenter (n : ℕ+) : ((0 : unitInterval) : ℝ) ≤ baskovCenter n := by
  simpa only [Set.Icc.coe_zero] using (baskovCenter_pos n).le

private lemma baskovCenter_lt_coe_one (n : ℕ+) : baskovCenter n < ((1 : unitInterval) : ℝ) := by
  simpa only [Set.Icc.coe_one] using baskovCenter_lt_one n

/-- Baskov's projection family $p_n : X \to X$ on `cylinder`. -/
noncomputable def baskovP {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) (n : ℕ+) :
    C(cylinder, cylinder) where
  toFun := cylinderLift (fun p ↦ cylinderMk (r n p)) <| by
    refine (forall_cylinderRel_iff _).mpr fun y ↦ ?_
    obtain ⟨hlow, hhigh⟩ := baskovCenter_sub_pos_and_add_lt_one hε n
    rw [retraction_boundary_zero (hε.1 n) hlow (hr n) y,
      retraction_boundary_one (hε.1 n) hhigh (hr n) y, cylinderMk_zero_eq_one]
  continuous_toFun :=
    continuous_cylinderLift _ (continuous_cylinderMk.comp (r n).continuous)

/-- Evaluating `baskovP` on `cylinderMk p`. -/
@[simp]
theorem baskovP_mk {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n))
    (n : ℕ+) (p : unitInterval × unitInterval) :
    baskovP hε hr n (cylinderMk p) = cylinderMk (r n p) := by
  exact cylinderLift_mk (fun p ↦ cylinderMk (r n p)) _ p

/-- Baskov's projection family $q_n : Y \to Y$ on `mobiusStrip`. -/
noncomputable def baskovQ {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) (n : ℕ+) :
    C(mobiusStrip, mobiusStrip) where
  toFun := mobiusLift (fun p ↦ mobiusMk (r n p)) <| by
    refine (forall_mobiusRel_iff _).mpr fun y ↦ ?_
    obtain ⟨hlow, hhigh⟩ := baskovCenter_sub_pos_and_add_lt_one hε n
    rw [retraction_boundary_zero (hε.1 n) hlow (hr n) y,
      retraction_boundary_one (hε.1 n) hhigh (hr n) (unitInterval.symm y),
      mobiusMk_zero_eq_one]
  continuous_toFun :=
    continuous_mobiusLift _ (continuous_mobiusMk.comp (r n).continuous)

/-- Evaluating `baskovQ` on `mobiusMk p`. -/
@[simp]
theorem baskovQ_mk {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n))
    (n : ℕ+) (p : unitInterval × unitInterval) :
    baskovQ hε hr n (mobiusMk p) = mobiusMk (r n p) := by
  exact mobiusLift_mk (fun p ↦ mobiusMk (r n p)) _ p

/-- Baskov's twist family $h_n : X \to Y$ from `cylinder` to `mobiusStrip`. -/
noncomputable def baskovH {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) (n : ℕ+) :
    C(cylinder, mobiusStrip) where
  toFun := cylinderLift (fun p ↦ mobiusMk (baskovTwistFun (baskovCenter n) (r n p))) <| by
    refine (forall_cylinderRel_iff _).mpr fun y ↦ ?_
    obtain ⟨hlow, hhigh⟩ := baskovCenter_sub_pos_and_add_lt_one hε n
    rw [retraction_boundary_zero (hε.1 n) hlow (hr n) y,
      retraction_boundary_one (hε.1 n) hhigh (hr n) y,
      baskovTwistFun_of_le (zero_le_baskovCenter n),
      baskovTwistFun_of_gt (baskovCenter_lt_coe_one n), mobiusMk_zero_eq_one]
  continuous_toFun :=
    continuous_cylinderLift _
      (continuous_mobiusMk.comp (continuous_baskovTwistFun_comp (hr n)))

/-- Evaluating `baskovH` on `cylinderMk p`. -/
@[simp]
theorem baskovH_mk {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n))
    (n : ℕ+) (p : unitInterval × unitInterval) :
    baskovH hε hr n (cylinderMk p) = mobiusMk (baskovTwistFun (baskovCenter n) (r n p)) := by
  exact cylinderLift_mk (fun p ↦ mobiusMk (baskovTwistFun (baskovCenter n) (r n p))) _ p

/-- Baskov's twist family $\bar{h}_n : Y \to X$ from `mobiusStrip` to `cylinder`. -/
noncomputable def baskovHbar {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) (n : ℕ+) :
    C(mobiusStrip, cylinder) where
  toFun := mobiusLift (fun p ↦ cylinderMk (baskovTwistFun (baskovCenter n) (r n p))) <| by
    refine (forall_mobiusRel_iff _).mpr fun y ↦ ?_
    obtain ⟨hlow, hhigh⟩ := baskovCenter_sub_pos_and_add_lt_one hε n
    rw [retraction_boundary_zero (hε.1 n) hlow (hr n) y,
      retraction_boundary_one (hε.1 n) hhigh (hr n) (unitInterval.symm y),
      baskovTwistFun_of_le (zero_le_baskovCenter n),
      baskovTwistFun_of_gt (baskovCenter_lt_coe_one n),
      unitInterval.symm_symm, cylinderMk_zero_eq_one]
  continuous_toFun :=
    continuous_mobiusLift _
      (continuous_cylinderMk.comp (continuous_baskovTwistFun_comp (hr n)))

/-- Evaluating `baskovHbar` on `mobiusMk p`. -/
@[simp]
theorem baskovHbar_mk {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n))
    (n : ℕ+) (p : unitInterval × unitInterval) :
    baskovHbar hε hr n (mobiusMk p) = cylinderMk (baskovTwistFun (baskovCenter n) (r n p)) := by
  exact mobiusLift_mk (fun p ↦ cylinderMk (baskovTwistFun (baskovCenter n) (r n p))) _ p

/-- Explicit canonical radius sequence `1 / (6 * (n + 1) * (n + 2))` witnessing non-vacuity of
`IsDisjointCenterIntervals`. -/
noncomputable def canonicalEpsilon (n : ℕ+) : ℝ :=
  1 / (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2))

/-- Definitional characterization of `canonicalEpsilon`. -/
theorem canonicalEpsilon_def :
    canonicalEpsilon = fun n : ℕ+ ↦ 1 / (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by rfl

/-- Pointwise evaluation of `canonicalEpsilon`. -/
@[simp]
theorem canonicalEpsilon_apply (n : ℕ+) :
    canonicalEpsilon n = 1 / (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by rfl

/-- Each canonical radius `canonicalEpsilon n` is strictly positive. -/
theorem canonicalEpsilon_pos (n : ℕ+) : 0 < canonicalEpsilon n := by
  rw [canonicalEpsilon_apply]
  positivity

/-- `canonicalEpsilon` satisfies `IsDisjointCenterIntervals`. -/
theorem isDisjointCenterIntervals_canonicalEpsilon :
    IsDisjointCenterIntervals canonicalEpsilon := by
  refine ⟨canonicalEpsilon_pos, fun m n hmn ↦ ?_⟩
  have hsep : ∀ {i j : ℕ+}, i < j →
      baskovCenter j + canonicalEpsilon j ≤ baskovCenter i - canonicalEpsilon i := by
    intro i j hij
    have hi1_le : i + 1 ≤ j := hij
    have hcenter_le : baskovCenter j ≤ baskovCenter (i + 1) := by
      rcases eq_or_lt_of_le hi1_le with rfl | hlt
      · exact le_rfl
      · exact (baskovCenter_strictAnti hlt).le
    have heps_le : canonicalEpsilon j ≤ canonicalEpsilon i := by
      rw [canonicalEpsilon_apply, canonicalEpsilon_apply]
      apply one_div_le_one_div_of_le (by positivity)
      have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.le
      nlinarith
    have hdiff : baskovCenter i - baskovCenter (i + 1) =
        1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      rw [baskovCenter_apply, baskovCenter_apply]
      push_cast
      field_simp
      ring
    have heps_i : canonicalEpsilon i ≤ (1 / 6 : ℝ) * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) := by
      rw [canonicalEpsilon_apply]
      have h_eq : 1 / (6 * ((i : ℝ) + 1) * ((i : ℝ) + 2)) =
          (1 / 6 : ℝ) * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) := by field_simp
      rw [h_eq]
    have hpos_i : 0 < 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by positivity
    linarith
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact Set.disjoint_left.mpr fun z hzm hzn ↦ by have := hsep hlt; linarith [hzm.1, hzn.2]
  · exact Set.disjoint_left.mpr fun z hzm hzn ↦ by have := hsep hgt; linarith [hzm.2, hzn.1]

private noncomputable def pinchRadius (x₀ ε x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min 1 (|x - x₀| / ε)

private lemma pinchRadius_eq (x₀ ε x : ℝ) :
    pinchRadius x₀ ε x = (1 / 2 : ℝ) * min 1 (|x - x₀| / ε) := by rfl

private lemma pinchRadius_nonneg {x₀ ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ pinchRadius x₀ ε x := by
  rw [pinchRadius_eq]
  positivity

private lemma pinchRadius_le_half (x₀ ε x : ℝ) :
    pinchRadius x₀ ε x ≤ 1 / 2 := by
  rw [pinchRadius_eq]
  linarith [min_le_left 1 (|x - x₀| / ε)]

@[continuity, fun_prop]
private lemma continuous_pinchRadius (x₀ ε : ℝ) : Continuous (pinchRadius x₀ ε) := by
  have h : pinchRadius x₀ ε = fun x ↦ (1 / 2 : ℝ) * min 1 (|x - x₀| / ε) := rfl
  rw [h]
  fun_prop

private noncomputable def canonicalPinchY (x₀ ε : ℝ) (hε : 0 < ε)
    (p : unitInterval × unitInterval) : unitInterval :=
  ⟨max (1 / 2 - pinchRadius x₀ ε (p.1 : ℝ))
      (min (1 / 2 + pinchRadius x₀ ε (p.1 : ℝ)) (p.2 : ℝ)),
    have h0 := pinchRadius_nonneg hε (p.1 : ℝ)
    have h1 := pinchRadius_le_half x₀ ε (p.1 : ℝ)
    ⟨le_max_of_le_left (by linarith),
      max_le (by linarith) (le_trans (min_le_left _ _) (by linarith))⟩⟩

/-- Explicit symmetric vertical retraction `canonicalPinchRetraction` clamping `y` into
`[1/2 - d(x), 1/2 + d(x)]` where `d(x) = (1 / 2) * min 1 (|x - x₀| / ε)`. -/
noncomputable def canonicalPinchRetraction (x₀ ε : ℝ) (hε : 0 < ε) :
    C(unitInterval × unitInterval, unitInterval × unitInterval) where
  toFun p := (p.1, canonicalPinchY x₀ ε hε p)
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    fun_prop

/-- First coordinate of `canonicalPinchRetraction`. -/
@[simp]
theorem canonicalPinchRetraction_fst (x₀ ε : ℝ) (hε : 0 < ε)
    (p : unitInterval × unitInterval) :
    (canonicalPinchRetraction x₀ ε hε p).1 = p.1 := by rfl

/-- Second coordinate of `canonicalPinchRetraction` coerced to `ℝ`. -/
theorem canonicalPinchRetraction_snd_coe (x₀ ε : ℝ) (hε : 0 < ε)
    (p : unitInterval × unitInterval) :
    ((canonicalPinchRetraction x₀ ε hε p).2 : ℝ) =
      max (1 / 2 - (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε))
        (min (1 / 2 + (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε)) (p.2 : ℝ)) := by rfl

/-- `canonicalPinchRetraction` is a symmetric vertical retraction onto `pinchedRectangle x₀ ε`. -/
theorem isSymmetricVerticalRetraction_canonicalPinchRetraction (x₀ ε : ℝ) (hε : 0 < ε) :
    IsSymmetricVerticalRetraction x₀ ε (canonicalPinchRetraction x₀ ε hε) := by
  refine ⟨fun _ ↦ rfl, fun p ↦ ?_, fun p hp ↦ ?_, fun x y ↦ ?_⟩
  · rw [mem_pinchedRectangle_iff, canonicalPinchRetraction_fst, canonicalPinchRetraction_snd_coe]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [le_max_left (1 / 2 - (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε))
        (min (1 / 2 + (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε)) (p.2 : ℝ))]
    · have hmax :
          max (1 / 2 - (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε))
            (min (1 / 2 + (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε)) (p.2 : ℝ)) ≤
            1 / 2 + (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε) :=
        max_le (by linarith [show 0 ≤ (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε) by positivity])
          (min_le_left _ _)
      linarith
  · rw [mem_pinchedRectangle_iff] at hp
    rcases abs_le.mp hp with ⟨hp1, hp2⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [canonicalPinchRetraction_snd_coe]
    have hle : (p.2 : ℝ) ≤ 1 / 2 + (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε) := by linarith
    have hge : 1 / 2 - (1 / 2 : ℝ) * min 1 (|(p.1 : ℝ) - x₀| / ε) ≤ (p.2 : ℝ) := by linarith
    rw [min_eq_right hle, max_eq_right hge]
  · refine Prod.ext rfl (Subtype.ext ?_)
    simp only [unitInterval.coe_symm_eq, canonicalPinchRetraction_snd_coe]
    let d : ℝ := (1 / 2 : ℝ) * min 1 (|(x : ℝ) - x₀| / ε)
    have hd : 0 ≤ d := by positivity
    change max (1 / 2 - d) (min (1 / 2 + d) (1 - (y : ℝ))) =
      1 - max (1 / 2 - d) (min (1 / 2 + d) (y : ℝ))
    simp only [max_def, min_def]
    split_ifs <;> linarith

/-- Non-vacuity of Baskov's Section 3 assumptions: there exist `ε` and `r` satisfying
`IsDisjointCenterIntervals ε` and `IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)`
for all `n : ℕ+`. -/
theorem exists_disjointCenterIntervals_and_retractions :
    ∃ (ε : ℕ+ → ℝ) (r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)),
      IsDisjointCenterIntervals ε ∧
        ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n) :=
  ⟨canonicalEpsilon,
    fun n ↦ canonicalPinchRetraction (baskovCenter n) (canonicalEpsilon n)
      (canonicalEpsilon_pos n),
    isDisjointCenterIntervals_canonicalEpsilon,
    fun n ↦ isSymmetricVerticalRetraction_canonicalPinchRetraction _ _ (canonicalEpsilon_pos n)⟩

private lemma cylinderMk_eq_cylinderMk_of_fst_mem_Ioo {p q : unitInterval × unitInterval}
    (hp0 : 0 < (p.1 : ℝ)) (hp1 : (p.1 : ℝ) < 1) (h : cylinderMk p = cylinderMk q) :
    p = q := by
  rw [cylinderMk_eq_iff, cylinderRel_iff] at h
  rcases h with rfl | ⟨h0, _⟩ | ⟨h1, _⟩
  · rfl
  · exfalso; simp [h0] at hp0
  · exfalso; simp [h1] at hp1

private lemma mobiusMk_eq_mobiusMk_of_fst_mem_Ioo {p q : unitInterval × unitInterval}
    (hp0 : 0 < (p.1 : ℝ)) (hp1 : (p.1 : ℝ) < 1) (h : mobiusMk p = mobiusMk q) :
    p = q := by
  rw [mobiusMk_eq_iff, mobiusRel_iff] at h
  rcases h with rfl | ⟨h0, _⟩ | ⟨h1, _⟩
  · rfl
  · exfalso; simp [h0] at hp0
  · exfalso; simp [h1] at hp1

private lemma abs_sub_ge_of_disjoint_lt {ε : ℕ+ → ℝ} (hε : IsDisjointCenterIntervals ε)
    {i j : ℕ+} (hij : i ≠ j) {x : ℝ} (hi : |x - baskovCenter i| < ε i) :
    ε j ≤ |x - baskovCenter j| := by
  by_contra hj
  push Not at hj
  have hmem_i : x ∈ Set.Ioo (baskovCenter i - ε i) (baskovCenter i + ε i) :=
    abs_sub_lt_iff.mp hi |> fun h ↦ ⟨by linarith, by linarith⟩
  have hmem_j : x ∈ Set.Ioo (baskovCenter j - ε j) (baskovCenter j + ε j) :=
    abs_sub_lt_iff.mp hj |> fun h ↦ ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp (hε.2 hij) hmem_i hmem_j

private lemma retraction_comm_of_disjoint {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n))
    {i j : ℕ+} (p : unitInterval × unitInterval) :
    r i (r j p) = r j (r i p) := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hp_i : p ∈ pinchedRectangle (baskovCenter i) (ε i)
    · have hp_ri : r i p = p := (hr i).2.2.1 p hp_i
      rcases le_or_gt (ε i) |(p.1 : ℝ) - baskovCenter i| with hi_out | hi_in
      · have hr_ij : r i (r j p) = r j p :=
          retraction_eq_self_of_abs_sub_ge (hε.1 i) (hr i)
            (by rw [congrArg Subtype.val ((hr j).1 p)]; exact hi_out)
        rw [hp_ri, hr_ij]
      · have hj_out := abs_sub_ge_of_disjoint_lt hε hij hi_in
        have hp_rj : r j p = p := retraction_eq_self_of_abs_sub_ge (hε.1 j) (hr j) hj_out
        rw [hp_ri, hp_rj]
        exact hp_ri
    · have hj_out :=
        abs_sub_ge_of_disjoint_lt hε hij (abs_sub_lt_of_not_mem_pinchedRectangle (hε.1 i) hp_i)
      have hp_rj : r j p = p := retraction_eq_self_of_abs_sub_ge (hε.1 j) (hr j) hj_out
      have hr_ji : r j (r i p) = r i p :=
        retraction_eq_self_of_abs_sub_ge (hε.1 j) (hr j)
          (by rw [congrArg Subtype.val ((hr i).1 p)]; exact hj_out)
      rw [hp_rj, hr_ji]

private lemma baskovP_mov_disjoint {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    Pairwise fun i j ↦ Disjoint (movingSet (baskovP hε hr i)) (movingSet (baskovP hε hr j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun c hci hcj ↦ ?_
  induction c using cylinder_ind with | h p =>
  simp only [mem_movingSet_iff, baskovP_mk] at hci hcj
  have hni : p ∉ pinchedRectangle (baskovCenter i) (ε i) := fun hmem ↦
    hci (congrArg cylinderMk ((hr i).2.2.1 p hmem))
  have hnj : p ∉ pinchedRectangle (baskovCenter j) (ε j) := fun hmem ↦
    hcj (congrArg cylinderMk ((hr j).2.2.1 p hmem))
  have hj_out :=
    abs_sub_ge_of_disjoint_lt hε hij (abs_sub_lt_of_not_mem_pinchedRectangle (hε.1 i) hni)
  exact absurd (abs_sub_lt_of_not_mem_pinchedRectangle (hε.1 j) hnj) (not_lt_of_ge hj_out)

private lemma baskovP_idem {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) (n : ℕ+) :
    (baskovP hε hr n).comp (baskovP hε hr n) = baskovP hε hr n := by
  ext c
  induction c using cylinder_ind with | h p =>
  simp only [ContinuousMap.comp_apply, baskovP_mk, retraction_idempotent (hr n) p]

private lemma baskovP_comm {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) (i j : ℕ+) :
    (baskovP hε hr i).comp (baskovP hε hr j) = (baskovP hε hr j).comp (baskovP hε hr i) := by
  ext c
  induction c using cylinder_ind with | h p =>
  simp only [ContinuousMap.comp_apply, baskovP_mk, retraction_comm_of_disjoint hε hr p]

/-- Explicit `ProjectionsAndTwists cylinder cylinder` built from `(baskovP, baskovP, baskovP,
baskovP)` for any `(ε, r)` satisfying Baskov's hypotheses. -/
noncomputable def projectionsAndTwistsCylinderSelf {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    ProjectionsAndTwists cylinder cylinder where
  p := baskovP hε hr
  q := baskovP hε hr
  h := baskovP hε hr
  hbar := baskovP hε hr
  p_idem := baskovP_idem hε hr
  p_comm := baskovP_comm hε hr
  q_idem := baskovP_idem hε hr
  q_comm := baskovP_comm hε hr
  p_mov_disjoint := baskovP_mov_disjoint hε hr
  q_mov_disjoint := baskovP_mov_disjoint hε hr
  q_comp_h i j := baskovP_comm hε hr j i
  p_comp_hbar i j := baskovP_comm hε hr j i
  hbar_comp_h _ _ := rfl
  h_comp_hbar _ _ := rfl

/-- Evaluating the `p` field of `projectionsAndTwistsCylinderSelf`. -/
@[simp]
theorem projectionsAndTwistsCylinderSelf_p {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    (projectionsAndTwistsCylinderSelf hε hr).p = baskovP hε hr := by rfl

/-- Evaluating the `q` field of `projectionsAndTwistsCylinderSelf`. -/
@[simp]
theorem projectionsAndTwistsCylinderSelf_q {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    (projectionsAndTwistsCylinderSelf hε hr).q = baskovP hε hr := by rfl

/-- Evaluating the `h` field of `projectionsAndTwistsCylinderSelf`. -/
@[simp]
theorem projectionsAndTwistsCylinderSelf_h {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    (projectionsAndTwistsCylinderSelf hε hr).h = baskovP hε hr := by rfl

/-- Evaluating the `hbar` field of `projectionsAndTwistsCylinderSelf`. -/
@[simp]
theorem projectionsAndTwistsCylinderSelf_hbar {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    (projectionsAndTwistsCylinderSelf hε hr).hbar = baskovP hε hr := by rfl

/-- Existence of a nontrivial `ProjectionsAndTwists cylinder cylinder` system in which every
projection `pt.p n` has a nonempty moving set. -/
theorem nonempty_nontrivial_projectionsAndTwists_cylinder :
    ∃ pt : ProjectionsAndTwists cylinder cylinder,
      ∀ n : ℕ+, (movingSet (pt.p n)).Nonempty := by
  let r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval) :=
    fun n ↦ canonicalPinchRetraction (baskovCenter n) (canonicalEpsilon n)
      (canonicalEpsilon_pos n)
  have hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (canonicalEpsilon n) (r n) :=
    fun n ↦ isSymmetricVerticalRetraction_canonicalPinchRetraction _ _ (canonicalEpsilon_pos n)
  refine ⟨projectionsAndTwistsCylinderSelf isDisjointCenterIntervals_canonicalEpsilon hr, ?_⟩
  intro n
  let xn : unitInterval :=
    ⟨baskovCenter n, (baskovCenter_pos n).le, (baskovCenter_lt_one n).le⟩
  refine ⟨cylinderMk (xn, 0), ?_⟩
  rw [mem_movingSet_iff, projectionsAndTwistsCylinderSelf_p, baskovP_mk]
  intro heq
  have hpeq := cylinderMk_eq_cylinderMk_of_fst_mem_Ioo (baskovCenter_pos n)
    (baskovCenter_lt_one n) heq
  have hhalf : ((r n (xn, 0)).2 : ℝ) = 1 / 2 :=
    snd_eq_half_of_fst_eq_of_mem_pinchedRectangle
      (congrArg Subtype.val ((hr n).1 (xn, 0))) ((hr n).2.1 (xn, 0))
  have hzero : ((r n (xn, 0)).2 : ℝ) = 0 := by
    simpa [Set.Icc.coe_zero] using congrArg (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) hpeq
  linarith

private noncomputable def offDiagCoord {ε : ℕ+ → ℝ} (hε : IsDisjointCenterIntervals ε) :
    unitInterval :=
  ⟨baskovCenter 2 + ε 2,
    by linarith [baskovCenter_pos 2, hε.1 2],
    (baskovCenter_sub_pos_and_add_lt_one hε 2).2.le⟩

private lemma offDiagCoord_pos {ε : ℕ+ → ℝ} (hε : IsDisjointCenterIntervals ε) :
    0 < (offDiagCoord hε : ℝ) := by
  change 0 < baskovCenter 2 + ε 2
  linarith [baskovCenter_pos 2, hε.1 2]

private lemma offDiagCoord_lt_one {ε : ℕ+ → ℝ} (hε : IsDisjointCenterIntervals ε) :
    (offDiagCoord hε : ℝ) < 1 :=
  (baskovCenter_sub_pos_and_add_lt_one hε 2).2

private lemma offDiag_retraction_one {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n))
    (y : unitInterval) :
    r 1 (offDiagCoord hε, y) = (offDiagCoord hε, y) := by
  refine retraction_eq_self_of_abs_sub_ge (hε.1 1) (hr 1) ?_
  have hle := baskovCenter_two_add_le_one_sub hε
  change ε 1 ≤ |(baskovCenter 2 + ε 2) - baskovCenter 1|
  rw [abs_of_nonpos (by linarith [hε.1 1])]
  linarith

private lemma offDiag_retraction_two {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n))
    (y : unitInterval) :
    r 2 (offDiagCoord hε, y) = (offDiagCoord hε, y) := by
  refine retraction_eq_self_of_abs_sub_ge (hε.1 2) (hr 2) ?_
  change ε 2 ≤ |(baskovCenter 2 + ε 2) - baskovCenter 2|
  rw [add_sub_cancel_left, abs_of_pos (hε.1 2)]

private lemma offDiag_twist_one {ε : ℕ+ → ℝ} (hε : IsDisjointCenterIntervals ε)
    (y : unitInterval) :
    baskovTwistFun (baskovCenter 1) (offDiagCoord hε, y) = (offDiagCoord hε, y) := by
  refine baskovTwistFun_of_le ?_
  change baskovCenter 2 + ε 2 ≤ baskovCenter 1
  linarith [baskovCenter_two_add_le_one_sub hε, hε.1 1]

private lemma offDiag_twist_two {ε : ℕ+ → ℝ} (hε : IsDisjointCenterIntervals ε)
    (y : unitInterval) :
    baskovTwistFun (baskovCenter 2) (offDiagCoord hε, y) =
      (offDiagCoord hε, unitInterval.symm y) := by
  refine baskovTwistFun_of_gt ?_
  change baskovCenter 2 < baskovCenter 2 + ε 2
  linarith [hε.1 2]

/-- For every valid choice of `(ε, r)` in Baskov Section 3, the off-diagonal identity
$\bar{h}_2 \circ h_1 = p_2 \circ p_1$ fails at `cylinderMk (baskovCenter 2 + ε 2, 0)`. -/
theorem baskovHbar_two_comp_baskovH_one_ne {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    (baskovHbar hε hr 2).comp (baskovH hε hr 1) ≠
      (baskovP hε hr 2).comp (baskovP hε hr 1) := by
  intro heq
  have hval := ContinuousMap.congr_fun heq (cylinderMk (offDiagCoord hε, 0))
  simp only [ContinuousMap.comp_apply, baskovH_mk, baskovHbar_mk, baskovP_mk,
    offDiag_retraction_one hε hr, offDiag_twist_one hε,
    offDiag_retraction_two hε hr, offDiag_twist_two hε, unitInterval.symm_zero] at hval
  have hpeq := cylinderMk_eq_cylinderMk_of_fst_mem_Ioo (offDiagCoord_pos hε)
    (offDiagCoord_lt_one hε) hval
  have hy := congrArg (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) hpeq
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hy
  norm_num at hy

/-- For every valid choice of `(ε, r)` in Baskov Section 3, the off-diagonal identity
$h_1 \circ \bar{h}_2 = q_1 \circ q_2$ fails at `mobiusMk (baskovCenter 2 + ε 2, 0)`. -/
theorem baskovH_one_comp_baskovHbar_two_ne {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    (baskovH hε hr 1).comp (baskovHbar hε hr 2) ≠
      (baskovQ hε hr 1).comp (baskovQ hε hr 2) := by
  intro heq
  have hval := ContinuousMap.congr_fun heq (mobiusMk (offDiagCoord hε, 0))
  simp only [ContinuousMap.comp_apply, baskovHbar_mk, baskovH_mk, baskovQ_mk,
    offDiag_retraction_two hε hr, offDiag_twist_two hε, unitInterval.symm_zero,
    offDiag_retraction_one hε hr, offDiag_twist_one hε] at hval
  have hpeq := mobiusMk_eq_mobiusMk_of_fst_mem_Ioo (offDiagCoord_pos hε)
    (offDiagCoord_lt_one hε) hval
  have hy := congrArg (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) hpeq
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hy
  norm_num at hy

/-- For every valid choice of `(ε, r)`, Baskov's Section 3 maps `(baskovP, baskovQ, baskovH,
baskovHbar)` do not form a `ProjectionsAndTwists` system. -/
theorem baskovSection3_not_projectionsAndTwists {ε : ℕ+ → ℝ}
    {r : ℕ+ → C(unitInterval × unitInterval, unitInterval × unitInterval)}
    (hε : IsDisjointCenterIntervals ε)
    (hr : ∀ n, IsSymmetricVerticalRetraction (baskovCenter n) (ε n) (r n)) :
    ¬ ∃ pt : ProjectionsAndTwists cylinder mobiusStrip,
      pt.p = baskovP hε hr ∧ pt.q = baskovQ hε hr ∧
        pt.h = baskovH hε hr ∧ pt.hbar = baskovHbar hε hr := by
  rintro ⟨pt, hp, -, hh, hhbar⟩
  have heq : (baskovHbar hε hr 2).comp (baskovH hε hr 1) =
      (baskovP hε hr 2).comp (baskovP hε hr 1) := by
    rw [← hp, ← hh, ← hhbar]
    exact pt.hbar_comp_h 1 2
  exact baskovHbar_two_comp_baskovH_one_ne hε hr heq

end Section3Construction

end Papers.arxiv_2512_17618
