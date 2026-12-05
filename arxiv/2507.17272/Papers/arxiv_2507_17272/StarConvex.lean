module

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Star-Convex Functions and First-Order Variational Inequality

Core theory of constrained global minimizer sets and star-convex functions on subsets of finite-
dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`:

1. **Constrained global minimizer set (`Papers.arxiv_2507_17272.globalMinSet`)**: the set
   `X* = {x ∈ C | IsMinOn f C x}` of feasible global minimizers of `f` on `C`, its subset and
   constancy properties, attainment of `sInf (f '' C)` on `globalMinSet C f`, characterization via
   `sInf (f '' C)` whenever `(globalMinSet C f).Nonempty`, Weierstrass nonemptiness on nonempty
   compact domains, and singleton characterization under a strict global minimum.
2. **Star-convex functions (`Papers.arxiv_2507_17272.IsStarConvexFunOn`)**: convexity of `C`,
nonemptiness of
   `globalMinSet C f`, and the secant inequality along rays toward every global minimizer;
   directional-step reformulation `f (x + lam • (xStar - x)) ≤ f x + lam * (f xStar - f x)`;
   convexity of `globalMinSet C f` and star-convexity of sublevel sets; bridges from
   `ConvexOn ℝ C f` (under explicit nonemptiness of `globalMinSet C f` or compactness of `C`) and
   from strict global minimizers.
3. **First-order gradient inequality**: for any differentiable function `f` that is star-convex on
   `C`, every feasible point `x ∈ C` and global minimizer `xStar ∈ globalMinSet C f` satisfy
   `⟪gradient f x, xStar - x⟫_ℝ ≤ f xStar - f x = sInf (f '' C) - f x`, ensuring in particular that
   every first-order stationary point on `C` is a global minimizer.
4. **Benchmark witnesses**: star-convexity of `x ↦ ‖x‖ ^ 2` on `Set.univ`, failure of star-convexity
   for `x ↦ -‖x‖ ^ 2` on `Set.univ` (via empty `globalMinSet`) when `1 ≤ n`, and failure of
   star-convexity for `x ↦ -‖x‖ ^ 2` on `Metric.closedBall 0 1` (despite nonempty `globalMinSet`)
   when `1 ≤ n`.

## Main declarations

- **Global minimizer set**: `Papers.arxiv_2507_17272.globalMinSet`,
  `Papers.arxiv_2507_17272.globalMinSet_def`,
  `Papers.arxiv_2507_17272.mem_globalMinSet_iff`, `Papers.arxiv_2507_17272.globalMinSet_subset`,
  `Papers.arxiv_2507_17272.apply_le_of_mem_globalMinSet`,
  `Papers.arxiv_2507_17272.eq_on_globalMinSet`,
  `Papers.arxiv_2507_17272.bddBelow_image_of_nonempty_globalMinSet`,
  `Papers.arxiv_2507_17272.sInf_image_eq_of_mem_globalMinSet`,
  `Papers.arxiv_2507_17272.sInf_image_le_of_mem_of_nonempty_globalMinSet`,
  `Papers.arxiv_2507_17272.mem_globalMinSet_iff_eq_sInf`,
  `Papers.arxiv_2507_17272.nonempty_globalMinSet_of_isCompact`,
  `Papers.arxiv_2507_17272.globalMinSet_eq_singleton_of_strict_min`.
- **Star-convex functions**: `Papers.arxiv_2507_17272.IsStarConvexFunOn`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_def`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_iff`,
  `Papers.arxiv_2507_17272.IsStarConvexFunOn.convex`,
  `Papers.arxiv_2507_17272.IsStarConvexFunOn.globalMinSet_nonempty`,
  `Papers.arxiv_2507_17272.IsStarConvexFunOn.nonempty`,
  `Papers.arxiv_2507_17272.IsStarConvexFunOn.apply_combo_le`,
  `Papers.arxiv_2507_17272.IsStarConvexFunOn.apply_add_smul_sub_le`,
  `Papers.arxiv_2507_17272.IsStarConvexFunOn.convex_globalMinSet`,
  `Papers.arxiv_2507_17272.IsStarConvexFunOn.starConvex_sublevel`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_of_convexOn`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_of_convexOn_isCompact`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_of_strict_min`.
- **First-order variational inequality**:
  `Papers.arxiv_2507_17272.inner_gradient_le_apply_sub_of_isStarConvexFunOn`,
  `Papers.arxiv_2507_17272.inner_gradient_le_sub_of_isStarConvexFunOn`,
  `Papers.arxiv_2507_17272.sub_sInf_le_inner_gradient_of_isStarConvexFunOn`,
  `Papers.arxiv_2507_17272.mem_globalMinSet_of_forall_inner_gradient_nonneg`.
- **Benchmark witnesses**: `Papers.arxiv_2507_17272.globalMinSet_norm_sq`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_norm_sq`,
  `Papers.arxiv_2507_17272.not_isStarConvexFunOn_neg_norm_sq`,
  `Papers.arxiv_2507_17272.not_isStarConvexFunOn_closedBall_neg_norm_sq`.

## Source correspondence

Formalizes the core definitions and first-order theory of Section 3 of
R. Díaz Millán, O. P. Ferreira, and J. Ugon, *Frank--Wolfe algorithm for star-convex functions*
(`arXiv:2507.17272v1`):

- Definition 3.1 (`\label{def:star-conv}`, `\eqref{eq:star-conv}`):
  `Papers.arxiv_2507_17272.globalMinSet` and
  `Papers.arxiv_2507_17272.IsStarConvexFunOn`, together with the implication from convex functions
  with
  nonempty global minimizer set noted immediately following the definition
  (`Papers.arxiv_2507_17272.isStarConvexFunOn_of_convexOn`,
  `Papers.arxiv_2507_17272.isStarConvexFunOn_of_convexOn_isCompact`).
- Proposition 3.8:
  `Papers.arxiv_2507_17272.inner_gradient_le_apply_sub_of_isStarConvexFunOn` and
  `Papers.arxiv_2507_17272.inner_gradient_le_sub_of_isStarConvexFunOn`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2507_17272

/-! ### Constrained global minimizer set -/

section GlobalMinSet

/-- The set of constrained global minimizers of `f` over `C` in `EuclideanSpace ℝ (Fin n)`,
consisting of all feasible points `x ∈ C` that minimize `f` across `C`. -/
def globalMinSet {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | IsMinOn f C x}

/-- Definitional expansion of `Papers.arxiv_2507_17272.globalMinSet`. -/
theorem globalMinSet_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    globalMinSet C f = {x ∈ C | IsMinOn f C x} := by
  rw [globalMinSet]

@[simp, grind =]
theorem mem_globalMinSet_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ globalMinSet C f ↔ x ∈ C ∧ IsMinOn f C x :=
  Iff.rfl

/-- Every global minimizer of `f` on `C` belongs to the feasible set `C`. -/
theorem globalMinSet_subset {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    globalMinSet C f ⊆ C :=
  fun _ hx ↦ hx.1

/-- A global minimizer `xStar ∈ globalMinSet C f` achieves a value no larger than `f x` at any
feasible point `x ∈ C`. -/
theorem apply_le_of_mem_globalMinSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar x : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ globalMinSet C f) (hx : x ∈ C) :
    f xStar ≤ f x :=
  isMinOn_iff.mp hxStar.2 x hx

/-- Any two global minimizers of `f` on `C` attain the same objective value. -/
theorem eq_on_globalMinSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ globalMinSet C f) (hx₂ : x₂ ∈ globalMinSet C f) :
    f x₁ = f x₂ :=
  le_antisymm (apply_le_of_mem_globalMinSet hx₁ hx₂.1) (apply_le_of_mem_globalMinSet hx₂ hx₁.1)

/-- If `globalMinSet C f` is nonempty, the image `f '' C` is bounded below. -/
theorem bddBelow_image_of_nonempty_globalMinSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hne : (globalMinSet C f).Nonempty) :
    BddBelow (f '' C) := by
  rcases hne with ⟨xStar, hxStar⟩
  refine ⟨f xStar, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact apply_le_of_mem_globalMinSet hxStar hx

/-- At any global minimizer `xStar ∈ globalMinSet C f`, the infimum `sInf (f '' C)` equals
`f xStar`. -/
theorem sInf_image_eq_of_mem_globalMinSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ globalMinSet C f) :
    sInf (f '' C) = f xStar := by
  refine IsLeast.csInf_eq ⟨mem_image_of_mem f hxStar.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact apply_le_of_mem_globalMinSet hxStar hx

/-- Whenever `globalMinSet C f` is nonempty, `sInf (f '' C)` bounds `f x` from below for every
feasible point `x ∈ C`. -/
theorem sInf_image_le_of_mem_of_nonempty_globalMinSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hne : (globalMinSet C f).Nonempty) (hx : x ∈ C) :
    sInf (f '' C) ≤ f x := by
  rcases hne with ⟨xStar, hxStar⟩
  rw [sInf_image_eq_of_mem_globalMinSet hxStar]
  exact apply_le_of_mem_globalMinSet hxStar hx

/-- When `globalMinSet C f` is nonempty, a point `x` belongs to `globalMinSet C f` if and only if
`x ∈ C` and `f x = sInf (f '' C)`. -/
theorem mem_globalMinSet_iff_eq_sInf {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hne : (globalMinSet C f).Nonempty) :
    x ∈ globalMinSet C f ↔ x ∈ C ∧ f x = sInf (f '' C) := by
  rcases hne with ⟨xStar, hxStar⟩
  rw [sInf_image_eq_of_mem_globalMinSet hxStar]
  refine ⟨fun hx ↦ ⟨hx.1, eq_on_globalMinSet hx hxStar⟩, ?_⟩
  rintro ⟨hx, hfx⟩
  refine ⟨hx, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  rw [hfx]
  exact apply_le_of_mem_globalMinSet hxStar hy

/-- A continuous function on a nonempty compact set `C` in `EuclideanSpace ℝ (Fin n)` has a
nonempty set of global minimizers on `C`. -/
theorem nonempty_globalMinSet_of_isCompact {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcomp : IsCompact C) (hne : C.Nonempty)
    (hcont : ContinuousOn f C) :
    (globalMinSet C f).Nonempty :=
  hcomp.exists_isMinOn hne hcont

/-- If `xStar ∈ C` is a strict global minimizer of `f` on `C`, then `globalMinSet C f` is the
singleton `{xStar}`. -/
theorem globalMinSet_eq_singleton_of_strict_min {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ C)
    (hstrict : ∀ x ∈ C, x ≠ xStar → f xStar < f x) :
    globalMinSet C f = {xStar} := by
  ext x
  simp only [mem_globalMinSet_iff, mem_singleton_iff, isMinOn_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact (hmin xStar hxStar).not_gt (hstrict x hx hne)
  · intro hx
    rw [hx]
    refine ⟨hxStar, fun y hy ↦ ?_⟩
    by_cases hne : y = xStar
    · rw [hne]
    · exact (hstrict y hy hne).le

end GlobalMinSet

/-! ### Star-convex functions -/

section StarConvexFun

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is star-convex on `C` if `C` is convex, the
global minimizer set `globalMinSet C f` is nonempty, and for every global minimizer
`xStar ∈ globalMinSet C f`, feasible point `x ∈ C`, and scalar `lam ∈ [0, 1]`,
`f (lam • xStar + (1 - lam) • x) ≤ lam * f xStar + (1 - lam) * f x`. -/
def IsStarConvexFunOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Convex ℝ C ∧ (globalMinSet C f).Nonempty ∧
    ∀ xStar ∈ globalMinSet C f, ∀ x ∈ C, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      f (lam • xStar + (1 - lam) • x) ≤ lam * f xStar + (1 - lam) * f x

/-- Definitional expansion of `Papers.arxiv_2507_17272.IsStarConvexFunOn`. -/
theorem isStarConvexFunOn_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStarConvexFunOn C f =
      (Convex ℝ C ∧ (globalMinSet C f).Nonempty ∧
        ∀ xStar ∈ globalMinSet C f, ∀ x ∈ C, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          f (lam • xStar + (1 - lam) • x) ≤ lam * f xStar + (1 - lam) * f x) := by
  rw [IsStarConvexFunOn]

@[simp, grind =]
theorem isStarConvexFunOn_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStarConvexFunOn C f ↔
      Convex ℝ C ∧ (globalMinSet C f).Nonempty ∧
        ∀ xStar ∈ globalMinSet C f, ∀ x ∈ C, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          f (lam • xStar + (1 - lam) • x) ≤ lam * f xStar + (1 - lam) * f x :=
  Iff.rfl

/-- If `f` is star-convex on `C`, then `C` is convex. -/
theorem IsStarConvexFunOn.convex {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hstar : IsStarConvexFunOn C f) :
    Convex ℝ C :=
  hstar.1

/-- If `f` is star-convex on `C`, then `globalMinSet C f` is nonempty. -/
theorem IsStarConvexFunOn.globalMinSet_nonempty {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hstar : IsStarConvexFunOn C f) :
    (globalMinSet C f).Nonempty :=
  hstar.2.1

/-- If `f` is star-convex on `C`, then the domain `C` is nonempty. -/
theorem IsStarConvexFunOn.nonempty {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hstar : IsStarConvexFunOn C f) :
    C.Nonempty :=
  hstar.globalMinSet_nonempty.mono globalMinSet_subset

/-- The defining secant inequality of a star-convex function along segments toward any global
minimizer `xStar ∈ globalMinSet C f`. -/
theorem IsStarConvexFunOn.apply_combo_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hstar : IsStarConvexFunOn C f) (hxStar : xStar ∈ globalMinSet C f) (hx : x ∈ C)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    f (lam • xStar + (1 - lam) • x) ≤ lam * f xStar + (1 - lam) * f x :=
  hstar.2.2 xStar hxStar x hx lam hlam

/-- Directional-step form of star-convexity: moving from `x ∈ C` toward `xStar ∈ globalMinSet C f`
by step size `lam ∈ [0, 1]` decreases `f` by at least `lam * (f x - f xStar)`. -/
theorem IsStarConvexFunOn.apply_add_smul_sub_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hstar : IsStarConvexFunOn C f) (hxStar : xStar ∈ globalMinSet C f) (hx : x ∈ C)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    f (x + lam • (xStar - x)) ≤ f x + lam * (f xStar - f x) := by
  have hpt : x + lam • (xStar - x) = lam • xStar + (1 - lam) • x := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hpt]
  calc
    f (lam • xStar + (1 - lam) • x) ≤ lam * f xStar + (1 - lam) * f x :=
      hstar.apply_combo_le hxStar hx hlam
    _ = f x + lam * (f xStar - f x) := by ring

/-- The set of global minimizers `globalMinSet C f` of any star-convex function on `C` is convex. -/
theorem IsStarConvexFunOn.convex_globalMinSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hstar : IsStarConvexFunOn C f) :
    Convex ℝ (globalMinSet C f) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  refine ⟨hstar.convex hx₁.1 hx₂.1 ha hb hab, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  rw [hb_eq]
  calc
    f (a • x₁ + (1 - a) • x₂) ≤ a * f x₁ + (1 - a) * f x₂ :=
      hstar.apply_combo_le hx₁ hx₂.1 ha_mem
    _ = a * f x₁ + (1 - a) * f x₁ := by rw [eq_on_globalMinSet hx₂ hx₁]
    _ = f x₁ := by ring
    _ ≤ f y := apply_le_of_mem_globalMinSet hx₁ hy

/-- Every sublevel set `{x ∈ C | f x ≤ α}` of a star-convex function on `C` is star-convex in the
geometric sense (`StarConvex ℝ`) with respect to each global minimizer `xStar ∈ globalMinSet C f`.
-/
theorem IsStarConvexFunOn.starConvex_sublevel {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hstar : IsStarConvexFunOn C f) (hxStar : xStar ∈ globalMinSet C f) (α : ℝ) :
    StarConvex ℝ xStar {x ∈ C | f x ≤ α} := by
  intro x hx a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  refine ⟨hstar.convex hxStar.1 hx.1 ha hb hab, ?_⟩
  rw [hb_eq]
  have hmin : f xStar ≤ α := (apply_le_of_mem_globalMinSet hxStar hx.1).trans hx.2
  calc
    f (a • xStar + (1 - a) • x) ≤ a * f xStar + (1 - a) * f x :=
      hstar.apply_combo_le hxStar hx.1 ha_mem
    _ ≤ a * α + (1 - a) * α :=
      add_le_add (mul_le_mul_of_nonneg_left hmin ha) (mul_le_mul_of_nonneg_left hx.2 (by linarith))
    _ = α := by ring

/-- Every convex function on a convex set `C` whose global minimizer set `globalMinSet C f` is
nonempty is star-convex on `C`. -/
theorem isStarConvexFunOn_of_convexOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC : Convex ℝ C) (hf : ConvexOn ℝ C f)
    (hne : (globalMinSet C f).Nonempty) :
    IsStarConvexFunOn C f :=
  ⟨hC, hne, fun _ hxStar _ hx _ hlam ↦
    hf.2 hxStar.1 hx hlam.1 (sub_nonneg.mpr hlam.2) (add_sub_cancel _ _)⟩

/-- Every continuous convex function on a nonempty compact convex set `C` in
`EuclideanSpace ℝ (Fin n)` is star-convex on `C`. -/
theorem isStarConvexFunOn_of_convexOn_isCompact {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC : Convex ℝ C) (hcomp : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hcont : ContinuousOn f C) :
    IsStarConvexFunOn C f :=
  isStarConvexFunOn_of_convexOn hC hf (nonempty_globalMinSet_of_isCompact hcomp hne hcont)

/-- Constructor for star-convexity when `f` has a strict global minimizer `xStar ∈ C` and satisfies
the secant inequality toward `xStar`. -/
theorem isStarConvexFunOn_of_strict_min {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC : Convex ℝ C) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ C) (hstrict : ∀ x ∈ C, x ≠ xStar → f xStar < f x)
    (hcombo : ∀ x ∈ C, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      f (lam • xStar + (1 - lam) • x) ≤ lam * f xStar + (1 - lam) * f x) :
    IsStarConvexFunOn C f := by
  have hmin : globalMinSet C f = {xStar} := globalMinSet_eq_singleton_of_strict_min hxStar hstrict
  refine ⟨hC, ⟨xStar, by rw [hmin]; exact mem_singleton xStar⟩, fun y hy x hx lam hlam ↦ ?_⟩
  rw [hmin, mem_singleton_iff] at hy
  subst hy
  exact hcombo x hx lam hlam

end StarConvexFun

/-! ### First-order variational inequality -/

section FirstOrder

/-- First-order gradient inequality for differentiable star-convex functions: for every feasible
point `x ∈ C` and global minimizer `xStar ∈ globalMinSet C f`,
`⟪gradient f x, xStar - x⟫_ℝ ≤ f xStar - f x`. -/
theorem inner_gradient_le_apply_sub_of_isStarConvexFunOn {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x xStar : EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hstar : IsStarConvexFunOn C f) (hx : x ∈ C) (hxStar : xStar ∈ globalMinSet C f) :
    ⟪gradient f x, xStar - x⟫_ℝ ≤ f xStar - f x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (xStar - x)) (xStar - x) 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (xStar - x)).const_add x
  have hf_at : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (xStar - x)) := by
    simpa using (hf x).hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • (xStar - x)))
      ⟪gradient f x, xStar - x⟫_ℝ 0 := by
    rw [inner_gradient_left]
    exact hf_at.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (xStar - x)) - f x)) (𝓝[>] 0)
      (𝓝 ⟪gradient f x, xStar - x⟫_ℝ) := by
    simpa [zero_add, smul_eq_mul] using hderiv.tendsto_slope_zero_right
  refine le_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hsec := hstar.apply_add_smul_sub_le hxStar hx (Ioc_subset_Icc_self ht)
  rw [inv_mul_le_iff₀ ht.1]
  linarith

/-- Optimal-value form of the first-order gradient inequality for differentiable star-convex
functions: for every feasible point `x ∈ C` and global minimizer `xStar ∈ globalMinSet C f`,
`⟪gradient f x, xStar - x⟫_ℝ ≤ sInf (f '' C) - f x`. -/
theorem inner_gradient_le_sub_of_isStarConvexFunOn {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x xStar : EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hstar : IsStarConvexFunOn C f) (hx : x ∈ C) (hxStar : xStar ∈ globalMinSet C f) :
    ⟪gradient f x, xStar - x⟫_ℝ ≤ sInf (f '' C) - f x := by
  rw [sInf_image_eq_of_mem_globalMinSet hxStar]
  exact inner_gradient_le_apply_sub_of_isStarConvexFunOn hf hstar hx hxStar

/-- Upper bound on the objective suboptimality `f x - sInf (f '' C)` of a differentiable
star-convex function in terms of the gradient pairing `⟪gradient f x, x - xStar⟫_ℝ`. -/
theorem sub_sInf_le_inner_gradient_of_isStarConvexFunOn {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x xStar : EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hstar : IsStarConvexFunOn C f) (hx : x ∈ C) (hxStar : xStar ∈ globalMinSet C f) :
    f x - sInf (f '' C) ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
  have h := inner_gradient_le_sub_of_isStarConvexFunOn hf hstar hx hxStar
  have hneg : ⟪gradient f x, xStar - x⟫_ℝ = -⟪gradient f x, x - xStar⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- Every first-order stationary point `x ∈ C` (satisfying `0 ≤ ⟪gradient f x, y - x⟫_ℝ` for all
`y ∈ C`) of a differentiable star-convex function on `C` is a global minimizer on `C`. -/
theorem mem_globalMinSet_of_forall_inner_gradient_nonneg {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f) (hstar : IsStarConvexFunOn C f)
    (hx : x ∈ C) (hstat : ∀ y ∈ C, 0 ≤ ⟪gradient f x, y - x⟫_ℝ) :
    x ∈ globalMinSet C f := by
  rcases hstar.globalMinSet_nonempty with ⟨xStar, hxStar⟩
  have hle : f x ≤ f xStar := by
    have h1 := hstat xStar hxStar.1
    have h2 := inner_gradient_le_apply_sub_of_isStarConvexFunOn hf hstar hx hxStar
    linarith
  exact ⟨hx, isMinOn_iff.mpr fun y hy ↦ hle.trans (apply_le_of_mem_globalMinSet hxStar hy)⟩

end FirstOrder

/-! ### Positive and negative benchmark witnesses -/

section Witnesses

/-- The global minimizer set of `x ↦ ‖x‖ ^ 2` over `EuclideanSpace ℝ (Fin n)` is `{0}`. -/
theorem globalMinSet_norm_sq {n : ℕ} :
    globalMinSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ ‖x‖ ^ 2) = {0} := by
  refine globalMinSet_eq_singleton_of_strict_min (mem_univ 0) fun x _ hx ↦ ?_
  simpa using pow_pos (norm_pos_iff.mpr hx) 2

/-- The squared Euclidean norm `x ↦ ‖x‖ ^ 2` is star-convex on `Set.univ` in every dimension `n`.
-/
theorem isStarConvexFunOn_norm_sq {n : ℕ} :
    IsStarConvexFunOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ ‖x‖ ^ 2) := by
  refine isStarConvexFunOn_of_strict_min convex_univ (mem_univ (0 : EuclideanSpace ℝ (Fin n)))
    (fun x _ hx ↦ by simpa using pow_pos (norm_pos_iff.mpr hx) 2) fun x _ lam hlam ↦ ?_
  have hsub : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hsq : (1 - lam) ^ 2 ≤ 1 - lam := by nlinarith [hlam.1, hlam.2]
  rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hsub, mul_pow, norm_zero]
  nlinarith [sq_nonneg ‖x‖]

/-- In positive dimension `1 ≤ n`, the concave quadratic `x ↦ -‖x‖ ^ 2` is not star-convex on
`Set.univ` because it has no global minimizer. -/
theorem not_isStarConvexFunOn_neg_norm_sq {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsStarConvexFunOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ -‖x‖ ^ 2) := by
  intro hstar
  rcases hstar.globalMinSet_nonempty with ⟨xStar, hxStar⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let y : EuclideanSpace ℝ (Fin n) := (‖xStar‖ + 1) • e₀
  have hy_norm : ‖y‖ = ‖xStar‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have hmin : -‖xStar‖ ^ 2 ≤ -‖y‖ ^ 2 := apply_le_of_mem_globalMinSet hxStar (mem_univ y)
  rw [hy_norm] at hmin
  nlinarith [norm_nonneg xStar]

/-- In positive dimension `1 ≤ n`, `x ↦ -‖x‖ ^ 2` on `Metric.closedBall 0 1` fails to be
star-convex even though the domain is compact convex and `globalMinSet` is nonempty. -/
theorem not_isStarConvexFunOn_closedBall_neg_norm_sq {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsStarConvexFunOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ -‖x‖ ^ 2) := by
  intro hstar
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [Metric.mem_closedBall, he₀]
  have hne₀_mem : -e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [Metric.mem_closedBall, he₀]
  have he₀_min : e₀ ∈ globalMinSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ -‖x‖ ^ 2) := by
    refine ⟨he₀_mem, isMinOn_iff.mpr fun x hx ↦ ?_⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    rw [he₀]
    nlinarith [norm_nonneg x]
  have hsec := hstar.apply_combo_le he₀_min hne₀_mem (lam := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid : (1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • -e₀ = 0 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, smul_neg, add_neg_cancel]
  rw [hmid, norm_zero, norm_neg, he₀] at hsec
  norm_num at hsec

end Witnesses

end Papers.arxiv_2507_17272
