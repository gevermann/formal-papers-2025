module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2509_01151.Algorithms

/-!
# Nonsmooth Fractional Programming: Fractional Optimization Models and Splitting Operators

Concrete fractional programming models, constraint-set geometries, cyclic and simultaneous
projection splitting operators, and sum-of-ratios index-padding equivalences for *Subgradient
Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point Constraints*
(`arXiv:2509.01151`, `PN_FSSM_submitted.tex`, Section 5):

1. **Quadratic-to-linear model**: `quadFormObj`, `affineConstraintSet`, `posBoxSet`, strong
   convexity and nonnegativity (including $Q = P^\dagger P + k I$), positive linear denominator
   bounds, and unique solvability under $T = P_{\mathrm{box}} \circ P_{\mathrm{aff}}$.
2. **Cobb–Douglas cost-to-profit model**: `affineCostObj`, `cobbDouglasProfit` with concavity,
   continuity, and bounds $a_0 l \le \Phi(x) \le a_0 u$, quasiconvexity and global minimum
   attainment, two-sided funding half-spaces `fundingHalfSpace`, and SQNE/demiclosedness/fixed-point
   identities for `cyclicBoxProj` and `simultaneousBoxProj`.
3. **Sum-of-ratios index-padding equivalences**: `padZeroNumerators`, `padUnitDenominators`
   ($m \le q$), and `padIdOperators` ($q \le m$), preserving objectives, common fixed points,
   solution sets, optimal values, convexity/concavity, denominator bounds, and firm
   nonexpansiveness.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- **Quadratic-to-linear model**: `quadFormObj`, `affineConstraintSet`, `posBoxSet`,
  `isClosed_affineConstraintSet`, `convex_affineConstraintSet`, `isClosed_posBoxSet`,
  `convex_posBoxSet`, `isBounded_posBoxSet`, `nonempty_posBoxSet`, `quadFormObj_nonneg`,
  `strongConvexOn_quadFormObj`, `isSymm_and_coercive_adjoint_comp_add_smul_id`,
  `strongConvexOn_quadFormObj_adjoint_add_dim`, `concaveOn_inner_const`,
  `inner_bounds_on_posBoxSet`, `alternatingBoxAffineProj_properties_and_existsUnique_sol`.
- **Cobb–Douglas cost-to-profit model**: `affineCostObj`, `convexOn_affineCostObj`,
  `continuous_affineCostObj`, `affineCostObj_nonneg_on_posBoxSet`, `cobbDouglasProfit`,
  `concaveOn_cobbDouglasProfit`, `continuousOn_cobbDouglasProfit`,
  `cobbDouglasProfit_bounds_on_posBoxSet`, `quasiconvexOn_costToProfit_on_posBoxSet`,
  `exists_isMinOn_costToProfit`, `fundingHalfSpace`, `isClosed_fundingHalfSpace`,
  `convex_fundingHalfSpace`, `mem_iInter_fundingHalfSpace_iff`, `cyclicBoxProj`,
  `cyclicBoxProj_properties`, `simultaneousBoxProj`, `simultaneousBoxProj_properties`.
- **Sum-of-ratios padding equivalences**: `padZeroNumerators`, `padUnitDenominators`,
  `sumOfRatiosObj_padZeroNumerators`, `sumOfRatiosSolSet_padZeroNumerators`,
  `sumOfRatiosOptVal_padZeroNumerators`, `convexOn_padZeroNumerators`, `padZeroNumerators_nonneg`,
  `concaveOn_padUnitDenominators`, `padUnitDenominators_bounds`, `padIdOperators`,
  `isFirmlyNonexpansive_padIdOperators`, `commonFixedPoints_padIdOperators`,
  `sumOfRatiosSolSet_padIdOperators`, `sumOfRatiosOptVal_padIdOperators`.

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`,
`\label{sect-numerical}`):

- Section 5.1 (`\label{FP-ex1}`, lines 1211–1225): `quadFormObj`, `affineConstraintSet`,
  `posBoxSet`, `strongConvexOn_quadFormObj`, `strongConvexOn_quadFormObj_adjoint_add_dim`,
  `inner_bounds_on_posBoxSet`, `alternatingBoxAffineProj_properties_and_existsUnique_sol`.
- Section 5.2 (`\label{1ex1-P-Incremental}`, lines 1264–1291): `affineCostObj`,
  `cobbDouglasProfit`, `concaveOn_cobbDouglasProfit`, `cobbDouglasProfit_bounds_on_posBoxSet`,
  `quasiconvexOn_costToProfit_on_posBoxSet`, `exists_isMinOn_costToProfit`, `fundingHalfSpace`,
  `mem_iInter_fundingHalfSpace_iff`, `cyclicBoxProj_properties`, `simultaneousBoxProj_properties`.
- Section 5.3 (`\label{ex2-P-Incremental}`, lines 1388–1411): `padZeroNumerators`,
  `padUnitDenominators`, `sumOfRatiosObj_padZeroNumerators`, `padIdOperators`,
  `commonFixedPoints_padIdOperators`, `sumOfRatiosSolSet_padZeroNumerators`,
  `sumOfRatiosSolSet_padIdOperators`.
-/

@[expose] public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Smooth Quadratic-to-Linear Fractional Model over Affine-Box Constraints -/

section QuadraticLinearModel
variable {k m : ℕ}

/-- Quadratic objective $x \mapsto \frac{1}{2} \langle x, Q x \rangle$ on $\mathbb{R}^k$. -/
noncomputable def quadFormObj (Q : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : ℝ := (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ
theorem quadFormObj_def (Q : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    quadFormObj Q = fun x ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ := rfl
@[simp, grind =] theorem quadFormObj_apply
    (Q : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : quadFormObj Q x = (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ := rfl

/-- Affine equality constraint set $\{x \in \mathbb{R}^k \mid A x = b\}$. -/
def affineConstraintSet (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin k)) := {x | A x = b}
theorem affineConstraintSet_def (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : affineConstraintSet A b = {x | A x = b} := rfl
@[simp, grind =] theorem mem_affineConstraintSet_iff
    {A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ affineConstraintSet A b ↔ A x = b := Iff.rfl
/-- Every affine equality constraint set $\{x \mid A x = b\}$ is closed. -/
theorem isClosed_affineConstraintSet (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : IsClosed (affineConstraintSet A b) :=
  isClosed_eq A.continuous continuous_const
/-- Every affine equality constraint set $\{x \mid A x = b\}$ is convex. -/
theorem convex_affineConstraintSet (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : Convex ℝ (affineConstraintSet A b) := by
  intro x hx y hy a c _ _ hac
  simp only [mem_affineConstraintSet_iff, map_add, map_smul] at hx hy ⊢
  rw [hx, hy, ← add_smul, hac, one_smul]

/-- Coordinate box constraint $[l, u]^k \subseteq \mathbb{R}^k$. -/
def posBoxSet (k : ℕ) (l u : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ j : Fin k, x.ofLp j ∈ Set.Icc l u}
theorem posBoxSet_def (k : ℕ) (l u : ℝ) :
    posBoxSet k l u = {x | ∀ j : Fin k, x.ofLp j ∈ Set.Icc l u} := rfl
@[simp, grind =] theorem mem_posBoxSet_iff {l u : ℝ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ posBoxSet k l u ↔ ∀ j : Fin k, x.ofLp j ∈ Set.Icc l u := Iff.rfl
/-- The coordinate box `posBoxSet k l u` is closed in $\mathbb{R}^k$. -/
theorem isClosed_posBoxSet (k : ℕ) (l u : ℝ) : IsClosed (posBoxSet k l u) := by
  have heq : posBoxSet k l u =
      ⋂ j : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp j) ⁻¹' Set.Icc l u := by
    ext x; simp [posBoxSet_def]
  rw [heq]; exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
/-- The coordinate box `posBoxSet k l u` is convex in $\mathbb{R}^k$. -/
theorem convex_posBoxSet (k : ℕ) (l u : ℝ) : Convex ℝ (posBoxSet k l u) :=
  fun _ hx _ hy _ _ ha hb hab j ↦ convex_Icc l u (hx j) (hy j) ha hb hab
/-- The coordinate box `posBoxSet k l u` is bounded in $\mathbb{R}^k$. -/
theorem isBounded_posBoxSet (k : ℕ) (l u : ℝ) : Bornology.IsBounded (posBoxSet k l u) := by
  let B : ℝ := max |l| |u|
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt ((k : ℝ) * B ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hcoord : ∀ j : Fin k, ‖x.ofLp j‖ ^ 2 ≤ B ^ 2 := fun j ↦ by
    have habs : |x.ofLp j| ≤ B := abs_le.mpr
      ⟨by linarith [le_abs_self (-l), abs_neg l, le_max_left |l| |u|, (hx j).1],
       by linarith [le_abs_self u, le_max_right |l| |u|, (hx j).2]⟩
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
/-- Whenever $l \le u$, `posBoxSet k l u` is nonempty. -/
theorem nonempty_posBoxSet (k : ℕ) {l u : ℝ} (hlu : l ≤ u) : (posBoxSet k l u).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin k ↦ l), fun _ ↦ ⟨le_rfl, hlu⟩⟩

/-- Nonnegativity of `quadFormObj Q x` when $Q$ is $c$-coercive with $c \ge 0$. -/
theorem quadFormObj_nonneg {Q : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)} {c : ℝ}
    (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪x, Q x⟫_ℝ) (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ quadFormObj Q x := by
  have hx : 0 ≤ ⟪x, Q x⟫_ℝ := (mul_nonneg hc (sq_nonneg ‖x‖)).trans (hcoer x)
  rw [quadFormObj_apply]; positivity
/-- Global $c$-strong convexity of `quadFormObj Q` when $Q$ is symmetric and $c$-coercive. -/
theorem strongConvexOn_quadFormObj {Q : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {c : ℝ} (hsymm : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪x, Q x⟫_ℝ) :
    StrongConvexOn Set.univ c (quadFormObj Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quadFormObj_apply, smul_eq_mul]
  have hxy : ⟪y, Q x⟫_ℝ = ⟪x, Q y⟫_ℝ := (real_inner_comm (Q x) y).trans (hsymm x y)
  have hexp : ⟪a • x + b • y, Q (a • x + b • y)⟫_ℝ =
      a ^ 2 * ⟪x, Q x⟫_ℝ + 2 * a * b * ⟪x, Q y⟫_ℝ + b ^ 2 * ⟪y, Q y⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hxy]; ring
  have hsub : ⟪x - y, Q (x - y)⟫_ℝ = ⟪x, Q x⟫_ℝ - 2 * ⟪x, Q y⟫_ℝ + ⟪y, Q y⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hxy]; ring
  have hdiff : a * ⟪x, Q x⟫_ℝ + b * ⟪y, Q y⟫_ℝ - ⟪a • x + b • y, Q (a • x + b • y)⟫_ℝ =
      a * b * ⟪x - y, Q (x - y)⟫_ℝ := by
    have hb_eq : b = 1 - a := by linarith
    rw [hexp, hsub, hb_eq]; ring
  linarith [mul_le_mul_of_nonneg_left (hcoer (x - y)) (mul_nonneg ha hb)]
/-- Any operator $Q = P^\dagger P + c I$ on $\mathbb{R}^k$ is symmetric and $c$-coercive. -/
theorem isSymm_and_coercive_adjoint_comp_add_smul_id
    (P : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (c : ℝ) :
    let Q := P.adjoint.comp P + c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
    (∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) ∧ ∀ x, c * ‖x‖ ^ 2 ≤ ⟪x, Q x⟫_ℝ := by
  intro Q; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [Q, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  · simp only [Q, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖P x‖]
/-- For $k > 0$, $Q = P^\dagger P + k I$ yields a $(k : \mathbb{R})$-strongly convex, nonnegative
quadratic objective. -/
theorem strongConvexOn_quadFormObj_adjoint_add_dim (hk : 0 < k)
    (P : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    let Q := P.adjoint.comp P + (k : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
    0 < (k : ℝ) ∧ StrongConvexOn Set.univ (k : ℝ) (quadFormObj Q) ∧ ∀ x, 0 ≤ quadFormObj Q x := by
  intro Q
  obtain ⟨hsymm, hcoer⟩ := isSymm_and_coercive_adjoint_comp_add_smul_id P (k : ℝ)
  exact ⟨Nat.cast_pos.mpr hk, strongConvexOn_quadFormObj hsymm hcoer,
    quadFormObj_nonneg hcoer (Nat.cast_nonneg k)⟩

/-- For any vector $s \in \mathbb{R}^k$, $x \mapsto \langle s, x \rangle$ is globally concave. -/
theorem concaveOn_inner_const (s : EuclideanSpace ℝ (Fin k)) :
    ConcaveOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪s, x⟫_ℝ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul, le_rfl]⟩
/-- On `posBoxSet k l u` with $k > 0$, $0 < l$, and $s_j > 0$,
$0 < l \sum_j s_j \le \langle s, x \rangle \le u \sum_j s_j$. -/
theorem inner_bounds_on_posBoxSet (hk : 0 < k) {l u : ℝ} (hl : 0 < l)
    {s : EuclideanSpace ℝ (Fin k)} (hs : ∀ j : Fin k, 0 < s.ofLp j)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ posBoxSet k l u) :
    0 < l * ∑ j : Fin k, s.ofLp j ∧
      l * ∑ j : Fin k, s.ofLp j ≤ ⟪s, x⟫_ℝ ∧ ⟪s, x⟫_ℝ ≤ u * ∑ j : Fin k, s.ofLp j := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsum_pos : 0 < ∑ j : Fin k, s.ofLp j :=
    Finset.sum_pos (fun j _ ↦ hs j) Finset.univ_nonempty
  have hinner : ⟪s, x⟫_ℝ = ∑ j : Fin k, x.ofLp j * s.ofLp j := by simp [PiLp.inner_apply]
  refine ⟨mul_pos hl hsum_pos, ?_, ?_⟩ <;> rw [hinner, Finset.mul_sum]
  · exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hx j).1 (hs j).le
  · exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hx j).2 (hs j).le

/-- Operator properties and unique global solvability of the quadratic-to-linear fractional program
over `affineConstraintSet A b ∩ posBoxSet k l u` under the alternating projection. -/
theorem alternatingBoxAffineProj_properties_and_existsUnique_sol (hk : 0 < k)
    {l u c : ℝ} (hl : 0 < l) (hc : 0 < c)
    {Q : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hsymm : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪x, Q x⟫_ℝ)
    {s : EuclideanSpace ℝ (Fin k)} (hs : ∀ j : Fin k, 0 < s.ofLp j)
    {A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    (hfeas : (affineConstraintSet A b ∩ posBoxSet k l u).Nonempty) :
    let T := metricProj (posBoxSet k l u) ∘ metricProj (affineConstraintSet A b)
    MonotoneOperator.IsStronglyQuasiNonexpansive (1 / 2) T ∧ LipschitzWith 1 T ∧
      MonotoneOperator.IsDemiclosedAtZero T ∧
      Function.fixedPoints T = affineConstraintSet A b ∩ posBoxSet k l u ∧
      Set.range T ⊆ posBoxSet k l u ∧
      ∃! xStar, xStar ∈ fractionalSolSet T (quadFormObj Q) (fun x ↦ ⟪s, x⟫_ℝ) := by
  intro T
  have hne_aff := hfeas.mono inter_subset_left
  have hne_box := hfeas.mono inter_subset_right
  have hT_sqne := MonotoneOperator.isStronglyQuasiNonexpansive_half_comp_metricProj hne_aff
    (isClosed_affineConstraintSet A b) (convex_affineConstraintSet A b) hne_box
    (isClosed_posBoxSet k l u) (convex_posBoxSet k l u) hfeas
  have hT_lip : LipschitzWith 1 T := by
    simpa using (lipschitzWith_one_metricProj (posBoxSet k l u)).comp
      (lipschitzWith_one_metricProj (affineConstraintSet A b))
  have hT_fix := MonotoneOperator.fixedPoints_comp_metricProj_eq hne_aff
    (isClosed_affineConstraintSet A b) (convex_affineConstraintSet A b) hne_box
    (isClosed_posBoxSet k l u) (convex_posBoxSet k l u) hfeas
  have hT_ran : Set.range T ⊆ posBoxSet k l u := by
    rintro _ ⟨x, rfl⟩
    exact metricProj_mem hne_box (isClosed_posBoxSet k l u) (convex_posBoxSet k l u) _
  refine ⟨hT_sqne, hT_lip, hT_lip.isDemiclosedAtZero, hT_fix, hT_ran, ?_⟩
  exact existsUnique_mem_fractionalSolSet (M := u * ∑ j : Fin k, s.ofLp j) (hT_fix.symm ▸ hfeas)
    hT_sqne (by norm_num) hT_lip.isDemiclosedAtZero (strongConvexOn_quadFormObj hsymm hcoer) hc
    (fun x _ ↦ quadFormObj_nonneg hcoer hc.le x) (concaveOn_inner_const s)
    (fun x hx ↦ (inner_bounds_on_posBoxSet hk hl hs (hT_ran hx)).1.trans_le
      (inner_bounds_on_posBoxSet hk hl hs (hT_ran hx)).2.1)
    (fun x hx ↦ (inner_bounds_on_posBoxSet hk hl hs (hT_ran hx)).2.2)

end QuadraticLinearModel

/-! ### 2. Cost-to-Profit Cobb–Douglas Model and Cyclic/Simultaneous Splitting Operators -/

section CobbDouglasModel
variable {k p q : ℕ}

/-- Affine total-cost numerator $x \mapsto \langle c, x \rangle + c_0$ on $\mathbb{R}^k$. -/
noncomputable def affineCostObj (c : EuclideanSpace ℝ (Fin k)) (c₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ := ⟪c, x⟫_ℝ + c₀
theorem affineCostObj_def (c : EuclideanSpace ℝ (Fin k)) (c₀ : ℝ) :
    affineCostObj c c₀ = fun x ↦ ⟪c, x⟫_ℝ + c₀ := rfl
@[simp, grind =] theorem affineCostObj_apply (c : EuclideanSpace ℝ (Fin k)) (c₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : affineCostObj c c₀ x = ⟪c, x⟫_ℝ + c₀ := rfl
/-- `affineCostObj c c₀` is globally convex on $\mathbb{R}^k$. -/
theorem convexOn_affineCostObj (c : EuclideanSpace ℝ (Fin k)) (c₀ : ℝ) :
    ConvexOn ℝ Set.univ (affineCostObj c c₀) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [affineCostObj_apply, inner_add_right, real_inner_smul_right, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]; linarith
/-- `affineCostObj c c₀` is continuous on $\mathbb{R}^k$. -/
theorem continuous_affineCostObj (c : EuclideanSpace ℝ (Fin k)) (c₀ : ℝ) :
    Continuous (affineCostObj c c₀) :=
  (continuous_const.inner continuous_id).add continuous_const
/-- Nonnegativity of `affineCostObj c c₀` on `posBoxSet k l u` for $l, c_j, c_0 \ge 0$. -/
theorem affineCostObj_nonneg_on_posBoxSet {l u : ℝ} (hl : 0 ≤ l)
    {c : EuclideanSpace ℝ (Fin k)} (hc : ∀ j : Fin k, 0 ≤ c.ofLp j) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ posBoxSet k l u) :
    0 ≤ affineCostObj c c₀ x := by
  have hinner : ⟪c, x⟫_ℝ = ∑ j : Fin k, x.ofLp j * c.ofLp j := by simp [PiLp.inner_apply]
  have hsum : 0 ≤ ∑ j : Fin k, x.ofLp j * c.ofLp j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hl.trans (hx j).1) (hc j)
  rw [affineCostObj_apply, hinner]; linarith

/-- Cobb–Douglas profit denominator $x \mapsto a_0 \prod_j x_j^{a_j}$ on $\mathbb{R}^k$. -/
noncomputable def cobbDouglasProfit (a₀ : ℝ) (a : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ := NonsmoothOptimization.cobbDouglasFun a₀ a x.ofLp
theorem cobbDouglasProfit_def (a₀ : ℝ) (a : Fin k → ℝ) :
    cobbDouglasProfit a₀ a = fun x ↦ NonsmoothOptimization.cobbDouglasFun a₀ a x.ofLp := rfl
@[simp, grind =] theorem cobbDouglasProfit_apply (a₀ : ℝ) (a : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    cobbDouglasProfit a₀ a x = NonsmoothOptimization.cobbDouglasFun a₀ a x.ofLp := rfl
/-- Concavity of `cobbDouglasProfit a₀ a` on `posBoxSet k l u` for $l \ge 0$, $a_0 \ge 0$,
$a_j \ge 0$, and $\sum_j a_j = 1$. -/
theorem concaveOn_cobbDouglasProfit {l u a₀ : ℝ} {a : Fin k → ℝ}
    (hl : 0 ≤ l) (ha₀ : 0 ≤ a₀) (ha : ∀ j : Fin k, 0 ≤ a j) (hsum : ∑ j : Fin k, a j = 1) :
    ConcaveOn ℝ (posBoxSet k l u) (cobbDouglasProfit a₀ a) :=
  ⟨convex_posBoxSet k l u, fun _ hx _ hy _ _ hp hq hpq ↦
    (NonsmoothOptimization.concaveOn_cobbDouglasFun ha₀ ha hsum).2
      (fun j ↦ hl.trans (hx j).1) (fun j ↦ hl.trans (hy j).1) hp hq hpq⟩
/-- Continuity of `cobbDouglasProfit a₀ a` on `posBoxSet k l u` when $l \ge 0$ and $a_j \ge 0$. -/
theorem continuousOn_cobbDouglasProfit {l u : ℝ} (a₀ : ℝ) {a : Fin k → ℝ}
    (hl : 0 ≤ l) (ha : ∀ j : Fin k, 0 ≤ a j) :
    ContinuousOn (cobbDouglasProfit a₀ a) (posBoxSet k l u) :=
  (NonsmoothOptimization.continuousOn_cobbDouglasFun a₀ ha).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)).continuousOn fun _ hx j ↦ hl.trans (hx j).1
/-- Explicit positive bounds $0 < a_0 l \le \Phi(x) \le a_0 u$ for `cobbDouglasProfit a₀ a` on
`posBoxSet k l u` when $0 < l \le u$, $a_0 > 0$, $a_j \ge 0$, and $\sum_j a_j = 1$. -/
theorem cobbDouglasProfit_bounds_on_posBoxSet {l u a₀ : ℝ} {a : Fin k → ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (ha₀ : 0 < a₀) (ha : ∀ j : Fin k, 0 ≤ a j)
    (hsum : ∑ j : Fin k, a j = 1) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ posBoxSet k l u) :
    0 < a₀ * l ∧ a₀ * l ≤ cobbDouglasProfit a₀ a x ∧ cobbDouglasProfit a₀ a x ≤ a₀ * u := by
  have hu : 0 < u := hl.trans_le hlu
  have hprod_low : l ≤ ∏ j : Fin k, x.ofLp j ^ a j := by
    calc l = l ^ (∑ j : Fin k, a j) := by rw [hsum, Real.rpow_one]
      _ = ∏ j : Fin k, l ^ a j := Real.rpow_sum_of_pos hl a Finset.univ
      _ ≤ ∏ j : Fin k, x.ofLp j ^ a j :=
        Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg hl.le (a j))
          (fun j _ ↦ Real.rpow_le_rpow hl.le (hx j).1 (ha j))
  have hprod_upp : ∏ j : Fin k, x.ofLp j ^ a j ≤ u := by
    calc ∏ j : Fin k, x.ofLp j ^ a j
        ≤ ∏ j : Fin k, u ^ a j :=
          Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (hl.le.trans (hx j).1) (a j))
            (fun j _ ↦ Real.rpow_le_rpow (hl.le.trans (hx j).1) (hx j).2 (ha j))
      _ = u ^ (∑ j : Fin k, a j) := (Real.rpow_sum_of_pos hu a Finset.univ).symm
      _ = u := by rw [hsum, Real.rpow_one]
  rw [cobbDouglasProfit_apply, NonsmoothOptimization.cobbDouglasFun_def]
  exact ⟨mul_pos ha₀ hl, mul_le_mul_of_nonneg_left hprod_low ha₀.le,
    mul_le_mul_of_nonneg_left hprod_upp ha₀.le⟩

/-- Quasiconvexity of the cost-to-profit ratio on `posBoxSet k l u`. -/
theorem quasiconvexOn_costToProfit_on_posBoxSet {l u a₀ c₀ : ℝ}
    {c : EuclideanSpace ℝ (Fin k)} {a : Fin k → ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (ha₀ : 0 < a₀) (ha : ∀ j : Fin k, 0 ≤ a j)
    (hsum : ∑ j : Fin k, a j = 1) (hc : ∀ j : Fin k, 0 ≤ c.ofLp j) (hc₀ : 0 ≤ c₀) :
    QuasiconvexOn ℝ (posBoxSet k l u)
      (fractionalRatio (affineCostObj c c₀) (cobbDouglasProfit a₀ a)) := by
  rw [fractionalRatio_def]
  exact NonsmoothOptimization.quasiconvexOn_div_of_convexOn_concaveOn
    ((convexOn_affineCostObj c c₀).subset (subset_univ _) (convex_posBoxSet k l u))
    (fun _ hx ↦ affineCostObj_nonneg_on_posBoxSet hl.le hc hc₀ hx)
    (concaveOn_cobbDouglasProfit hl.le ha₀.le ha hsum)
    fun _ hx ↦ (cobbDouglasProfit_bounds_on_posBoxSet hl hlu ha₀ ha hsum hx).1.trans_le
      (cobbDouglasProfit_bounds_on_posBoxSet hl hlu ha₀ ha hsum hx).2.1
/-- Quasiconvexity and attainment of a global minimizer of the cost-to-profit ratio on any nonempty
closed convex subset $K \subseteq \mathrm{posBoxSet}(k, l, u)$. -/
theorem exists_isMinOn_costToProfit {l u a₀ c₀ : ℝ}
    {c : EuclideanSpace ℝ (Fin k)} {a : Fin k → ℝ} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hl : 0 < l) (hlu : l ≤ u) (ha₀ : 0 < a₀) (ha : ∀ j : Fin k, 0 ≤ a j)
    (hsum : ∑ j : Fin k, a j = 1) (hc : ∀ j : Fin k, 0 ≤ c.ofLp j) (hc₀ : 0 ≤ c₀)
    (hK_sub : K ⊆ posBoxSet k l u) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) :
    QuasiconvexOn ℝ K (fractionalRatio (affineCostObj c c₀) (cobbDouglasProfit a₀ a)) ∧
      ∃ xStar ∈ K,
        IsMinOn (fractionalRatio (affineCostObj c c₀) (cobbDouglasProfit a₀ a)) K xStar := by
  have hqc_box := quasiconvexOn_costToProfit_on_posBoxSet hl hlu ha₀ ha hsum hc hc₀
  have hqc_K := ((NonsmoothOptimization.isStronglyQuasiconvexOn_zero_iff.mpr hqc_box).mono_set
    hK_sub hK_conv).quasiconvexOn le_rfl
  have hK_compact := Metric.isCompact_of_isClosed_isBounded hK_closed
    ((isBounded_posBoxSet k l u).subset hK_sub)
  have hcont : ContinuousOn (fractionalRatio (affineCostObj c c₀) (cobbDouglasProfit a₀ a)) K :=
    (continuousOn_fractionalRatio (continuous_affineCostObj c c₀).continuousOn
      (continuousOn_cobbDouglasProfit a₀ hl.le ha) fun _ hx ↦
        ((cobbDouglasProfit_bounds_on_posBoxSet hl hlu ha₀ ha hsum hx).1.trans_le
          (cobbDouglasProfit_bounds_on_posBoxSet hl hlu ha₀ ha hsum hx).2.1).ne').mono hK_sub
  exact ⟨hqc_K, hK_compact.exists_isMinOn hK_ne hcont⟩

private lemma isClosed_halfSpace (a : EuclideanSpace ℝ (Fin k)) (β : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin k) | ⟪a, x⟫_ℝ ≤ β} :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

private lemma convex_halfSpace (a : EuclideanSpace ℝ (Fin k)) (β : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin k) | ⟪a, x⟫_ℝ ≤ β} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
  calc u * ⟪a, x⟫_ℝ + v * ⟪a, y⟫_ℝ ≤ u * β + v * β :=
        add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = (u + v) * β := by ring
    _ = β := by rw [huv, one_mul]

/-- Indexed family of $2p$ funding-level half-spaces: $\{x \mid \langle -b_i, x \rangle \le
-\underline{q}_i\}$ ($i < p$) and $\{x \mid \langle b_{i - p}, x \rangle \le \overline{q}_{i - p}\}$
($p \le i < 2p$). -/
def fundingHalfSpace (b : Fin p → EuclideanSpace ℝ (Fin k)) (qLower qUpper : Fin p → ℝ)
    (i : Fin (2 * p)) : Set (EuclideanSpace ℝ (Fin k)) :=
  if h : (i : ℕ) < p then {x | ⟪-b ⟨i, h⟩, x⟫_ℝ ≤ -qLower ⟨i, h⟩}
  else {x | ⟪b ⟨(i : ℕ) - p, by omega⟩, x⟫_ℝ ≤ qUpper ⟨(i : ℕ) - p, by omega⟩}
theorem fundingHalfSpace_def (b : Fin p → EuclideanSpace ℝ (Fin k)) (qLower qUpper : Fin p → ℝ)
    (i : Fin (2 * p)) :
    fundingHalfSpace b qLower qUpper i =
      if h : (i : ℕ) < p then {x | ⟪-b ⟨i, h⟩, x⟫_ℝ ≤ -qLower ⟨i, h⟩}
      else {x | ⟪b ⟨(i : ℕ) - p, by omega⟩, x⟫_ℝ ≤ qUpper ⟨(i : ℕ) - p, by omega⟩} := rfl
/-- Every `fundingHalfSpace` is closed. -/
theorem isClosed_fundingHalfSpace (b : Fin p → EuclideanSpace ℝ (Fin k))
    (qLower qUpper : Fin p → ℝ) (i : Fin (2 * p)) :
    IsClosed (fundingHalfSpace b qLower qUpper i) := by
  rw [fundingHalfSpace_def]; split_ifs <;> exact isClosed_halfSpace _ _
/-- Every `fundingHalfSpace` is convex. -/
theorem convex_fundingHalfSpace (b : Fin p → EuclideanSpace ℝ (Fin k))
    (qLower qUpper : Fin p → ℝ) (i : Fin (2 * p)) :
    Convex ℝ (fundingHalfSpace b qLower qUpper i) := by
  rw [fundingHalfSpace_def]; split_ifs <;> exact convex_halfSpace _ _
/-- Intersection of the $2p$ half-spaces `fundingHalfSpace b qLower qUpper` coincides with the
two-sided funding constraints $\underline{q}_l \le \langle b_l, x \rangle \le \overline{q}_l$. -/
theorem mem_iInter_fundingHalfSpace_iff (b : Fin p → EuclideanSpace ℝ (Fin k))
    (qLower qUpper : Fin p → ℝ) {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ (⋂ i : Fin (2 * p), fundingHalfSpace b qLower qUpper i) ↔
      ∀ l : Fin p, qLower l ≤ ⟪b l, x⟫_ℝ ∧ ⟪b l, x⟫_ℝ ≤ qUpper l := by
  rw [Set.mem_iInter]; refine ⟨fun hx l ↦ ?_, fun hx i ↦ ?_⟩
  · have hlow := hx ⟨l.1, by omega⟩
    have hupp := hx ⟨p + l.1, by omega⟩
    simp only [fundingHalfSpace_def, l.2, ↓reduceDIte, mem_ofPred_eq, inner_neg_left,
      neg_le_neg_iff] at hlow
    have hnot : ¬ (p + l.1 < p) := by omega
    have hsub : p + l.1 - p = l.1 := by omega
    simp only [fundingHalfSpace_def, hnot, ↓reduceDIte, mem_ofPred_eq, hsub, Fin.eta] at hupp
    exact ⟨hlow, hupp⟩
  · rw [fundingHalfSpace_def]; split_ifs with h
    · simp only [mem_ofPred_eq, inner_neg_left, neg_le_neg_iff]; exact (hx ⟨i, h⟩).1
    · simp only [mem_ofPred_eq]; exact (hx ⟨(i : ℕ) - p, by omega⟩).2

/-- Cyclic metric-projection operator
$P_{\mathrm{posBoxSet}(k, l, u)} \circ (P_{C_0} \circ \dots \circ P_{C_{q-1}})$. -/
noncomputable def cyclicBoxProj (k : ℕ) (l u : ℝ) (C : Fin q → Set (EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
  metricProj (posBoxSet k l u) ∘
    (List.ofFn (fun i : Fin q ↦ metricProj (C i))).foldr Function.comp id
theorem cyclicBoxProj_def (k : ℕ) (l u : ℝ) (C : Fin q → Set (EuclideanSpace ℝ (Fin k))) :
    cyclicBoxProj k l u C = metricProj (posBoxSet k l u) ∘
      (List.ofFn (fun i : Fin q ↦ metricProj (C i))).foldr Function.comp id := rfl
/-- Simultaneous averaged metric-projection operator
$P_{\mathrm{posBoxSet}(k, l, u)} \circ \bigl(\frac{1}{q} \sum_{i=0}^{q-1} P_{C_i}\bigr)$. -/
noncomputable def simultaneousBoxProj (k : ℕ) (l u : ℝ)
    (C : Fin q → Set (EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
  metricProj (posBoxSet k l u) ∘
    fun x ↦ ∑ i : Fin q, ((1 : ℝ) / (q : ℝ)) • metricProj (C i) x
theorem simultaneousBoxProj_def (k : ℕ) (l u : ℝ) (C : Fin q → Set (EuclideanSpace ℝ (Fin k))) :
    simultaneousBoxProj k l u C = metricProj (posBoxSet k l u) ∘
      fun x ↦ ∑ i : Fin q, ((1 : ℝ) / (q : ℝ)) • metricProj (C i) x := rfl

private lemma metricProj_posBoxSet_comp_lip_and_range {l u : ℝ} {M : Set (EuclideanSpace ℝ (Fin k))}
    {S : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hfeas : (posBoxSet k l u ∩ M).Nonempty) (hS_lip : LipschitzWith 1 S) :
    LipschitzWith 1 (metricProj (posBoxSet k l u) ∘ S) ∧
      MonotoneOperator.IsDemiclosedAtZero (metricProj (posBoxSet k l u) ∘ S) ∧
      Set.range (metricProj (posBoxSet k l u) ∘ S) ⊆ posBoxSet k l u := by
  have hlip : LipschitzWith 1 (metricProj (posBoxSet k l u) ∘ S) := by
    simpa using (lipschitzWith_one_metricProj (posBoxSet k l u)).comp hS_lip
  refine ⟨hlip, hlip.isDemiclosedAtZero, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact metricProj_mem (hfeas.mono inter_subset_left)
    (isClosed_posBoxSet k l u) (convex_posBoxSet k l u) (S x)

private lemma metricProj_posBoxSet_comp_sqne_and_fixedPoints {l u ρS : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin k))} {S : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hfeas : (posBoxSet k l u ∩ M).Nonempty) (hρS : 0 < ρS)
    (hS_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρS S)
    (hS_fix : Function.fixedPoints S = M) :
    MonotoneOperator.IsStronglyQuasiNonexpansive (ρS * 1 / (ρS + 1))
        (metricProj (posBoxSet k l u) ∘ S) ∧
      Function.fixedPoints (metricProj (posBoxSet k l u) ∘ S) = posBoxSet k l u ∩ M := by
  have hB_fix := MonotoneOperator.fixedPoints_metricProj_eq
    (hfeas.mono inter_subset_left) (isClosed_posBoxSet k l u) (convex_posBoxSet k l u)
  have hinter_SB : (Function.fixedPoints S ∩
      Function.fixedPoints (metricProj (posBoxSet k l u))).Nonempty := by
    rw [hS_fix, hB_fix, inter_comm]; exact hfeas
  have hPB := MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj (posBoxSet k l u)
  refine ⟨hPB.comp hS_sqne hρS zero_lt_one hinter_SB, ?_⟩
  rw [MonotoneOperator.fixedPoints_comp_of_isStronglyQuasiNonexpansive
    hS_sqne hPB hρS zero_lt_one hinter_SB, hS_fix, hB_fix, inter_comm]

/-- Whenever each $C_i$ is closed and convex and
$\mathrm{posBoxSet}(k, l, u) \cap \bigcap_i C_i \ne \emptyset$, `cyclicBoxProj k l u C` is SQNE with
strictly positive modulus, $1$-Lipschitz, demiclosed at zero, maps into `posBoxSet k l u`, and has
fixed-point set $\mathrm{posBoxSet}(k, l, u) \cap \bigcap_i C_i$. -/
theorem cyclicBoxProj_properties {l u : ℝ} {C : Fin q → Set (EuclideanSpace ℝ (Fin k))}
    (hC_closed : ∀ i : Fin q, IsClosed (C i)) (hC_conv : ∀ i : Fin q, Convex ℝ (C i))
    (hfeas : (posBoxSet k l u ∩ ⋂ i : Fin q, C i).Nonempty) :
    (∃ ρ > 0, MonotoneOperator.IsStronglyQuasiNonexpansive ρ (cyclicBoxProj k l u C)) ∧
      LipschitzWith 1 (cyclicBoxProj k l u C) ∧
      MonotoneOperator.IsDemiclosedAtZero (cyclicBoxProj k l u C) ∧
      Set.range (cyclicBoxProj k l u C) ⊆ posBoxSet k l u ∧
      Function.fixedPoints (cyclicBoxProj k l u C) = posBoxSet k l u ∩ ⋂ i : Fin q, C i := by
  let L := List.ofFn (fun i : Fin q ↦ metricProj (C i))
  have hC_ne : ∀ i : Fin q, (C i).Nonempty :=
    fun i ↦ (hfeas.mono inter_subset_right).mono (Set.iInter_subset C i)
  have hS_lip : LipschitzWith 1 (L.foldr Function.comp id) :=
    MonotoneOperator.lipschitzWith_one_foldr_comp fun T hT ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT; exact lipschitzWith_one_metricProj (C i)
  obtain ⟨hT_lip, hT_demi, hT_ran⟩ := metricProj_posBoxSet_comp_lip_and_range hfeas hS_lip
  cases q with
  | zero =>
    have hT_eq : cyclicBoxProj k l u C = metricProj (posBoxSet k l u) := by
      ext x; simp [cyclicBoxProj_def]
    refine ⟨⟨1, zero_lt_one,
        hT_eq ▸ MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj _⟩,
      hT_lip, hT_demi, hT_ran, ?_⟩
    rw [hT_eq, MonotoneOperator.fixedPoints_metricProj_eq (hfeas.mono inter_subset_left)
      (isClosed_posBoxSet k l u) (convex_posBoxSet k l u), Set.iInter_of_empty, inter_univ]
  | succ q' =>
    have hL_ne : L ≠ [] := List.ne_nil_of_length_eq_add_one (List.length_ofFn (n := q' + 1))
    have hL_inter : (⋂ T ∈ L, Function.fixedPoints T) = ⋂ i : Fin (q' + 1), C i := by
      ext x; simp only [L, Set.mem_iInter, List.mem_ofFn]; refine ⟨fun hx i ↦ ?_, ?_⟩
      · simpa [MonotoneOperator.fixedPoints_metricProj_eq (hC_ne i) (hC_closed i) (hC_conv i)]
          using hx (metricProj (C i)) ⟨i, rfl⟩
      · rintro hx _ ⟨i, rfl⟩
        simpa [MonotoneOperator.fixedPoints_metricProj_eq (hC_ne i) (hC_closed i) (hC_conv i)]
          using hx i
    have hL_sqne : ∀ T ∈ L, ∃ ρ > 0, MonotoneOperator.IsStronglyQuasiNonexpansive ρ T := by
      intro T hT; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
      exact ⟨1, zero_lt_one, MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj (C i)⟩
    have hS_fix_ne := hL_inter.symm ▸ hfeas.mono inter_subset_right
    have hS_fix := (MonotoneOperator.fixedPoints_foldr_comp_of_isStronglyQuasiNonexpansive
      hL_ne hL_sqne hS_fix_ne).trans hL_inter
    obtain ⟨ρS, hρS_pos, hS_sqne⟩ :=
      MonotoneOperator.exists_pos_isStronglyQuasiNonexpansive_foldr_comp hL_ne hL_sqne hS_fix_ne
    obtain ⟨hcomp_sqne, hcomp_fix⟩ :=
      metricProj_posBoxSet_comp_sqne_and_fixedPoints hfeas hρS_pos hS_sqne hS_fix
    exact ⟨⟨ρS * 1 / (ρS + 1), by positivity, hcomp_sqne⟩, hT_lip, hT_demi, hT_ran, hcomp_fix⟩

/-- When $q > 0$, each $C_i$ is closed and convex, and
$\mathrm{posBoxSet}(k, l, u) \cap \bigcap_i C_i \ne \emptyset$, `simultaneousBoxProj k l u C` is
$(1 / 2)$-SQNE, $1$-Lipschitz, demiclosed at zero, maps into `posBoxSet k l u`, and has fixed-point
set $\mathrm{posBoxSet}(k, l, u) \cap \bigcap_i C_i$. -/
theorem simultaneousBoxProj_properties (hq : 0 < q) {l u : ℝ}
    {C : Fin q → Set (EuclideanSpace ℝ (Fin k))}
    (hC_closed : ∀ i : Fin q, IsClosed (C i)) (hC_conv : ∀ i : Fin q, Convex ℝ (C i))
    (hfeas : (posBoxSet k l u ∩ ⋂ i : Fin q, C i).Nonempty) :
    MonotoneOperator.IsStronglyQuasiNonexpansive (1 / 2) (simultaneousBoxProj k l u C) ∧
      (∃ ρ > 0, MonotoneOperator.IsStronglyQuasiNonexpansive ρ (simultaneousBoxProj k l u C)) ∧
      LipschitzWith 1 (simultaneousBoxProj k l u C) ∧
      MonotoneOperator.IsDemiclosedAtZero (simultaneousBoxProj k l u C) ∧
      Set.range (simultaneousBoxProj k l u C) ⊆ posBoxSet k l u ∧
      Function.fixedPoints (simultaneousBoxProj k l u C) =
        posBoxSet k l u ∩ ⋂ i : Fin q, C i := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let ω : Fin q → ℝ := fun _ ↦ (1 : ℝ) / (q : ℝ)
  let S := fun x ↦ ∑ i : Fin q, ω i • metricProj (C i) x
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hω_pos : ∀ i : Fin q, 0 < ω i := fun _ ↦ div_pos zero_lt_one hq_pos
  have hω_sum : ∑ i : Fin q, ω i = 1 := by
    simp only [ω, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hq_pos.ne'
  have hS_lip : LipschitzWith 1 S :=
    MonotoneOperator.lipschitzWith_one_univ_sum_smul (fun i ↦ (hω_pos i).le) hω_sum
      fun i ↦ lipschitzWith_one_metricProj (C i)
  obtain ⟨hT_lip, hT_demi, hT_ran⟩ := metricProj_posBoxSet_comp_lip_and_range hfeas hS_lip
  have hC_inter_eq : (⋂ i : Fin q, Function.fixedPoints (metricProj (C i))) = ⋂ i : Fin q, C i :=
    Set.iInter_congr fun i ↦ MonotoneOperator.fixedPoints_metricProj_eq
      ((hfeas.mono inter_subset_right).mono (Set.iInter_subset C i)) (hC_closed i) (hC_conv i)
  have hC_fix_ne := hC_inter_eq.symm ▸ hfeas.mono inter_subset_right
  have hS_fix : Function.fixedPoints S = ⋂ i : Fin q, C i :=
    (MonotoneOperator.fixedPoints_sum_smul_of_isStronglyQuasiNonexpansive (ρ := fun _ ↦ 1)
      hω_pos hω_sum (fun _ ↦ zero_lt_one)
      (fun i ↦ MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj (C i))
      hC_fix_ne).trans hC_inter_eq
  have hS_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive 1 S := by
    simpa using MonotoneOperator.isStronglyQuasiNonexpansive_sum_smul (ρ := fun _ ↦ 1)
      hω_pos hω_sum (fun _ ↦ zero_lt_one)
      (fun i ↦ MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj (C i)) hC_fix_ne
  obtain ⟨hcomp_sqne, hcomp_fix⟩ :=
    metricProj_posBoxSet_comp_sqne_and_fixedPoints hfeas zero_lt_one hS_sqne hS_fix
  norm_num at hcomp_sqne
  exact ⟨hcomp_sqne, ⟨1 / 2, by norm_num, hcomp_sqne⟩, hT_lip, hT_demi, hT_ran, hcomp_fix⟩

end CobbDouglasModel

/-! ### 3. Sum-of-Ratios Index-Padding Equivalences -/

section SumOfRatiosPadding

section NumeratorPadding
variable {H : Type*} {m q : ℕ}

/-- Zero-padding of $m$ numerators `f : Fin m → H → ℝ` to `Fin q → H → ℝ` by `0` for $i \ge m$. -/
def padZeroNumerators (f : Fin m → H → ℝ) (i : Fin q) (x : H) : ℝ :=
  if h : (i : ℕ) < m then f ⟨i, h⟩ x else 0
theorem padZeroNumerators_def (f : Fin m → H → ℝ) (i : Fin q) (x : H) :
    padZeroNumerators f i x = if h : (i : ℕ) < m then f ⟨i, h⟩ x else 0 := rfl
@[simp, grind =] theorem padZeroNumerators_of_lt (f : Fin m → H → ℝ) {i : Fin q}
    (h : (i : ℕ) < m) (x : H) : padZeroNumerators f i x = f ⟨i, h⟩ x := by
  simp [padZeroNumerators_def, h]
@[simp, grind =] theorem padZeroNumerators_of_le (f : Fin m → H → ℝ) {i : Fin q}
    (h : m ≤ (i : ℕ)) (x : H) : padZeroNumerators f i x = 0 := by
  simp [padZeroNumerators_def, not_lt.mpr h]
@[simp, grind =] theorem padZeroNumerators_castLE (hmq : m ≤ q) (f : Fin m → H → ℝ) (j : Fin m) :
    padZeroNumerators f (Fin.castLE hmq j) = f j := by ext x; simp [j.2]

/-- Unit-padding of $m$ denominators `g : Fin m → H → ℝ` to `Fin q → H → ℝ` by `1` for $i \ge m$. -/
def padUnitDenominators (g : Fin m → H → ℝ) (i : Fin q) (x : H) : ℝ :=
  if h : (i : ℕ) < m then g ⟨i, h⟩ x else 1
theorem padUnitDenominators_def (g : Fin m → H → ℝ) (i : Fin q) (x : H) :
    padUnitDenominators g i x = if h : (i : ℕ) < m then g ⟨i, h⟩ x else 1 := rfl
@[simp, grind =] theorem padUnitDenominators_of_lt (g : Fin m → H → ℝ) {i : Fin q}
    (h : (i : ℕ) < m) (x : H) : padUnitDenominators g i x = g ⟨i, h⟩ x := by
  simp [padUnitDenominators_def, h]
@[simp, grind =] theorem padUnitDenominators_of_le (g : Fin m → H → ℝ) {i : Fin q}
    (h : m ≤ (i : ℕ)) (x : H) : padUnitDenominators g i x = 1 := by
  simp [padUnitDenominators_def, not_lt.mpr h]
@[simp, grind =] theorem padUnitDenominators_castLE (hmq : m ≤ q) (g : Fin m → H → ℝ) (j : Fin m) :
    padUnitDenominators g (Fin.castLE hmq j) = g j := by ext x; simp [j.2]

/-- When $m \le q$, padding $(f, g)$ by $(0, 1)$ on $i \ge m$ preserves `sumOfRatiosObj`. -/
@[simp] theorem sumOfRatiosObj_padZeroNumerators (hmq : m ≤ q) (f g : Fin m → H → ℝ) :
    sumOfRatiosObj (padZeroNumerators (q := q) f) (padUnitDenominators (q := q) g) =
      sumOfRatiosObj f g := by
  ext x; simp only [sumOfRatiosObj_apply]
  have hrhs : (∑ j : Fin m, fractionalRatio (f j) (g j) x) =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hmq),
        fractionalRatio (padZeroNumerators (q := q) f i) (padUnitDenominators (q := q) g i) x := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hrhs]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  have hge : m ≤ (i : ℕ) := by
    by_contra hlt; push Not at hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩)
  simp [padZeroNumerators_of_le f hge, padUnitDenominators_of_le g hge]

/-- When $m \le q$, zero/unit padding preserves the minimizer set over `commonFixedPoints T`. -/
theorem sumOfRatiosSolSet_padZeroNumerators (hmq : m ≤ q)
    (T : Fin q → H → H) (f g : Fin m → H → ℝ) :
    sumOfRatiosSolSet T (padZeroNumerators f) (padUnitDenominators g) =
      {xStar ∈ commonFixedPoints T | IsMinOn (sumOfRatiosObj f g) (commonFixedPoints T) xStar} := by
  rw [sumOfRatiosSolSet_def, sumOfRatiosObj_padZeroNumerators hmq]
/-- When $m \le q$, zero/unit padding preserves the optimal value over `commonFixedPoints T`. -/
theorem sumOfRatiosOptVal_padZeroNumerators (hmq : m ≤ q)
    (T : Fin q → H → H) (f g : Fin m → H → ℝ) :
    sumOfRatiosOptVal T (padZeroNumerators f) (padUnitDenominators g) =
      sInf (sumOfRatiosObj f g '' commonFixedPoints T) := by
  rw [sumOfRatiosOptVal_def, sumOfRatiosObj_padZeroNumerators hmq]
/-- `padZeroNumerators` preserves nonnegativity at every point $x \in H$. -/
theorem padZeroNumerators_nonneg {f : Fin m → H → ℝ} {x : H}
    (hf : ∀ j : Fin m, 0 ≤ f j x) (i : Fin q) : 0 ≤ padZeroNumerators f i x := by
  rw [padZeroNumerators_def]; split_ifs with h
  · exact hf ⟨i, h⟩
  · exact le_rfl
/-- `padUnitDenominators` preserves uniform bounds via $\min(N, 1) \le g'_i(x) \le \max(M, 1)$. -/
theorem padUnitDenominators_bounds {g : Fin m → H → ℝ} {N M : ℝ} {x : H}
    (hlow : ∀ j : Fin m, N ≤ g j x) (hupp : ∀ j : Fin m, g j x ≤ M) (i : Fin q) :
    min N 1 ≤ padUnitDenominators g i x ∧ padUnitDenominators g i x ≤ max M 1 := by
  rw [padUnitDenominators_def]; split_ifs with h
  · exact ⟨(min_le_left N 1).trans (hlow ⟨i, h⟩), (hupp ⟨i, h⟩).trans (le_max_left M 1)⟩
  · exact ⟨min_le_right N 1, le_max_right M 1⟩

end NumeratorPadding

section NumeratorPaddingConvex
variable {H : Type*} [AddCommMonoid H] [Module ℝ H] {m q : ℕ}

/-- `padZeroNumerators` preserves `ConvexOn ℝ s` on any convex set $s \subseteq H$. -/
theorem convexOn_padZeroNumerators {s : Set H} (hs : Convex ℝ s)
    {f : Fin m → H → ℝ} (hf : ∀ j : Fin m, ConvexOn ℝ s (f j)) (i : Fin q) :
    ConvexOn ℝ s (padZeroNumerators f i) := by
  by_cases h : (i : ℕ) < m
  · convert hf ⟨i, h⟩ using 1; ext x; exact padZeroNumerators_of_lt f h x
  · convert convexOn_const (0 : ℝ) hs using 1; ext x
    exact padZeroNumerators_of_le f (not_lt.mp h) x
/-- `padUnitDenominators` preserves `ConcaveOn ℝ s` on any convex set $s \subseteq H$. -/
theorem concaveOn_padUnitDenominators {s : Set H} (hs : Convex ℝ s)
    {g : Fin m → H → ℝ} (hg : ∀ j : Fin m, ConcaveOn ℝ s (g j)) (i : Fin q) :
    ConcaveOn ℝ s (padUnitDenominators g i) := by
  by_cases h : (i : ℕ) < m
  · convert hg ⟨i, h⟩ using 1; ext x; exact padUnitDenominators_of_lt g h x
  · convert concaveOn_const (1 : ℝ) hs using 1; ext x
    exact padUnitDenominators_of_le g (not_lt.mp h) x

end NumeratorPaddingConvex

section OperatorPadding
variable {H : Type*} {q m : ℕ}

/-- Identity-padding of `T : Fin q → H → H` to `Fin m → H → H` by `id` for $i \ge q$. -/
def padIdOperators (T : Fin q → H → H) (i : Fin m) : H → H :=
  if h : (i : ℕ) < q then T ⟨i, h⟩ else id
theorem padIdOperators_def (T : Fin q → H → H) (i : Fin m) :
    padIdOperators T i = if h : (i : ℕ) < q then T ⟨i, h⟩ else id := rfl
@[simp, grind =] theorem padIdOperators_of_lt (T : Fin q → H → H) {i : Fin m} (h : (i : ℕ) < q) :
    padIdOperators T i = T ⟨i, h⟩ := by simp [padIdOperators_def, h]
@[simp, grind =] theorem padIdOperators_of_le (T : Fin q → H → H) {i : Fin m} (h : q ≤ (i : ℕ)) :
    padIdOperators T i = id := by simp [padIdOperators_def, not_lt.mpr h]
theorem padIdOperators_castLE (hqm : q ≤ m) (T : Fin q → H → H) (j : Fin q) :
    padIdOperators T (Fin.castLE hqm j) = T j := by simp [j.2]

/-- `padIdOperators` preserves firm nonexpansiveness of every component operator. -/
theorem isFirmlyNonexpansive_padIdOperators [SeminormedAddCommGroup H]
    {T : Fin q → H → H} (hT : ∀ j : Fin q, IsFirmlyNonexpansive (T j)) (i : Fin m) :
    IsFirmlyNonexpansive (padIdOperators T i) := by
  by_cases h : (i : ℕ) < q
  · rw [padIdOperators_of_lt T h]; exact hT ⟨i, h⟩
  · rw [padIdOperators_of_le T (not_lt.mp h), isFirmlyNonexpansive_iff]; intro x y; simp
/-- When $q \le m$, identity-padding preserves `commonFixedPoints` identically. -/
@[simp] theorem commonFixedPoints_padIdOperators (hqm : q ≤ m) (T : Fin q → H → H) :
    commonFixedPoints (padIdOperators (m := m) T) = commonFixedPoints T := by
  ext x; simp only [mem_commonFixedPoints_iff, Function.mem_fixedPoints]
  refine ⟨fun hx j ↦ ?_, fun hx i ↦ ?_⟩
  · simpa [padIdOperators_castLE hqm T j] using hx (Fin.castLE hqm j)
  · by_cases h : (i : ℕ) < q
    · rw [padIdOperators_of_lt T h]; exact hx ⟨i, h⟩
    · rw [padIdOperators_of_le T (not_lt.mp h)]; rfl
/-- When $q \le m$, identity-padding preserves the solution set over `commonFixedPoints T`. -/
theorem sumOfRatiosSolSet_padIdOperators (hqm : q ≤ m)
    (T : Fin q → H → H) (f g : Fin m → H → ℝ) :
    sumOfRatiosSolSet (padIdOperators (m := m) T) f g =
      {xStar ∈ commonFixedPoints T | IsMinOn (sumOfRatiosObj f g) (commonFixedPoints T) xStar} := by
  rw [sumOfRatiosSolSet_def, commonFixedPoints_padIdOperators hqm]
/-- When $q \le m$, identity-padding preserves the optimal value over `commonFixedPoints T`. -/
theorem sumOfRatiosOptVal_padIdOperators (hqm : q ≤ m)
    (T : Fin q → H → H) (f g : Fin m → H → ℝ) :
    sumOfRatiosOptVal (padIdOperators (m := m) T) f g =
      sInf (sumOfRatiosObj f g '' commonFixedPoints T) := by
  rw [sumOfRatiosOptVal_def, commonFixedPoints_padIdOperators hqm]

end OperatorPadding
end SumOfRatiosPadding

end Papers.arxiv_2509_01151
