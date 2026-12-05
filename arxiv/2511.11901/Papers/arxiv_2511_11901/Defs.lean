module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.BlaschkeRolling
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.SpaceForm.LambdaBall
public import PaperLib.Geometry.Sphere.VoronoiComparison


import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Core $\lambda$-Convexity Definitions, Blaschke Rolling, Mean Width, and Similitudes

Core Euclidean $\lambda$-convexity carriers and invariance lemmas for K. Drach and K. Tatarko,
*A solution to Bezdek's conjecture* (`BezdekConjecture.tex`,
Sections 1 and 2) on `ConvexBody (EuclideanSpace ℝ (Fin n))`.

## Main declarations

- `IsLambdaConvexBody`, `IsLambdaPolytope`, `IsLambdaLens`, `IsLambdaSpindle`, `lensBody`,
  `spindleBody`, `inradius`, `circumradius`, `meanWidth`, `lensSupportProfile`.
- `IsLambdaConvexBody.isGloballyLambdaConvex`, `IsLambdaConvexBody.eq_sInter_closedBalls`,
  `meanWidth_eq_average_width`, `intrinsicVolume_one_eq_integral`,
  `intrinsicVolume_one_eq_meanWidth`, translation/orthogonal/positive-scaling invariances.
- `spindleBody_finTwo_witness`, `not_isLambdaConvexBody_closedBall_two`.

## Source correspondence

Source paper: `BezdekConjecture.tex` (Section 1,
`\label{background}`, `\label{Eq:MeanWidth}`).

-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section WithDim

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-! ### Section 1: Core Definitions -/

/-- A *$\lambda$-convex body*: a convex body in $\mathbb{R}^n$ with nonempty interior that is
locally $\lambda$-convex. -/
@[expose] def IsLambdaConvexBody (lam : ℝ) (K : ConvexBody E) : Prop :=
  (interior (K : Set E)).Nonempty ∧ Convex.IsLocallyLambdaConvex lam (K : Set E)
/-- Definitional unfolding of `IsLambdaConvexBody`. -/
theorem isLambdaConvexBody_def (lam : ℝ) (K : ConvexBody E) : IsLambdaConvexBody lam K =
    ((interior (K : Set E)).Nonempty ∧ Convex.IsLocallyLambdaConvex lam (K : Set E)) := by rfl
/-- Characterization of `IsLambdaConvexBody`. -/
@[simp, grind =] theorem isLambdaConvexBody_iff {lam : ℝ} {K : ConvexBody E} :
    IsLambdaConvexBody lam K ↔
      (interior (K : Set E)).Nonempty ∧ Convex.IsLocallyLambdaConvex lam (K : Set E) := Iff.rfl

/-- A *$\lambda$-convex polytope*: a $\lambda$-convex body given as a nonempty finite intersection
of closed balls of radius $1 / \lambda$. -/
@[expose] def IsLambdaPolytope (lam : ℝ) (K : ConvexBody E) : Prop :=
  IsLambdaConvexBody lam K ∧ ∃ S : Finset E, S.Nonempty ∧
    (K : Set E) = ⋂ z ∈ S, Metric.closedBall z (1 / lam)
/-- Definitional unfolding of `IsLambdaPolytope`. -/
theorem isLambdaPolytope_def (lam : ℝ) (K : ConvexBody E) :
    IsLambdaPolytope lam K = (IsLambdaConvexBody lam K ∧ ∃ S : Finset E, S.Nonempty ∧
      (K : Set E) = ⋂ z ∈ S, Metric.closedBall z (1 / lam)) := by rfl
/-- Characterization of `IsLambdaPolytope`. -/
@[simp, grind =] theorem isLambdaPolytope_iff {lam : ℝ} {K : ConvexBody E} :
    IsLambdaPolytope lam K ↔ IsLambdaConvexBody lam K ∧ ∃ S : Finset E, S.Nonempty ∧
      (K : Set E) = ⋂ z ∈ S, Metric.closedBall z (1 / lam) := Iff.rfl

/-- A *$\lambda$-convex lens*: a $\lambda$-convex body equal to the intersection of two closed
balls of radius $1 / \lambda$. -/
@[expose] def IsLambdaLens (lam : ℝ) (L : ConvexBody E) : Prop :=
  IsLambdaConvexBody lam L ∧ ∃ z₁ z₂ : E,
    (L : Set E) = Metric.closedBall z₁ (1 / lam) ∩ Metric.closedBall z₂ (1 / lam)
/-- Definitional unfolding of `IsLambdaLens`. -/
theorem isLambdaLens_def (lam : ℝ) (L : ConvexBody E) :
    IsLambdaLens lam L = (IsLambdaConvexBody lam L ∧ ∃ z₁ z₂ : E,
      (L : Set E) = Metric.closedBall z₁ (1 / lam) ∩ Metric.closedBall z₂ (1 / lam)) := by rfl
/-- Characterization of `IsLambdaLens`. -/
@[simp, grind =] theorem isLambdaLens_iff {lam : ℝ} {L : ConvexBody E} :
    IsLambdaLens lam L ↔ IsLambdaConvexBody lam L ∧ ∃ z₁ z₂ : E,
      (L : Set E) = Metric.closedBall z₁ (1 / lam) ∩ Metric.closedBall z₂ (1 / lam) := Iff.rfl

/-- A *$\lambda$-convex spindle*: a $\lambda$-convex body equal to the intersection of all closed
balls of radius $1 / \lambda$ containing two vertices at distance at most $2 / \lambda$. -/
@[expose] def IsLambdaSpindle (lam : ℝ) (S : ConvexBody E) : Prop :=
  IsLambdaConvexBody lam S ∧ ∃ p q : E, dist p q ≤ 2 / lam ∧
    (S : Set E) = ⋂₀ {B : Set E | ∃ z, B = Metric.closedBall z (1 / lam) ∧ p ∈ B ∧ q ∈ B}
/-- Definitional unfolding of `IsLambdaSpindle`. -/
theorem isLambdaSpindle_def (lam : ℝ) (S : ConvexBody E) :
    IsLambdaSpindle lam S = (IsLambdaConvexBody lam S ∧ ∃ p q : E, dist p q ≤ 2 / lam ∧
      (S : Set E) = ⋂₀ {B : Set E | ∃ z, B = Metric.closedBall z (1 / lam) ∧ p ∈ B ∧ q ∈ B}) := by
  rfl
/-- Characterization of `IsLambdaSpindle`. -/
@[simp, grind =] theorem isLambdaSpindle_iff {lam : ℝ} {S : ConvexBody E} :
    IsLambdaSpindle lam S ↔ IsLambdaConvexBody lam S ∧ ∃ p q : E, dist p q ≤ 2 / lam ∧
      (S : Set E) = ⋂₀ {B : Set E | ∃ z, B = Metric.closedBall z (1 / lam) ∧ p ∈ B ∧ q ∈ B} :=
  Iff.rfl

/-- Canonical $\lambda$-convex lens centered at `o` with unit axis `e` and inradius `r`. -/
def lensBody (lam : ℝ) (o : E) (e : S₁) (r : ℝ)
    (_hlam : 0 < lam) (hr0 : 0 < r) (hr : r ≤ 1 / lam) : ConvexBody E where
  carrier := Metric.closedBall (o + (1 / lam - r) • e.1) (1 / lam) ∩
    Metric.closedBall (o - (1 / lam - r) • e.1) (1 / lam)
  convex' := (convex_closedBall _ _).inter (convex_closedBall _ _)
  isCompact' := (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall
  nonempty' := by
    have hnrm : ‖(1 / lam - r) • e.1‖ = 1 / lam - r := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr), norm_eq_of_mem_sphere e, mul_one]
    refine ⟨o, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm,
        show o - (o + (1 / lam - r) • e.1) = -((1 / lam - r) • e.1) by abel, norm_neg, hnrm]
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm,
        show o - (o - (1 / lam - r) • e.1) = (1 / lam - r) • e.1 by abel, hnrm]; linarith
/-- Definitional unfolding of `lensBody`. -/
theorem lensBody_def (lam : ℝ) (o : E) (e : S₁) (r : ℝ)
    (hlam : 0 < lam) (hr0 : 0 < r) (hr : r ≤ 1 / lam) : (lensBody lam o e r hlam hr0 hr : Set E) =
      Metric.closedBall (o + (1 / lam - r) • e.1) (1 / lam) ∩
        Metric.closedBall (o - (1 / lam - r) • e.1) (1 / lam) := by rfl
/-- Underlying set of `lensBody`. -/
@[simp, grind =] theorem coe_lensBody (lam : ℝ) (o : E) (e : S₁) (r : ℝ)
    (hlam : 0 < lam) (hr0 : 0 < r) (hr : r ≤ 1 / lam) : (lensBody lam o e r hlam hr0 hr : Set E) =
      Metric.closedBall (o + (1 / lam - r) • e.1) (1 / lam) ∩
        Metric.closedBall (o - (1 / lam - r) • e.1) (1 / lam) := by rfl
/-- Membership criterion for `lensBody`. -/
@[simp, grind =] theorem mem_lensBody {lam : ℝ} {o : E} {e : S₁} {r : ℝ}
    {hlam : 0 < lam} {hr0 : 0 < r} {hr : r ≤ 1 / lam} {x : E} :
    x ∈ lensBody lam o e r hlam hr0 hr ↔
      dist x (o + (1 / lam - r) • e.1) ≤ 1 / lam ∧ dist x (o - (1 / lam - r) • e.1) ≤ 1 / lam :=
  Iff.rfl

/-- Canonical $\lambda$-convex spindle with vertices `p, q` (`0 < lam`, `dist p q ≤ 2 / lam`). -/
def spindleBody (lam : ℝ) (p q : E) (_hlam : 0 < lam) (hpq : dist p q ≤ 2 / lam) :
    ConvexBody E where
  carrier := ⋂₀ {B : Set E | ∃ z, B = Metric.closedBall z (1 / lam) ∧ p ∈ B ∧ q ∈ B}
  convex' := convex_sInter fun _ ⟨_, hB, _, _⟩ ↦ hB ▸ convex_closedBall _ _
  isCompact' := by
    let m : E := (1 / 2 : ℝ) • (p + q); have h2 : 2 / lam = 2 * (1 / lam) := by ring
    have hpm : dist p m ≤ 1 / lam := by
      rw [dist_eq_norm, show p - m = (1 / 2 : ℝ) • (p - q) by simp only [m]; module, norm_smul,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; linarith
    have hqm : dist q m ≤ 1 / lam := by
      rw [dist_eq_norm, show q - m = -((1 / 2 : ℝ) • (p - q)) by simp only [m]; module, norm_neg,
        norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; linarith
    exact (isCompact_closedBall m (1 / lam)).of_isClosed_subset
      (isClosed_sInter fun _ ⟨_, hB, _, _⟩ ↦ hB ▸ Metric.isClosed_closedBall)
      (sInter_subset_of_mem ⟨m, rfl, hpm, hqm⟩)
  nonempty' := ⟨p, fun _ ⟨_, _, hp, _⟩ ↦ hp⟩
/-- Definitional unfolding of `spindleBody`. -/
theorem spindleBody_def (lam : ℝ) (p q : E) (hlam : 0 < lam) (hpq : dist p q ≤ 2 / lam) :
    (spindleBody lam p q hlam hpq : Set E) =
      ⋂₀ {B : Set E | ∃ z, B = Metric.closedBall z (1 / lam) ∧ p ∈ B ∧ q ∈ B} := by rfl
/-- Underlying set of `spindleBody`. -/
@[simp, grind =] theorem coe_spindleBody (lam : ℝ) (p q : E) (hlam : 0 < lam)
    (hpq : dist p q ≤ 2 / lam) : (spindleBody lam p q hlam hpq : Set E) =
      ⋂₀ {B : Set E | ∃ z, B = Metric.closedBall z (1 / lam) ∧ p ∈ B ∧ q ∈ B} := by rfl
/-- Membership criterion for `spindleBody`. -/
@[simp, grind =] theorem mem_spindleBody {lam : ℝ} {p q : E} {hlam : 0 < lam}
    {hpq : dist p q ≤ 2 / lam} {x : E} : x ∈ spindleBody lam p q hlam hpq ↔
      ∀ z : E, dist p z ≤ 1 / lam → dist q z ≤ 1 / lam → dist x z ≤ 1 / lam := by
  change x ∈ (spindleBody lam p q hlam hpq : Set E) ↔ _; rw [coe_spindleBody, mem_sInter]
  exact ⟨fun hx z hpz hqz ↦ hx _ ⟨z, rfl, hpz, hqz⟩,
    fun hx _ ⟨z, hB, hpz, hqz⟩ ↦ by subst hB; exact hx z hpz hqz⟩

/-- The *inradius* $r(K)$ of a convex body $K \subseteq \mathbb{R}^n$. -/
def inradius (K : ConvexBody E) : ℝ := SpaceForm.inradius (K : Set E)
/-- Definitional unfolding of `inradius`. -/
theorem inradius_def (K : ConvexBody E) : inradius K = SpaceForm.inradius (K : Set E) := by rfl

/-- The *circumradius* $R(K)$ of a convex body $K \subseteq \mathbb{R}^n$. -/
def circumradius (K : ConvexBody E) : ℝ :=
  Metric.circumradius (K : Set E) (Metric.circumcenter K.nonempty K.isCompact.isBounded)
/-- Definitional unfolding of `circumradius`. -/
theorem circumradius_def (K : ConvexBody E) : circumradius K =
    Metric.circumradius (K : Set E) (Metric.circumcenter K.nonempty K.isCompact.isBounded) := by rfl

/-- The *mean width* $w(K) = \frac{2}{|S^{n-1}|} \int_{S^{n-1}} h_K(u)\, d\sigma(u)$. -/
def meanWidth (K : ConvexBody E) : ℝ :=
  (2 / ((volume : Measure E).toSphere.real Set.univ)) *
    ∫ u : S₁, K.innerSupportFun u.1 ∂(volume : Measure E).toSphere
/-- Definitional unfolding of `meanWidth`. -/
theorem meanWidth_def (K : ConvexBody E) :
    meanWidth K = (2 / ((volume : Measure E).toSphere.real Set.univ)) *
      ∫ u : S₁, K.innerSupportFun u.1 ∂(volume : Measure E).toSphere := by rfl

/-- Angular support-function profile of the $1$-convex lens of inradius $r \in (0, 1]$. -/
def lensSupportProfile (r t : ℝ) : ℝ :=
  if 1 - r ≤ Real.cos t then 1 - (1 - r) * Real.cos t
  else Real.sqrt (2 * r - r ^ 2) * Real.sin t
/-- Definitional unfolding of `lensSupportProfile`. -/
theorem lensSupportProfile_def (r t : ℝ) :
    lensSupportProfile r t = if 1 - r ≤ Real.cos t then 1 - (1 - r) * Real.cos t
      else Real.sqrt (2 * r - r ^ 2) * Real.sin t := by rfl
/-- Evaluation of `lensSupportProfile` when `1 - r ≤ cos t`. -/
theorem lensSupportProfile_of_le_cos {r t : ℝ} (h : 1 - r ≤ Real.cos t) :
    lensSupportProfile r t = 1 - (1 - r) * Real.cos t := by simp [lensSupportProfile_def, h]
/-- Evaluation of `lensSupportProfile` when `cos t < 1 - r`. -/
theorem lensSupportProfile_of_cos_lt {r t : ℝ} (h : Real.cos t < 1 - r) :
    lensSupportProfile r t = Real.sqrt (2 * r - r ^ 2) * Real.sin t := by
  simp [lensSupportProfile_def, not_le.mpr h]

/-! ### Private Euclidean Helpers -/

private lemma parallelogram_sq (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring
private lemma norm_smul_add_orth_sq {e w : E} (he : ‖e‖ = 1) (hwe : ⟪w, e⟫ = 0) (a : ℝ) :
    ‖a • e + w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm w e, hwe, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
private lemma norm_single_zero (hn : 1 ≤ n) :
    ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by rw [PiLp.norm_single, norm_one]
private lemma radius_le_of_closedBall_subset_closedBall (hn : 1 ≤ n) {o c : E} {r R : ℝ}
    (hr : 0 ≤ r) (hsub : Metric.closedBall o r ⊆ Metric.closedBall c R) : r ≤ R := by
  let e : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ); have he : ‖e‖ = 1 := norm_single_zero hn
  have h1 : dist (o + r • e) c ≤ R := hsub (by rw [Metric.mem_closedBall, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, he, mul_one])
  have h2 : dist (o - r • e) c ≤ R := hsub (by rw [Metric.mem_closedBall, dist_eq_norm,
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr, he, mul_one])
  have htri := dist_triangle (o + r • e) c (o - r • e)
  rw [dist_comm c, dist_eq_norm, show o + r • e - (o - r • e) = (2 * r) • e by module,
    norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at htri; linarith

/-! ### Section 2: Blaschke's Rolling Theorem and Ball Intersections -/

/-- **Blaschke's Rolling Theorem** on `ConvexBody`: every $\lambda$-convex body in $\mathbb{R}^n$
(`2 ≤ n`, `0 < lam`) is globally $\lambda$-convex. -/
theorem IsLambdaConvexBody.isGloballyLambdaConvex (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    Convex.IsGloballyLambdaConvex lam (K : Set E) :=
  Convex.blaschke_rolling_euclidean hn hlam K.isCompact K.convex hK.1 hK.2
/-- Every $\lambda$-convex body (`2 ≤ n`, `0 < lam`) equals the intersection of all closed balls
of radius `1 / lam` containing it. -/
theorem IsLambdaConvexBody.eq_sInter_closedBalls (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    (K : Set E) = ⋂₀ {B : Set E | ∃ z, B = Metric.closedBall z (1 / lam) ∧ (K : Set E) ⊆ B} :=
  (Convex.isGloballyLambdaConvex_iff_eq_sInter hlam K.isCompact.isClosed hK.1).mp
    (hK.isGloballyLambdaConvex hn hlam)
/-- Any convex body with nonempty interior equal to an intersection of closed balls of radius
`1 / lam` (`0 < lam`) is a $\lambda$-convex body. -/
theorem isLambdaConvexBody_of_eq_sInter_closedBalls {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK_int : (interior (K : Set E)).Nonempty) {ℱ : Set (Set E)}
    (hℱ : ∀ B ∈ ℱ, ∃ z, B = Metric.closedBall z (1 / lam)) (hK_eq : (K : Set E) = ⋂₀ ℱ) :
    IsLambdaConvexBody lam K := by
  refine ⟨hK_int, ?_⟩
  have heq : (K : Set E) =
      ⋂₀ {B : Set E | ∃ z, B = Metric.closedBall z (1 / lam) ∧ (K : Set E) ⊆ B} := by
    refine Subset.antisymm (fun x hx B ⟨_, _, hKB⟩ ↦ hKB hx) fun x hx ↦ ?_
    rw [hK_eq]; intro B hB; obtain ⟨z, rfl⟩ := hℱ B hB
    exact hx _ ⟨z, rfl, hK_eq ▸ sInter_subset_of_mem hB⟩
  exact ((Convex.isGloballyLambdaConvex_iff_eq_sInter hlam K.isCompact.isClosed hK_int).mpr
    heq).isLocallyLambdaConvex K.isCompact.isClosed
/-- Every $\lambda$-convex lens is a $\lambda$-convex polytope. -/
theorem IsLambdaLens.isLambdaPolytope {lam : ℝ} {L : ConvexBody E} (hL : IsLambdaLens lam L) :
    IsLambdaPolytope lam L := by
  classical
  rcases hL with ⟨hbody, z₁, z₂, hEq⟩
  exact ⟨hbody, {z₁, z₂}, Finset.insert_nonempty z₁ {z₂}, by rw [hEq]; ext x; simp⟩

/-- `lensBody lam o e r` is a $\lambda$-convex lens (`0 < lam`, `0 < r ≤ 1 / lam`). -/
theorem isLambdaLens_lensBody {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r) (hr : r ≤ 1 / lam)
    (o : E) (e : S₁) : IsLambdaLens lam (lensBody lam o e r hlam hr0 hr) := by
  set R : ℝ := 1 / lam; have hR : 0 < R := one_div_pos.mpr hlam
  set z₁ : E := o + (R - r) • e.1; set z₂ : E := o - (R - r) • e.1
  have hnorm : ‖(R - r) • e.1‖ = R - r := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr), norm_eq_of_mem_sphere e, mul_one]
  have hint : (interior (lensBody lam o e r hlam hr0 hr : Set E)).Nonempty := ⟨o, by
    rw [coe_lensBody, interior_inter, interior_closedBall z₁ hR.ne', interior_closedBall z₂ hR.ne']
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm,
        show o - z₁ = -((R - r) • e.1) by simp only [z₁]; abel, norm_neg, hnorm]; linarith,
      by rw [Metric.mem_ball, dist_eq_norm,
        show o - z₂ = (R - r) • e.1 by simp only [z₂]; abel, hnorm]; linarith⟩⟩
  have hbody := isLambdaConvexBody_of_eq_sInter_closedBalls hlam hint
    (ℱ := {Metric.closedBall z₁ R, Metric.closedBall z₂ R})
    (fun _ hB ↦ by rcases hB with rfl | rfl; exacts [⟨z₁, rfl⟩, ⟨z₂, rfl⟩])
    (by rw [coe_lensBody, sInter_pair])
  exact ⟨hbody, z₁, z₂, coe_lensBody lam o e r hlam hr0 hr⟩

/-- `spindleBody lam p q` is a $\lambda$-convex spindle (`0 < lam`, `0 < dist p q ≤ 2 / lam`). -/
theorem isLambdaSpindle_spindleBody {lam : ℝ} {p q : E} (hlam : 0 < lam)
    (hpq_pos : 0 < dist p q) (hpq : dist p q ≤ 2 / lam) :
    IsLambdaSpindle lam (spindleBody lam p q hlam hpq) := by
  set R : ℝ := 1 / lam; have hR : 0 < R := one_div_pos.mpr hlam
  set m : E := (1 / 2 : ℝ) • (p + q); set d : ℝ := dist p q / 2
  have hd_pos : 0 < d := half_pos hpq_pos; have h2R : 2 / lam = 2 * R := by dsimp only [R]; ring
  have hd_le : d ≤ R := by dsimp only [d]; linarith
  have hrad_nn : 0 ≤ R ^ 2 - d ^ 2 := by nlinarith
  set ρ : ℝ := R - Real.sqrt (R ^ 2 - d ^ 2)
  have hρ_pos : 0 < ρ := by
    have hlt : Real.sqrt (R ^ 2 - d ^ 2) < R := by
      conv_rhs => rw [← Real.sqrt_sq hR.le]
      exact Real.sqrt_lt_sqrt hrad_nn (by nlinarith)
    linarith
  have hball_sub : Metric.closedBall m ρ ⊆ (spindleBody lam p q hlam hpq : Set E) := by
    intro x hx; change x ∈ spindleBody lam p q hlam hpq; rw [mem_spindleBody]; intro z hpz hqz
    have hhalf : ‖(1 / 2 : ℝ) • (p - q)‖ = d := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; dsimp only [d]; ring
    have hpara := parallelogram_sq (m - z) ((1 / 2 : ℝ) • (p - q))
    rw [show (m - z) + (1 / 2 : ℝ) • (p - q) = p - z by simp only [m]; module,
      show (m - z) - (1 / 2 : ℝ) • (p - q) = q - z by simp only [m]; module, hhalf] at hpara
    have hmz : dist m z ≤ Real.sqrt (R ^ 2 - d ^ 2) := by
      rw [dist_eq_norm] at hpz hqz ⊢
      exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (p - z), norm_nonneg (q - z)])
    linarith [dist_triangle x m z, Metric.mem_closedBall.mp hx]
  have hint : (interior (spindleBody lam p q hlam hpq : Set E)).Nonempty :=
    ⟨m, interior_mono hball_sub
      (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds m hρ_pos))⟩
  have hbody := isLambdaConvexBody_of_eq_sInter_closedBalls hlam hint
    (ℱ := {B : Set E | ∃ z, B = Metric.closedBall z R ∧ p ∈ B ∧ q ∈ B})
    (fun _ ⟨z, hB, _, _⟩ ↦ ⟨z, hB⟩) (coe_spindleBody lam p q hlam hpq)
  exact ⟨hbody, p, q, hpq, coe_spindleBody lam p q hlam hpq⟩

/-! ### Section 3: Mean Width and First Intrinsic Volume -/

private lemma integral_toSphere_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) {f : S₁ → ℝ}
    (hf : Continuous f) :
    ∫ u : S₁, f ⟨U u.1, by simp⟩ ∂(volume : Measure E).toSphere =
      ∫ u : S₁, f u ∂(volume : Measure E).toSphere := by
  let g : S₁ → S₁ := Subtype.map U fun _ hx ↦ by simpa using hx
  have hmap : (volume : Measure E).toSphere.map g = (volume : Measure E).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere U volume, U.measurePreserving.map_eq]
  conv_rhs => rw [← hmap]
  rw [integral_map (U.continuous.measurable.subtype_map _).aemeasurable hf.aestronglyMeasurable]
  rfl
private lemma continuous_innerSupportFun_sphere (K : ConvexBody E) :
    Continuous fun u : S₁ ↦ K.innerSupportFun u.1 :=
  (K.continuous_supportFun_closedBall.comp (Continuous.subtype_mk
    ((InnerProductSpace.toDual ℝ _).continuous.comp continuous_subtype_val)
    fun u ↦ by simp [norm_eq_of_mem_sphere u])).congr
    fun u ↦ (K.innerSupportFun_eq_supportFun_toDual u.1).symm
private lemma integrable_sphere_of_continuous {f : S₁ → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure E).toSphere :=
  let _ : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Mean width equals the spherical average of the directional width $h_K(u) + h_K(-u)$. -/
theorem meanWidth_eq_average_width (K : ConvexBody E) :
    meanWidth K = (1 / ((volume : Measure E).toSphere.real Set.univ)) *
      ∫ u : S₁, (K.innerSupportFun u.1 + K.innerSupportFun (-u.1))
        ∂(volume : Measure E).toSphere := by
  have hneg := integral_toSphere_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
    (continuous_innerSupportFun_sphere K)
  have hint_neg :
      Integrable (fun u : S₁ ↦ K.innerSupportFun (-u.1)) (volume : Measure E).toSphere :=
    integrable_sphere_of_continuous ((continuous_innerSupportFun_sphere K).comp
      (Continuous.subtype_mk continuous_subtype_val.neg fun _ ↦ by simp))
  rw [integral_add (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere K)) hint_neg,
    show (∫ u : S₁, K.innerSupportFun (-u.1) ∂(volume : Measure E).toSphere) =
      ∫ u, K.innerSupportFun u.1 ∂(volume : Measure E).toSphere from hneg, meanWidth_def]; ring

/-- For `1 ≤ n`, $V_1(K) = \frac{1}{\kappa_{n-1}} \int_{S^{n-1}} h_K(u)\, d\sigma(u)$. -/
theorem intrinsicVolume_one_eq_integral (hn : 1 ≤ n) (K : ConvexBody E) :
    K.intrinsicVolume 1 = (1 / ConvexBody.unitBallVol (n - 1)) *
      ∫ u : S₁, K.innerSupportFun u.1 ∂(volume : Measure E).toSphere := by
  rw [ConvexBody.intrinsicVolume_def, Nat.choose_one_right,
    ConvexBody.quermassintegralMixed_pred_eq_integral hn K]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), (ConvexBody.unitBallVol_pos (n - 1)).ne']

/-- For `1 ≤ n`, $V_1(K) = \frac{n \kappa_n}{2 \kappa_{n-1}}\, w(K)$. -/
theorem intrinsicVolume_one_eq_meanWidth (hn : 1 ≤ n) (K : ConvexBody E) :
    K.intrinsicVolume 1 =
      ((n : ℝ) * ConvexBody.unitBallVol n / (2 * ConvexBody.unitBallVol (n - 1))) *
        meanWidth K := by
  rw [intrinsicVolume_one_eq_integral hn K, meanWidth_def, ConvexBody.toSphere_volume_real_univ n]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), (ConvexBody.unitBallVol_pos n).ne',
    (ConvexBody.unitBallVol_pos (n - 1)).ne']

/-! ### Section 4: Rigid-Motion and Positive-Scaling Invariance -/

private lemma similitude_symm {c : ℝ} (hc : 0 < c) {f : E ≃ₜ E}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (x y : E) :
    dist (f.symm x) (f.symm y) = c⁻¹ * dist x y := by
  have h := hf (f.symm x) (f.symm y)
  rw [f.apply_symm_apply, f.apply_symm_apply] at h; rw [h, inv_mul_cancel_left₀ hc.ne']
private lemma similitude_closedBall {c : ℝ} (hc : 0 < c) {f : E ≃ₜ E}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (z : E) (r : ℝ) :
    f '' Metric.closedBall z r = Metric.closedBall (f z) (c * r) := by
  ext y; simp only [mem_image, Metric.mem_closedBall]
  refine ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ by rw [hf]; exact mul_le_mul_of_nonneg_left ha hc.le,
    fun hy ↦ ⟨f.symm y, le_of_mul_le_mul_left ?_ hc, f.apply_symm_apply y⟩⟩
  rwa [← hf, f.apply_symm_apply]

private lemma similitude_iff_of_imp {P : ℝ → ConvexBody E → Prop}
    (hdir : ∀ {a μ : ℝ}, 0 < a → ∀ (g : E ≃ₜ E), (∀ x y, dist (g x) (g y) = a * dist x y) →
      ∀ (A B : ConvexBody E), (B : Set E) = g '' (A : Set E) → P μ A → P (μ / a) B)
    {lam c : ℝ} (hc : 0 < c) {f : E ≃ₜ E} (hf : ∀ x y, dist (f x) (f y) = c * dist x y)
    {K₁ K₂ : ConvexBody E} (hEq : (K₂ : Set E) = f '' (K₁ : Set E)) :
    P (lam / c) K₂ ↔ P lam K₁ := by
  refine ⟨fun h ↦ ?_, hdir hc f hf K₁ K₂ hEq⟩
  have h' := hdir (inv_pos.mpr hc) f.symm (similitude_symm hc hf) K₂ K₁
    (by rw [hEq, Set.image_image]; simp) h
  rwa [div_inv_eq_mul, div_mul_cancel₀ _ hc.ne'] at h'

private lemma isLambdaConvexBody_of_similitude {lam c : ℝ} (hc : 0 < c) {f : E ≃ₜ E}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) {K₁ K₂ : ConvexBody E}
    (hEq : (K₂ : Set E) = f '' (K₁ : Set E)) :
    IsLambdaConvexBody (lam / c) K₂ ↔ IsLambdaConvexBody lam K₁ := by
  refine similitude_iff_of_imp (fun {a μ} ha g hg A B hAB ⟨hint, hloc⟩ ↦ ⟨?_, ?_⟩) hc hf hEq
  · rw [hAB, ← g.image_interior]; exact hint.image _
  · have hfr : ∀ x ∈ frontier (B : Set E), g.symm x ∈ frontier (A : Set E) := fun x hx ↦ by
      rw [hAB, ← g.image_frontier] at hx; rcases hx with ⟨q, hq, rfl⟩; rwa [g.symm_apply_apply]
    have hR : 1 / (μ / a) = a * (1 / μ) := by field_simp [ha.ne']
    intro p hp; obtain ⟨z, U, hU, hqz, hUsub⟩ := hloc (g.symm p) (hfr p hp)
    refine ⟨g z, g.symm ⁻¹' U, g.symm.continuous.continuousAt.preimage_mem_nhds hU,
      by rw [Metric.mem_sphere, hR, ← g.apply_symm_apply p, hg, Metric.mem_sphere.mp hqz],
      fun x ⟨hxU, hxfr⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, hR, ← g.apply_symm_apply x, hg]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hUsub ⟨hxU, hfr x hxfr⟩)) ha.le
private lemma isLambdaPolytope_of_similitude {lam c : ℝ} (hc : 0 < c) {f : E ≃ₜ E}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) {K₁ K₂ : ConvexBody E}
    (hEq : (K₂ : Set E) = f '' (K₁ : Set E)) :
    IsLambdaPolytope (lam / c) K₂ ↔ IsLambdaPolytope lam K₁ := by
  classical
  refine similitude_iff_of_imp (fun {a μ} ha g hg A B hAB ⟨hAb, S, hSne, hSeq⟩ ↦ ?_) hc hf hEq
  have hR : 1 / (μ / a) = a * (1 / μ) := by field_simp [ha.ne']
  refine ⟨(isLambdaConvexBody_of_similitude ha hg hAB).mpr hAb, S.image g, hSne.image _, ?_⟩
  rw [hAB, hSeq]; ext y; simp only [mem_image, mem_iInter, Finset.mem_image, Metric.mem_closedBall]
  refine ⟨fun ⟨x, hx, hxy⟩ _ ⟨z, hz, hzy⟩ ↦ hxy ▸ hzy ▸ by
      rw [hg, hR]; exact mul_le_mul_of_nonneg_left (hx z hz) ha.le,
    fun hy ↦ ⟨g.symm y, fun z hz ↦ le_of_mul_le_mul_left ?_ ha, g.apply_symm_apply y⟩⟩
  rw [← hg, g.apply_symm_apply, ← hR]; exact hy (g z) ⟨z, hz, rfl⟩
private lemma isLambdaLens_of_similitude {lam c : ℝ} (hc : 0 < c) {f : E ≃ₜ E}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) {L₁ L₂ : ConvexBody E}
    (hEq : (L₂ : Set E) = f '' (L₁ : Set E)) :
    IsLambdaLens (lam / c) L₂ ↔ IsLambdaLens lam L₁ := by
  refine similitude_iff_of_imp (fun {a μ} ha g hg A B hAB ⟨hAb, z₁, z₂, hAeq⟩ ↦ ?_) hc hf hEq
  have hR : 1 / (μ / a) = a * (1 / μ) := by field_simp [ha.ne']
  refine ⟨(isLambdaConvexBody_of_similitude ha hg hAB).mpr hAb, g z₁, g z₂, ?_⟩
  rw [hAB, hAeq, Set.image_inter g.injective, similitude_closedBall ha hg,
    similitude_closedBall ha hg, hR]
private lemma isLambdaSpindle_of_similitude {lam c : ℝ} (hc : 0 < c) {f : E ≃ₜ E}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) {K₁ K₂ : ConvexBody E}
    (hEq : (K₂ : Set E) = f '' (K₁ : Set E)) :
    IsLambdaSpindle (lam / c) K₂ ↔ IsLambdaSpindle lam K₁ := by
  refine similitude_iff_of_imp (fun {a μ} ha g hg A B hAB ⟨hAb, p, q, hpq, hAeq⟩ ↦ ?_) hc hf hEq
  have hR : 1 / (μ / a) = a * (1 / μ) := by field_simp [ha.ne']
  refine ⟨(isLambdaConvexBody_of_similitude ha hg hAB).mpr hAb, g p, g q,
    by rw [hg, show 2 / (μ / a) = a * (2 / μ) by field_simp [ha.ne']]
       exact mul_le_mul_of_nonneg_left hpq ha.le, ?_⟩
  rw [hAB, hAeq]; ext y; simp only [mem_image, mem_sInter, mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hxy⟩ _ ⟨z, hB, hpz, hqz⟩ ↦ ?_,
    fun hy ↦ ⟨g.symm y, fun _ ⟨z, hB, hpz, hqz⟩ ↦ ?_, g.apply_symm_apply y⟩⟩
  · subst hB; subst hxy
    have hx1 : x ∈ Metric.closedBall (g.symm z) (1 / μ) := hx _ ⟨g.symm z, rfl,
      le_of_mul_le_mul_left (by rw [← hg, g.apply_symm_apply, ← hR]; exact hpz) ha,
      le_of_mul_le_mul_left (by rw [← hg, g.apply_symm_apply, ← hR]; exact hqz) ha⟩
    rw [Metric.mem_closedBall, hR, ← g.apply_symm_apply z, hg]
    exact mul_le_mul_of_nonneg_left hx1 ha.le
  · subst hB
    have hy1 : y ∈ Metric.closedBall (g z) (1 / (μ / a)) := hy _ ⟨g z, rfl,
      by rw [Metric.mem_closedBall, hg, hR]; exact mul_le_mul_of_nonneg_left hpz ha.le,
      by rw [Metric.mem_closedBall, hg, hR]; exact mul_le_mul_of_nonneg_left hqz ha.le⟩
    exact le_of_mul_le_mul_left (by rw [← hg, g.apply_symm_apply, ← hR]; exact hy1) ha
private lemma inradius_of_similitude {c : ℝ} (hc : 0 < c) {f : E ≃ₜ E}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) {K₁ K₂ : ConvexBody E}
    (hEq : (K₂ : Set E) = f '' (K₁ : Set E)) : inradius K₂ = c * inradius K₁ := by
  rw [inradius_def, inradius_def, SpaceForm.inradius_def, SpaceForm.inradius_def, hEq]
  have hset : {r : ℝ | 0 ≤ r ∧ ∃ x, Metric.closedBall x r ⊆ f '' (K₁ : Set E)} =
      c • {s : ℝ | 0 ≤ s ∧ ∃ y, Metric.closedBall y s ⊆ (K₁ : Set E)} := by
    ext r; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    refine ⟨fun ⟨hr0, x, hx⟩ ↦ ⟨c⁻¹ * r, ⟨by positivity, f.symm x, fun w hw ↦ ?_⟩,
        mul_inv_cancel_left₀ hc.ne' r⟩,
      fun ⟨s, ⟨hs0, y, hy⟩, hsr⟩ ↦ hsr ▸ ⟨mul_nonneg hc.le hs0, f y,
        similitude_closedBall hc hf y s ▸ Set.image_mono hy⟩⟩
    have hfw : f w ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, ← f.apply_symm_apply x, hf]
      exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hw) hc.le).trans_eq
        (mul_inv_cancel_left₀ hc.ne' r)
    rcases hx hfw with ⟨k, hk, hwk⟩; exact f.injective hwk ▸ hk
  rw [hset, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]
private lemma circumradius_of_similitude {c : ℝ} (hc : 0 < c) {f : E ≃ₜ E}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) {K₁ K₂ : ConvexBody E}
    (hEq : (K₂ : Set E) = f '' (K₁ : Set E)) : circumradius K₂ = c * circumradius K₁ := by
  rw [circumradius_def, circumradius_def]
  have hrad (x : E) :
      Metric.circumradius (K₂ : Set E) (f x) = c * Metric.circumradius (K₁ : Set E) x := by
    rw [Metric.circumradius_def, Metric.circumradius_def, hEq]
    have himg : dist (f x) '' (f '' (K₁ : Set E)) = c • (dist x '' (K₁ : Set E)) := by
      ext r; simp only [mem_image, mem_smul_set, smul_eq_mul]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hr⟩ ↦ ⟨dist x a, ⟨a, ha, rfl⟩, hr ▸ (hf x a).symm⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, hr⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, hr ▸ hf x a⟩⟩
    rw [himg, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]
  let o := Metric.circumcenter K₁.nonempty K₁.isCompact.isBounded
  have ho : Metric.IsCircumcenter (K₂ : Set E) (f o) := Metric.isCircumcenter_iff.mpr fun y ↦ by
    rw [← f.apply_symm_apply y, hrad, hrad]
    exact mul_le_mul_of_nonneg_left ((Metric.isCircumcenter_iff.mp
      (Metric.isCircumcenter_circumcenter K₁.nonempty K₁.isCompact.isBounded)) (f.symm y)) hc.le
  rw [← Metric.eq_circumcenter_of_isCircumcenter K₂.nonempty K₂.isCompact.isBounded ho, hrad]
private lemma vadd_sim (x a b : E) :
    dist ((IsometryEquiv.addLeft x).toHomeomorph a) ((IsometryEquiv.addLeft x).toHomeomorph b) =
      1 * dist a b := by simp
private lemma iso_sim (U : E ≃ₗᵢ[ℝ] E) (a b : E) :
    dist (U.toIsometryEquiv.toHomeomorph a) (U.toIsometryEquiv.toHomeomorph b) =
      1 * dist a b := by simp
private lemma smul_sim {c : ℝ} (hc : 0 < c) (a b : E) :
    dist ((Homeomorph.smulOfNeZero c hc.ne' : E ≃ₜ E) a)
      ((Homeomorph.smulOfNeZero c hc.ne' : E ≃ₜ E) b) = c * dist a b := by
  change dist (c • a) (c • b) = c * dist a b
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]

/-- Translation preserves `IsLambdaConvexBody`. -/
@[grind =] theorem isLambdaConvexBody_vadd_iff {lam : ℝ} (x : E) (K : ConvexBody E) :
    IsLambdaConvexBody lam (x +ᵥ K) ↔ IsLambdaConvexBody lam K := by
  simpa only [div_one] using isLambdaConvexBody_of_similitude zero_lt_one (vadd_sim x)
    (ConvexBody.coe_vadd x K)
/-- Translation preserves `IsLambdaPolytope`. -/
@[grind =] theorem isLambdaPolytope_vadd_iff {lam : ℝ} (x : E) (K : ConvexBody E) :
    IsLambdaPolytope lam (x +ᵥ K) ↔ IsLambdaPolytope lam K := by
  simpa only [div_one] using isLambdaPolytope_of_similitude zero_lt_one (vadd_sim x)
    (ConvexBody.coe_vadd x K)
/-- Translation preserves `IsLambdaLens`. -/
@[grind =] theorem isLambdaLens_vadd_iff {lam : ℝ} (x : E) (L : ConvexBody E) :
    IsLambdaLens lam (x +ᵥ L) ↔ IsLambdaLens lam L := by
  simpa only [div_one] using isLambdaLens_of_similitude zero_lt_one (vadd_sim x)
    (ConvexBody.coe_vadd x L)
/-- Translation preserves `IsLambdaSpindle`. -/
@[grind =] theorem isLambdaSpindle_vadd_iff {lam : ℝ} (x : E) (S : ConvexBody E) :
    IsLambdaSpindle lam (x +ᵥ S) ↔ IsLambdaSpindle lam S := by
  simpa only [div_one] using isLambdaSpindle_of_similitude zero_lt_one (vadd_sim x)
    (ConvexBody.coe_vadd x S)
/-- Translation invariance of `inradius`. -/
@[simp, grind =] theorem inradius_vadd (x : E) (K : ConvexBody E) :
    inradius (x +ᵥ K) = inradius K := by
  simpa only [one_mul] using inradius_of_similitude zero_lt_one (vadd_sim x)
    (ConvexBody.coe_vadd x K)
/-- Translation invariance of `circumradius`. -/
@[simp, grind =] theorem circumradius_vadd (x : E) (K : ConvexBody E) :
    circumradius (x +ᵥ K) = circumradius K := by
  simpa only [one_mul] using circumradius_of_similitude zero_lt_one (vadd_sim x)
    (ConvexBody.coe_vadd x K)
/-- Translation invariance of `meanWidth`. -/
@[simp, grind =] theorem meanWidth_vadd (x : E) (K : ConvexBody E) :
    meanWidth (x +ᵥ K) = meanWidth K := by
  rw [meanWidth_def, meanWidth_def]; congr 1
  have hlin := integrable_sphere_of_continuous (continuous_const.inner continuous_subtype_val :
    Continuous fun u : S₁ ↦ ⟪x, u.1⟫)
  have hzero : ∫ u : S₁, ⟪x, u.1⟫ ∂(volume : Measure E).toSphere = 0 := by
    have hneg := integral_toSphere_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
      (f := fun u : S₁ ↦ ⟪x, u.1⟫) (continuous_const.inner continuous_subtype_val)
    change ∫ u : S₁, ⟪x, -u.1⟫ ∂(volume : Measure E).toSphere = _ at hneg
    simp_rw [inner_neg_right] at hneg; rw [integral_neg] at hneg; linarith
  have hfn : (fun u : S₁ ↦ (x +ᵥ K).innerSupportFun u.1) =
      fun u ↦ K.innerSupportFun u.1 + ⟪x, u.1⟫ :=
    funext fun u ↦ by rw [ConvexBody.innerSupportFun_vadd, add_comm]
  rw [hfn, integral_add (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere K))
    hlin, hzero, add_zero]

/-- Support function under a linear isometry `U`. -/
@[simp, grind =] theorem innerSupportFun_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E)
    (K : ConvexBody E) (u : E) :
    (K.map U.toLinearIsometry.toContinuousLinearMap).innerSupportFun u =
      K.innerSupportFun (U.symm u) := by
  refine le_antisymm ?_ ?_
  · refine ConvexBody.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    rcases ConvexBody.mem_map.mp hy with ⟨x, hx, rfl⟩
    change ⟪U x, u⟫ ≤ K.innerSupportFun (U.symm u)
    conv_lhs => rw [← U.apply_symm_apply u]
    rw [U.inner_map_map]; exact K.inner_le_innerSupportFun (U.symm u) hx
  · obtain ⟨x, hx, hxeq⟩ := K.exists_mem_inner_eq_innerSupportFun (U.symm u)
    rw [← hxeq, ← U.inner_map_map x (U.symm u), U.apply_symm_apply]
    exact (K.map U.toLinearIsometry.toContinuousLinearMap).inner_le_innerSupportFun u
      (ConvexBody.mem_map.mpr ⟨x, hx, rfl⟩)
/-- Linear isometries preserve `IsLambdaConvexBody`. -/
@[grind =] theorem isLambdaConvexBody_map_linearIsometryEquiv_iff {lam : ℝ}
    (U : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    IsLambdaConvexBody lam (K.map U.toLinearIsometry.toContinuousLinearMap) ↔
      IsLambdaConvexBody lam K := by
  simpa only [div_one] using isLambdaConvexBody_of_similitude zero_lt_one (iso_sim U)
    (ConvexBody.coe_map U.toLinearIsometry.toContinuousLinearMap K)
/-- Linear isometries preserve `IsLambdaPolytope`. -/
@[grind =] theorem isLambdaPolytope_map_linearIsometryEquiv_iff {lam : ℝ}
    (U : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    IsLambdaPolytope lam (K.map U.toLinearIsometry.toContinuousLinearMap) ↔
      IsLambdaPolytope lam K := by
  simpa only [div_one] using isLambdaPolytope_of_similitude zero_lt_one (iso_sim U)
    (ConvexBody.coe_map U.toLinearIsometry.toContinuousLinearMap K)
/-- Linear isometries preserve `IsLambdaLens`. -/
@[grind =] theorem isLambdaLens_map_linearIsometryEquiv_iff {lam : ℝ}
    (U : E ≃ₗᵢ[ℝ] E) (L : ConvexBody E) :
    IsLambdaLens lam (L.map U.toLinearIsometry.toContinuousLinearMap) ↔ IsLambdaLens lam L := by
  simpa only [div_one] using isLambdaLens_of_similitude zero_lt_one (iso_sim U)
    (ConvexBody.coe_map U.toLinearIsometry.toContinuousLinearMap L)
/-- Linear isometries preserve `IsLambdaSpindle`. -/
@[grind =] theorem isLambdaSpindle_map_linearIsometryEquiv_iff {lam : ℝ}
    (U : E ≃ₗᵢ[ℝ] E) (S : ConvexBody E) :
    IsLambdaSpindle lam (S.map U.toLinearIsometry.toContinuousLinearMap) ↔
      IsLambdaSpindle lam S := by
  simpa only [div_one] using isLambdaSpindle_of_similitude zero_lt_one (iso_sim U)
    (ConvexBody.coe_map U.toLinearIsometry.toContinuousLinearMap S)
/-- Orthogonal invariance of `inradius`. -/
@[simp, grind =] theorem inradius_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    inradius (K.map U.toLinearIsometry.toContinuousLinearMap) = inradius K := by
  simpa only [one_mul] using inradius_of_similitude zero_lt_one (iso_sim U)
    (ConvexBody.coe_map U.toLinearIsometry.toContinuousLinearMap K)
/-- Orthogonal invariance of `circumradius`. -/
@[simp, grind =] theorem circumradius_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    circumradius (K.map U.toLinearIsometry.toContinuousLinearMap) = circumradius K := by
  simpa only [one_mul] using circumradius_of_similitude zero_lt_one (iso_sim U)
    (ConvexBody.coe_map U.toLinearIsometry.toContinuousLinearMap K)
/-- Orthogonal invariance of `meanWidth`. -/
@[simp, grind =] theorem meanWidth_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    meanWidth (K.map U.toLinearIsometry.toContinuousLinearMap) = meanWidth K := by
  rw [meanWidth_def, meanWidth_def]; congr 1
  simp_rw [innerSupportFun_map_linearIsometryEquiv]
  exact integral_toSphere_comp_linearIsometryEquiv U.symm (continuous_innerSupportFun_sphere K)

/-- Positive scaling `c • K` (`0 < c`) transforms `lam ↦ lam / c` on `IsLambdaConvexBody`. -/
theorem isLambdaConvexBody_smul_iff {lam c : ℝ} (hc : 0 < c) (K : ConvexBody E) :
    IsLambdaConvexBody (lam / c) (c • K) ↔ IsLambdaConvexBody lam K :=
  isLambdaConvexBody_of_similitude hc (smul_sim hc) (ConvexBody.coe_smul c K)
/-- Scaling by `lam > 0` reduces `IsLambdaConvexBody lam K` to `IsLambdaConvexBody 1 (lam • K)`. -/
theorem isLambdaConvexBody_smul_self_iff {lam : ℝ} (hlam : 0 < lam) (K : ConvexBody E) :
    IsLambdaConvexBody 1 (lam • K) ↔ IsLambdaConvexBody lam K := by
  simpa [div_self hlam.ne'] using isLambdaConvexBody_smul_iff (lam := lam) hlam K
/-- Positive scaling `c • K` (`0 < c`) transforms `lam ↦ lam / c` on `IsLambdaPolytope`. -/
theorem isLambdaPolytope_smul_iff {lam c : ℝ} (hc : 0 < c) (K : ConvexBody E) :
    IsLambdaPolytope (lam / c) (c • K) ↔ IsLambdaPolytope lam K :=
  isLambdaPolytope_of_similitude hc (smul_sim hc) (ConvexBody.coe_smul c K)
/-- Positive scaling `c • L` (`0 < c`) transforms `lam ↦ lam / c` on `IsLambdaLens`. -/
theorem isLambdaLens_smul_iff {lam c : ℝ} (hc : 0 < c) (L : ConvexBody E) :
    IsLambdaLens (lam / c) (c • L) ↔ IsLambdaLens lam L :=
  isLambdaLens_of_similitude hc (smul_sim hc) (ConvexBody.coe_smul c L)
/-- Positive scaling `c • S` (`0 < c`) transforms `lam ↦ lam / c` on `IsLambdaSpindle`. -/
theorem isLambdaSpindle_smul_iff {lam c : ℝ} (hc : 0 < c) (S : ConvexBody E) :
    IsLambdaSpindle (lam / c) (c • S) ↔ IsLambdaSpindle lam S :=
  isLambdaSpindle_of_similitude hc (smul_sim hc) (ConvexBody.coe_smul c S)
/-- Positive scaling of `inradius`: for `0 < c`, `inradius (c • K) = c * inradius K`. -/
theorem inradius_smul {c : ℝ} (hc : 0 < c) (K : ConvexBody E) :
    inradius (c • K) = c * inradius K :=
  inradius_of_similitude hc (smul_sim hc) (ConvexBody.coe_smul c K)
/-- Positive scaling of `circumradius`: for `0 < c`, `circumradius (c • K) = c * circumradius K`. -/
theorem circumradius_smul {c : ℝ} (hc : 0 < c) (K : ConvexBody E) :
    circumradius (c • K) = c * circumradius K :=
  circumradius_of_similitude hc (smul_sim hc) (ConvexBody.coe_smul c K)
/-- Nonnegative scaling of `meanWidth`: for `0 ≤ c`, `meanWidth (c • K) = c * meanWidth K`. -/
theorem meanWidth_smul {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    meanWidth (c • K) = c * meanWidth K := by
  rw [meanWidth_def, meanWidth_def]
  have hfun : (fun u : S₁ ↦ (c • K).innerSupportFun u.1) = fun u ↦ c * K.innerSupportFun u.1 :=
    funext fun u ↦ by
      rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
        ConvexBody.supportFun_smul_eq_mul_of_nonneg hc,
        ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
  rw [hfun, integral_const_mul]; ring


end WithDim

/-! ### Section 5: Non-Vacuity Witnesses in $\mathbb{R}^2$ -/

section Witnesses

/-- Non-vacuity witness: in `ℝ²`, `spindleBody 1 p (-p)` for `p = (1 / 2) • e₀` is a $1$-convex
spindle and body distinct from the unit disk. -/
theorem spindleBody_finTwo_witness :
    let p : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let hpq : dist p (-p) ≤ 2 / (1 : ℝ) := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul, Real.norm_of_nonneg two_pos.le]
      simp [p, norm_smul]
    let S := spindleBody 1 p (-p) zero_lt_one hpq
    IsLambdaSpindle 1 S ∧ IsLambdaConvexBody 1 S ∧ S ≠ ConvexBody.unitBall 2 := by
  intro p hpq S
  have hdist : dist p (-p) = 1 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul, Real.norm_of_nonneg two_pos.le]
    simp [p, norm_smul]
  have hsp : IsLambdaSpindle 1 S := isLambdaSpindle_spindleBody zero_lt_one (by linarith) hpq
  refine ⟨hsp, hsp.1, fun hEq ↦ ?_⟩
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hp_n : ‖p‖ = 1 / 2 := by simp [p, norm_smul]
  let z : EuclideanSpace ℝ (Fin 2) := (-(Real.sqrt (3 / 4))) • e1
  have hpe1 : ⟪p, e1⟫ = 0 := by simp [p, e1, EuclideanSpace.inner_single_right]
  have hqz (q : EuclideanSpace ℝ (Fin 2)) (hqe : ⟪q, e1⟫ = 0) (hqn : ‖q‖ = 1 / 2) :
      dist q z ≤ 1 / 1 := by
    rw [div_one, dist_eq_norm]; refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [show q - z = Real.sqrt (3 / 4) • e1 + q by simp only [z]; module,
      norm_smul_add_orth_sq he1 hqe, Real.sq_sqrt (by norm_num), hqn]; norm_num
  have h1 := mem_spindleBody.mp (hEq ▸ ConvexBody.mem_unitBall.mpr he1.le) z (hqz p hpe1 hp_n)
    (hqz (-p) (by rw [inner_neg_left, hpe1, neg_zero]) (by rw [norm_neg, hp_n]))
  rw [div_one, dist_eq_norm, show e1 - z = (1 + Real.sqrt (3 / 4)) • e1 by simp only [z]; module,
    norm_smul, Real.norm_of_nonneg (by positivity), he1, mul_one] at h1
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 4)]
/-- Negative witness: in `ℝ²`, the closed ball of radius `2` is not a $1$-convex body. -/
theorem not_isLambdaConvexBody_closedBall_two :
    ¬ IsLambdaConvexBody 1
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 (by norm_num : (0 : ℝ) ≤ 2)) := by
  intro h; have hnot := Convex.not_isLocallyLambdaConvex_closedBall_two_div zero_lt_one
  rw [div_one] at hnot; have h2 := h.2; rw [ConvexBody.coe_closedBall] at h2; exact hnot h2

end Witnesses
end Papers.arxiv_2511_11901
end
