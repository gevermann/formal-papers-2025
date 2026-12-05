module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Schicho, Ayush Kumar Tewari, Audie
   Warren, "Positivity sets of hinge functions", arXiv:2503.13512 (v1),
   https://arxiv.org/abs/2503.13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13512.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Separation.Hausdorff

/-!
# Local Gradients and the Local Necessary Condition for Positivity Sets

This module develops the local gradient symmetry of hinge functions around a point and proves the
local necessary condition for a polytopal subset of `EuclideanSpace ℝ (Fin d)` to be the
positivity set of a hinge function, together with the cone necessity direction in arbitrary
dimension, formalized under standard Lean axioms.

## Main declarations

* `affineZeroSet`, `affineZeroSet_def`, `mem_affineZeroSet_iff`: zero hyperplanes `{x | L x = 0}`
  of continuous affine maps `L : E →ᴬ[ℝ] ℝ`.
* `HingeRepr.exists_ball_localGradient`: existence of an open ball `Metric.ball p ε` (`ε > 0`)
  around any point `p` such that every valley or mountain hyperplane intersecting `Metric.ball p ε`
  passes through `p`.
* `HingeRepr.localGradientVec`, `HingeRepr.localGradient`, `HingeRepr.localGradient_global`:
  differentiability of `r.eval` away from valleys and mountains and constancy of the local
  gradient sum `gradient r.eval q + gradient r.eval (2 • p - q) = γ` on `Metric.ball p ε` (and
  globally when all valleys and mountains pass through `p`).
* `HingeRepr.sub_neg_eq_inner_localGradient`, `HingeRepr.sub_neg_eq_inner_localGradientVec`:
  homogeneous antisymmetric identity `r.eval x - r.eval (-x) = inner ℝ γ x` for all `x` (including
  points on valleys and mountains, via density of the complement of finitely many proper
  hyperplanes).
* `not_forall_sub_neg_eq_two_inner_localGradient`, `not_forall_inner_localGradient_eq_add_div_two`,
  `inner_localGradient_eq_zero_of_mem_symBoundary`: counterexamples and corrected identities for the
  two algebraic slips in the proof of the local necessary condition.
* `IsPositivitySet.exists_homog_hingeRepr_localCone`, `IsPositivitySet.isPositivitySet_localCone`:
  reduction of a hinge representation of `P` to a homogeneous hinge representation of the local
  cone `localCone P q`.
* `not_isPositivitySet_of_span_symBoundary_inter_convexHull_nonempty`: if
  `Submodule.span ℝ (symBoundary (localCone P q))` intersects
  `convexHull ℝ (asymSet (localCone P q))`, then `P` is not a positivity set.
* `IsPositivitySet.span_symBoundary_inter_convexHull_eq_empty`: necessity direction for polytopal
  cones `C`, showing `Submodule.span ℝ (symBoundary C) ∩ convexHull ℝ (asymSet C) = ∅`.

## Source correspondence

Read against `hinges.tex` (`arXiv:2503.13512v1`):

* `\label{lem:localgradient}` (§2.2, lines 169–176): `HingeRepr.exists_ball_localGradient` and
  `HingeRepr.localGradient`.
* Remark following `\label{lem:localgradient}` (§2.2, line 178): `HingeRepr.localGradient_global`.
* §4 (lines 217–218): `IsPositivitySet.exists_homog_hingeRepr_localCone` and
  `IsPositivitySet.isPositivitySet_localCone`.
* `\label{thm:localcond}` (§2.1, lines 146–148; proof in §4, lines 214–230):
  `not_isPositivitySet_of_span_symBoundary_inter_convexHull_nonempty`.
* Necessity direction of `\label{thm:main}` (§2.1, lines 126–129; §4, line 212):
  `IsPositivitySet.span_symBoundary_inter_convexHull_eq_empty`.

## Formalization Notes

* In `hinges.tex` (`arXiv:2503.13512v1`, §4, line 223), the proof
  writes $h(p) - h(-p) = 2\boldsymbol{\gamma}\cdot p$ for a homogeneous hinge function with
  $\nabla h(q) + \nabla h(-q) = \boldsymbol{\gamma}$. That formula has a spurious factor of $2$
  and fails even for $h(x) = x$ on $\mathbb{R}$, where $\boldsymbol{\gamma} = 2$ and at $p = 1$
  one has $h(1) - h(-1) = 2 \neq 4 = 2(\boldsymbol{\gamma}\cdot 1)$. The counterexample
  `not_forall_sub_neg_eq_two_inner_localGradient` and the corrected identity
  `HingeRepr.sub_neg_eq_inner_localGradient` ($h(x) - h(-x) = \boldsymbol{\gamma}\cdot x$) are
  proved below.
* In `hinges.tex` (`arXiv:2503.13512v1`, §4, line 228), the proof
  deduces $\boldsymbol{\gamma}\cdot g_i = \frac{h(g_i) + h(-g_i)}{2} = 0$. The identity
  $\boldsymbol{\gamma}\cdot p = \frac{h(p) + h(-p)}{2}$ fails in general (for example for
  $h(x) = |x|$ on $\mathbb{R}$, where $\boldsymbol{\gamma} = 0$ and at $p = 1$ one has
  $\boldsymbol{\gamma}\cdot 1 = 0 \neq 1 = \frac{h(1) + h(-1)}{2}$); the vanishing
  $\boldsymbol{\gamma}\cdot g_i = 0$ instead follows from the corrected difference identity
  $\boldsymbol{\gamma}\cdot g_i = h(g_i) - h(-g_i)$ together with $h(g_i) = h(-g_i) = 0$ by
  continuity of $h$ on $\partial C$. Both `not_forall_inner_localGradient_eq_add_div_two` and
  `inner_localGradient_eq_zero_of_mem_symBoundary` are proved below.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2503_13512

section AffineZeroSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero set `{x | L x = 0}` of a continuous affine map `L : E →ᴬ[ℝ] ℝ`. -/
def affineZeroSet (L : E →ᴬ[ℝ] ℝ) : Set E := {x | L x = 0}

/-- Definitional unfolding of `affineZeroSet`. -/
theorem affineZeroSet_def (L : E →ᴬ[ℝ] ℝ) : affineZeroSet L = {x | L x = 0} := by
  rw [affineZeroSet]

/-- Membership characterization for `affineZeroSet`. -/
@[simp, grind =]
theorem mem_affineZeroSet_iff (L : E →ᴬ[ℝ] ℝ) (x : E) : x ∈ affineZeroSet L ↔ L x = 0 := by
  rw [affineZeroSet]; rfl

/-- The zero set of a continuous affine map is closed. -/
theorem isClosed_affineZeroSet (L : E →ᴬ[ℝ] ℝ) : IsClosed (affineZeroSet L) := by
  rw [affineZeroSet_def]
  exact isClosed_eq L.continuous continuous_const

/-- The complement of the zero set of a continuous affine map is open. -/
theorem isOpen_compl_affineZeroSet (L : E →ᴬ[ℝ] ℝ) : IsOpen (affineZeroSet L)ᶜ :=
  (isClosed_affineZeroSet L).isOpen_compl

/-- Around any point `p : E`, there is an open ball `Metric.ball p ε` (`ε > 0`) such that every
valley or mountain hyperplane of `r` meeting `Metric.ball p ε` passes through `p`. -/
theorem HingeRepr.exists_ball_localGradient (r : HingeRepr E) (p : E) :
    ∃ ε > 0, ∀ L ∈ r.valleys ++ r.mountains,
      (affineZeroSet L ∩ Metric.ball p ε).Nonempty → p ∈ affineZeroSet L := by
  classical
  let Ls := r.valleys ++ r.mountains
  let U : Set E :=
    ⋂ i : Fin Ls.length, if p ∈ affineZeroSet Ls[i] then Set.univ else (affineZeroSet Ls[i])ᶜ
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i => ?_
    split_ifs
    · exact isOpen_univ
    · exact isOpen_compl_affineZeroSet Ls[i]
  have hpU : p ∈ U := by
    simp only [U, Set.mem_iInter]
    intro i
    split_ifs with hp
    · trivial
    · exact hp
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU_open p hpU
  refine ⟨ε, hε, fun L hL ⟨q, hqL, hqball⟩ => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
  by_contra hpL
  have hqU := hballU hqball
  dsimp only [U] at hqU
  have hqUi := Set.mem_iInter.mp hqU ⟨i, hi⟩
  split_ifs at hqUi with hpLs
  · exact hpL hpLs
  · exact hqUi hqL

end AffineZeroSets

section LocalGradient

private theorem continuousAffineMap_decomp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →ᴬ[ℝ] ℝ) (x : E) :
    L x = L.contLinear x + L 0 := by
  have h := congrFun L.decomp x
  simpa only [Pi.add_apply, Function.const_apply] using h

private theorem continuousAffineMap_two_smul_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →ᴬ[ℝ] ℝ) (p q : E) :
    L (2 • p - q) = 2 * L p - L q := by
  rw [continuousAffineMap_decomp L (2 • p - q), continuousAffineMap_decomp L p,
    continuousAffineMap_decomp L q, map_sub, map_nsmul, nsmul_eq_mul]
  push_cast
  ring

private noncomputable def signCoeff (t : ℝ) : ℝ := by
  classical
  exact if 0 < t then 1 else if t < 0 then -1 else 0

private theorem signCoeff_of_pos {t : ℝ} (ht : 0 < t) : signCoeff t = 1 := by
  rw [signCoeff]
  split_ifs
  linarith

private theorem signCoeff_of_neg {t : ℝ} (ht : t < 0) : signCoeff t = -1 := by
  rw [signCoeff]
  split_ifs <;> linarith

private theorem signCoeff_zero : signCoeff 0 = 0 := by
  rw [signCoeff]
  split_ifs <;> linarith

private theorem signCoeff_neg (t : ℝ) : signCoeff (-t) = -signCoeff t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signCoeff_of_neg ht, signCoeff_of_pos (neg_pos.mpr ht)]; ring
  · rw [neg_zero, signCoeff_zero, neg_zero]
  · rw [signCoeff_of_pos ht, signCoeff_of_neg (neg_lt_zero.mpr ht)]

private theorem signCoeff_mul_self (t : ℝ) : signCoeff t * t = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signCoeff_of_neg ht, abs_of_neg ht]; ring
  · simp [signCoeff_zero]
  · rw [signCoeff_of_pos ht, abs_of_pos ht]; ring

private theorem hasFDerivAt_abs_continuousAffineMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →ᴬ[ℝ] ℝ) {q : E} (hq : L q ≠ 0) :
    HasFDerivAt (fun x => |L x|) (signCoeff (L q) • L.contLinear) q := by
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have hev : (fun x => |L x|) =ᶠ[𝓝 q] ((-L : E →ᴬ[ℝ] ℝ) : E → ℝ) := by
      filter_upwards [(isOpen_lt L.continuous continuous_const).mem_nhds hneg] with x hx
      simp [abs_of_neg hx]
    have hd : HasFDerivAt ((-L : E →ᴬ[ℝ] ℝ) : E → ℝ) (-L.contLinear) q := by
      simpa [ContinuousAffineMap.neg_contLinear] using (-L).hasFDerivAt
    rw [signCoeff_of_neg hneg]
    simpa using hd.congr_of_eventuallyEq hev
  · have hev : (fun x => |L x|) =ᶠ[𝓝 q] (L : E → ℝ) := by
      filter_upwards [(isOpen_lt continuous_const L.continuous).mem_nhds hpos] with x hx
      simp [abs_of_pos hx]
    rw [signCoeff_of_pos hpos, one_smul]
    exact L.hasFDerivAt.congr_of_eventuallyEq hev

private noncomputable def fderivList {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ls : List (E →ᴬ[ℝ] ℝ)) (q : E) : E →L[ℝ] ℝ :=
  (Ls.map fun L => signCoeff (L q) • L.contLinear).sum

private theorem hasFDerivAt_list_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ls : List (E →ᴬ[ℝ] ℝ)) {q : E} (hq : ∀ L ∈ Ls, L q ≠ 0) :
    HasFDerivAt (fun x => (Ls.map fun L => |L x|).sum) (fderivList Ls q) q := by
  induction Ls with
  | nil =>
    simpa [fderivList] using hasFDerivAt_const (0 : ℝ) q
  | cons L Ls ih =>
    have hL : L q ≠ 0 := hq L List.mem_cons_self
    have hLs : ∀ M ∈ Ls, M q ≠ 0 := fun M hM => hq M (List.mem_cons_of_mem L hM)
    simpa [fderivList, List.map_cons, List.sum_cons] using
      (hasFDerivAt_abs_continuousAffineMap L hL).fun_add (ih hLs)

private noncomputable def hingeFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : HingeRepr E) (q : E) : E →L[ℝ] ℝ :=
  r.base.contLinear + fderivList r.valleys q - fderivList r.mountains q

private theorem hasFDerivAt_hingeEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : HingeRepr E) {q : E} (hq : ∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) :
    HasFDerivAt r.eval (hingeFDerivAt r q) q := by
  have hv : ∀ L ∈ r.valleys, L q ≠ 0 := fun L hL => by
    simpa [mem_affineZeroSet_iff] using hq L (List.mem_append_left _ hL)
  have hm : ∀ L ∈ r.mountains, L q ≠ 0 := fun L hL => by
    simpa [mem_affineZeroSet_iff] using hq L (List.mem_append_right _ hL)
  rw [HingeRepr.eval_def]
  exact (r.base.hasFDerivAt.fun_add (hasFDerivAt_list_abs r.valleys hv)).fun_sub
    (hasFDerivAt_list_abs r.mountains hm)

private noncomputable def localFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : HingeRepr E) (p : E) : E →L[ℝ] ℝ :=
  (2 : ℝ) • r.base.contLinear +
    (r.valleys.map fun L => ((2 : ℝ) * signCoeff (L p)) • L.contLinear).sum -
    (r.mountains.map fun L => ((2 : ℝ) * signCoeff (L p)) • L.contLinear).sum

private theorem pos_on_ball_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →ᴬ[ℝ] ℝ) {p x : E} {ε : ℝ} (hx : x ∈ Metric.ball p ε)
    (hne : ∀ y ∈ Metric.ball p ε, L y ≠ 0) (hp : 0 < L p) :
    0 < L x := by
  by_contra hle
  have hxneg : L x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne x hx)
  let t : ℝ := L p / (L p - L x)
  have hdenom : 0 < L p - L x := by linarith
  have ht0 : 0 < t := div_pos hp hdenom
  have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
  let y : E := (1 - t) • p + t • x
  have hyball : y ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have hdiff : y - p = t • (x - p) := by
      calc (1 - t) • p + t • x - p = (p - t • p) + t • x - p := by rw [sub_smul, one_smul]
        _ = t • x - t • p := by abel
        _ = t • (x - p) := (smul_sub t x p).symm
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht0.le]
    by_cases hxp : x = p
    · exfalso
      linarith [hxp ▸ hxneg]
    · have hnorm_pos : 0 < ‖x - p‖ := norm_sub_pos_iff.mpr hxp
      calc t * ‖x - p‖ < 1 * ‖x - p‖ := mul_lt_mul_of_pos_right ht1 hnorm_pos
        _ = ‖x - p‖ := one_mul _
        _ < ε := hx
  have hy0 : L y = 0 := by
    have hline : AffineMap.lineMap p x t = y := AffineMap.lineMap_apply_module p x t
    have hLy : L y = AffineMap.lineMap (L p) (L x) t := by
      rw [← hline]
      exact L.apply_lineMap p x t
    rw [hLy, AffineMap.lineMap_apply_module]
    dsimp [t]
    field_simp [hdenom.ne']
    ring
  exact hne y hyball hy0

private theorem signCoeff_eq_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →ᴬ[ℝ] ℝ) {p x : E} {ε : ℝ} (hx : x ∈ Metric.ball p ε)
    (hne : ∀ y ∈ Metric.ball p ε, L y ≠ 0) (hp : L p ≠ 0) :
    signCoeff (L x) = signCoeff (L p) := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have hne' : ∀ y ∈ Metric.ball p ε, (-L) y ≠ 0 := fun y hy => neg_ne_zero.mpr (hne y hy)
    have hpos' : 0 < (-L) p := neg_pos.mpr hneg
    have hxneg : L x < 0 := neg_pos.mp (pos_on_ball_of_ne_zero (-L) hx hne' hpos')
    rw [signCoeff_of_neg hxneg, signCoeff_of_neg hneg]
  · rw [signCoeff_of_pos (pos_on_ball_of_ne_zero L hx hne hpos), signCoeff_of_pos hpos]

private theorem two_smul_sub_mem_ball {E : Type*} [NormedAddCommGroup E]
    {p q : E} {ε : ℝ} (hq : q ∈ Metric.ball p ε) :
    2 • p - q ∈ Metric.ball p ε := by
  rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
  have hdiff : (2 • p - q) - p = -(q - p) := by
    rw [two_smul]
    abel
  rwa [hdiff, norm_neg]

private theorem fderivList_add_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ls : List (E →ᴬ[ℝ] ℝ)) (p q : E)
    (hL : ∀ L ∈ Ls, signCoeff (L q) + signCoeff (L (2 • p - q)) = (2 : ℝ) * signCoeff (L p)) :
    fderivList Ls q + fderivList Ls (2 • p - q) =
      (Ls.map fun L => ((2 : ℝ) * signCoeff (L p)) • L.contLinear).sum := by
  induction Ls with
  | nil => simp [fderivList]
  | cons L Ls ih =>
    have h1 := hL L List.mem_cons_self
    have h2 : ∀ M ∈ Ls,
        signCoeff (M q) + signCoeff (M (2 • p - q)) = (2 : ℝ) * signCoeff (M p) :=
      fun M hM => hL M (List.mem_cons_of_mem L hM)
    simp only [fderivList, List.map_cons, List.sum_cons] at ih ⊢
    calc
      signCoeff (L q) • L.contLinear + (Ls.map fun M => signCoeff (M q) • M.contLinear).sum +
          (signCoeff (L (2 • p - q)) • L.contLinear +
            (Ls.map fun M => signCoeff (M (2 • p - q)) • M.contLinear).sum) =
          (signCoeff (L q) • L.contLinear + signCoeff (L (2 • p - q)) • L.contLinear) +
            ((Ls.map fun M => signCoeff (M q) • M.contLinear).sum +
              (Ls.map fun M => signCoeff (M (2 • p - q)) • M.contLinear).sum) := by abel
      _ = ((2 : ℝ) * signCoeff (L p)) • L.contLinear +
            (Ls.map fun M => ((2 : ℝ) * signCoeff (M p)) • M.contLinear).sum := by
          rw [← add_smul, h1, ih h2]

private theorem hingeFDerivAt_add_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : HingeRepr E) (p q : E)
    (hL : ∀ L ∈ r.valleys ++ r.mountains,
      signCoeff (L q) + signCoeff (L (2 • p - q)) = (2 : ℝ) * signCoeff (L p)) :
    hingeFDerivAt r q + hingeFDerivAt r (2 • p - q) = localFDeriv r p := by
  have hv : ∀ L ∈ r.valleys,
      signCoeff (L q) + signCoeff (L (2 • p - q)) = (2 : ℝ) * signCoeff (L p) :=
    fun L h => hL L (List.mem_append_left _ h)
  have hm : ∀ L ∈ r.mountains,
      signCoeff (L q) + signCoeff (L (2 • p - q)) = (2 : ℝ) * signCoeff (L p) :=
    fun L h => hL L (List.mem_append_right _ h)
  simp only [hingeFDerivAt, localFDeriv]
  calc
    r.base.contLinear + fderivList r.valleys q - fderivList r.mountains q +
        (r.base.contLinear + fderivList r.valleys (2 • p - q) -
          fderivList r.mountains (2 • p - q)) =
        (r.base.contLinear + r.base.contLinear) +
          (fderivList r.valleys q + fderivList r.valleys (2 • p - q)) -
          (fderivList r.mountains q + fderivList r.mountains (2 • p - q)) := by abel
    _ = (2 : ℝ) • r.base.contLinear +
          (r.valleys.map fun L => ((2 : ℝ) * signCoeff (L p)) • L.contLinear).sum -
          (r.mountains.map fun L => ((2 : ℝ) * signCoeff (L p)) • L.contLinear).sum := by
        rw [← two_smul ℝ r.base.contLinear, fderivList_add_symm r.valleys p q hv,
          fderivList_add_symm r.mountains p q hm]

/-- Explicit local gradient vector associated with a hinge representation `r` at a point `p`. -/
noncomputable def HingeRepr.localGradientVec {d : ℕ}
    (r : HingeRepr (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (localFDeriv r p)

/-- Explicit version of the local gradient lemma showing that on `Metric.ball p ε`, the sum of
gradients `gradient r.eval q + gradient r.eval (2 • p - q)` equals `r.localGradientVec p` at all
points `q ∈ Metric.ball p ε` off the valleys and mountains. -/
theorem HingeRepr.localGradient_apply {d : ℕ} (r : HingeRepr (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hball : ∀ L ∈ r.valleys ++ r.mountains,
      (affineZeroSet L ∩ Metric.ball p ε).Nonempty → p ∈ affineZeroSet L)
    {q : EuclideanSpace ℝ (Fin d)} (hqball : q ∈ Metric.ball p ε)
    (hq : ∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) :
    DifferentiableAt ℝ r.eval q ∧ DifferentiableAt ℝ r.eval (2 • p - q) ∧
      gradient r.eval q + gradient r.eval (2 • p - q) = r.localGradientVec p := by
  have h2qball : 2 • p - q ∈ Metric.ball p ε := two_smul_sub_mem_ball hqball
  have h2q : ∀ L ∈ r.valleys ++ r.mountains, 2 • p - q ∉ affineZeroSet L := by
    intro L hL hmem₀
    have hmem : 2 * L p - L q = 0 := by
      rwa [mem_affineZeroSet_iff, continuousAffineMap_two_smul_sub] at hmem₀
    by_cases hpL : p ∈ affineZeroSet L
    · rw [mem_affineZeroSet_iff] at hpL
      apply hq L hL
      rw [mem_affineZeroSet_iff]
      linarith
    · exact hpL (hball L hL ⟨2 • p - q, hmem₀, h2qball⟩)
  have hd1 : HasGradientAt r.eval
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (hingeFDerivAt r q)) q :=
    (hasFDerivAt_hingeEval r hq).hasGradientAt
  have hd2 : HasGradientAt r.eval
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (hingeFDerivAt r (2 • p - q))) (2 • p - q) :=
    (hasFDerivAt_hingeEval r h2q).hasGradientAt
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd1.gradient, hd2.gradient, ← map_add, HingeRepr.localGradientVec]
  congr 1
  refine hingeFDerivAt_add_symm r p q fun L hL => ?_
  by_cases hpL : p ∈ affineZeroSet L
  · rw [mem_affineZeroSet_iff] at hpL
    rw [continuousAffineMap_two_smul_sub, hpL, mul_zero, zero_sub, signCoeff_neg,
      signCoeff_zero]
    ring
  · have hne : ∀ y ∈ Metric.ball p ε, L y ≠ 0 := fun y hy hy0 =>
      hpL (hball L hL ⟨y, hy0, hy⟩)
    have hpne : L p ≠ 0 := by simpa [mem_affineZeroSet_iff] using hpL
    rw [signCoeff_eq_on_ball L hqball hne hpne, signCoeff_eq_on_ball L h2qball hne hpne]
    ring

/-- Local gradient lemma: on any ball `Metric.ball p ε` whose intersecting valleys and mountains
all pass through `p`, the sum `gradient r.eval q + gradient r.eval (2 • p - q)` is equal to a
constant vector `γ` at all points `q ∈ Metric.ball p ε` off the valleys and mountains. -/
theorem HingeRepr.localGradient {d : ℕ} (r : HingeRepr (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hball : ∀ L ∈ r.valleys ++ r.mountains,
      (affineZeroSet L ∩ Metric.ball p ε).Nonempty → p ∈ affineZeroSet L) :
    ∃ γ : EuclideanSpace ℝ (Fin d), ∀ q ∈ Metric.ball p ε,
      (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
        DifferentiableAt ℝ r.eval q ∧ DifferentiableAt ℝ r.eval (2 • p - q) ∧
          gradient r.eval q + gradient r.eval (2 • p - q) = γ :=
  ⟨r.localGradientVec p, fun _ hqball hq => r.localGradient_apply p hball hqball hq⟩

/-- Global local-gradient identity when every valley and mountain passes through `p`: there
exists `γ` such that `gradient r.eval q + gradient r.eval (2 • p - q) = γ` for every `q` not
lying on any valley or mountain. -/
theorem HingeRepr.localGradient_global {d : ℕ} (r : HingeRepr (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d))
    (hp : ∀ L ∈ r.valleys ++ r.mountains, p ∈ affineZeroSet L) :
    ∃ γ : EuclideanSpace ℝ (Fin d), ∀ q : EuclideanSpace ℝ (Fin d),
      (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
        DifferentiableAt ℝ r.eval q ∧ DifferentiableAt ℝ r.eval (2 • p - q) ∧
          gradient r.eval q + gradient r.eval (2 • p - q) = γ := by
  refine ⟨r.localGradientVec p, fun q hq => ?_⟩
  have h2q : ∀ L ∈ r.valleys ++ r.mountains, 2 • p - q ∉ affineZeroSet L := by
    intro L hL hmem
    have hpL : L p = 0 := by simpa [mem_affineZeroSet_iff] using hp L hL
    rw [mem_affineZeroSet_iff, continuousAffineMap_two_smul_sub, hpL, mul_zero, zero_sub,
      neg_eq_zero] at hmem
    exact hq L hL hmem
  have hd1 : HasGradientAt r.eval
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (hingeFDerivAt r q)) q :=
    (hasFDerivAt_hingeEval r hq).hasGradientAt
  have hd2 : HasGradientAt r.eval
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (hingeFDerivAt r (2 • p - q))) (2 • p - q) :=
    (hasFDerivAt_hingeEval r h2q).hasGradientAt
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd1.gradient, hd2.gradient, ← map_add, HingeRepr.localGradientVec]
  congr 1
  refine hingeFDerivAt_add_symm r p q fun L hL => ?_
  have hpL : L p = 0 := by simpa [mem_affineZeroSet_iff] using hp L hL
  rw [continuousAffineMap_two_smul_sub, hpL, mul_zero, zero_sub, signCoeff_neg,
    signCoeff_zero]
  ring

private theorem contLinear_ne_zero_of_apply_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →ᴬ[ℝ] ℝ} (h0 : L 0 = 0) (hne : L ≠ 0) :
    L.contLinear ≠ 0 := by
  intro hlin
  apply hne
  ext x
  rw [continuousAffineMap_decomp L x, hlin]
  simp [h0]

private theorem dense_compl_affineZeroSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →ᴬ[ℝ] ℝ} (hlin : L.contLinear ≠ 0) :
    Dense (affineZeroSet L)ᶜ := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : L x = 0
  · have hex : ∃ v : E, L.contLinear v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hlin (ContinuousLinearMap.ext hall)
    obtain ⟨v, hv⟩ := hex
    let t : ℝ := ε / (2 * (‖v‖ + 1))
    have ht : 0 < t := by positivity
    refine ⟨x + t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    · rw [Set.mem_compl_iff, mem_affineZeroSet_iff]
      have hdecomp := continuousAffineMap_decomp L (x + t • v)
      have hx0 := continuousAffineMap_decomp L x
      rw [map_add L.contLinear, map_smul L.contLinear, smul_eq_mul] at hdecomp
      have hval : L (x + t • v) = t * L.contLinear v := by linarith
      rw [hval]
      exact mul_ne_zero ht.ne' hv
  · exact ⟨x, Metric.mem_ball_self hε, by simpa [mem_affineZeroSet_iff] using hx⟩

private theorem dense_compl_iUnion_affineZeroSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ls : List (E →ᴬ[ℝ] ℝ)) (hlin : ∀ L ∈ Ls, L.contLinear ≠ 0) :
    Dense {q : E | ∀ L ∈ Ls, q ∉ affineZeroSet L} := by
  induction Ls with
  | nil =>
    have heq : {q : E | ∀ L ∈ ([] : List (E →ᴬ[ℝ] ℝ)), q ∉ affineZeroSet L} = Set.univ := by
      ext q; simp
    rw [heq]
    exact dense_univ
  | cons L Ls ih =>
    have hL : L.contLinear ≠ 0 := hlin L List.mem_cons_self
    have hLs : ∀ M ∈ Ls, M.contLinear ≠ 0 := fun M hM => hlin M (List.mem_cons_of_mem L hM)
    have heq : {q : E | ∀ M ∈ L :: Ls, q ∉ affineZeroSet M} =
        (affineZeroSet L)ᶜ ∩ {q : E | ∀ M ∈ Ls, q ∉ affineZeroSet M} := by
      ext q; simp
    rw [heq]
    exact (dense_compl_affineZeroSet hL).inter_of_isOpen_left (ih hLs)
      (isOpen_compl_affineZeroSet L)

private theorem fderivList_apply_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ls : List (E →ᴬ[ℝ] ℝ)) (h0 : ∀ L ∈ Ls, L 0 = 0) (q : E) :
    fderivList Ls q q = (Ls.map fun L => |L q|).sum := by
  induction Ls with
  | nil => simp [fderivList]
  | cons L Ls ih =>
    have hL0 : L 0 = 0 := h0 L List.mem_cons_self
    have hLs0 : ∀ M ∈ Ls, M 0 = 0 := fun M hM => h0 M (List.mem_cons_of_mem L hM)
    have hLq : L.contLinear q = L q := by
      have hd := continuousAffineMap_decomp L q
      linarith
    simp only [fderivList, List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul] at ih ⊢
    rw [hLq, signCoeff_mul_self, ih hLs0]

private theorem hingeFDerivAt_apply_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : HingeRepr E) (hbase : r.base 0 = 0)
    (h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0) (q : E) :
    hingeFDerivAt r q q = r.eval q := by
  have hv : ∀ L ∈ r.valleys, L 0 = 0 := fun L h => h0 L (List.mem_append_left _ h)
  have hm : ∀ L ∈ r.mountains, L 0 = 0 := fun L h => h0 L (List.mem_append_right _ h)
  have hbase_q : r.base.contLinear q = r.base q := by
    have hd := continuousAffineMap_decomp r.base q
    linarith
  simp only [hingeFDerivAt, HingeRepr.eval_apply, sub_apply, add_apply]
  rw [hbase_q, fderivList_apply_self r.valleys hv q, fderivList_apply_self r.mountains hm q]

/-- A hinge representation whose base and absolute-value terms all vanish at `0` evaluates to a
degree-`1` positively homogeneous function. -/
theorem HingeRepr.isPositivelyHomogeneous_of_apply_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : HingeRepr E) (hbase : r.base 0 = 0)
    (h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0) :
    MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) r.eval := by
  rw [MeasureTheory.isPositivelyHomogeneous_iff]
  intro t ht x
  rw [Real.rpow_one]
  have haff : ∀ L : E →ᴬ[ℝ] ℝ, L 0 = 0 → L (t • x) = t * L x := fun L hL0 => by
    rw [continuousAffineMap_decomp L (t • x), continuousAffineMap_decomp L x, map_smul,
      smul_eq_mul, hL0]
    ring
  have hlist : ∀ Ls : List (E →ᴬ[ℝ] ℝ), (∀ L ∈ Ls, L 0 = 0) →
      (Ls.map fun L => |L (t • x)|).sum = t * (Ls.map fun L => |L x|).sum := by
    intro Ls hLs0
    induction Ls with
    | nil => simp
    | cons L Ls ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [haff L (hLs0 L List.mem_cons_self), abs_mul, abs_of_pos ht,
        ih (fun M hM => hLs0 M (List.mem_cons_of_mem L hM)), mul_add]
  have hv : ∀ L ∈ r.valleys, L 0 = 0 := fun L h => h0 L (List.mem_append_left _ h)
  have hm : ∀ L ∈ r.mountains, L 0 = 0 := fun L h => h0 L (List.mem_append_right _ h)
  simp only [HingeRepr.eval_apply]
  rw [haff r.base hbase, hlist r.valleys hv, hlist r.mountains hm]
  ring

/-- Stripping constant terms preserves the value of `r.base` at `0` when all valleys and mountains
vanish at `0`. -/
theorem HingeRepr.nonconst_base_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : HingeRepr E) (h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0) :
    r.nonconst.base 0 = r.base 0 := by
  have hv : ∀ L ∈ r.valleys, L 0 = 0 := fun L h => h0 L (List.mem_append_left _ h)
  have hm : ∀ L ∈ r.mountains, L 0 = 0 := fun L h => h0 L (List.mem_append_right _ h)
  have hev0 := r.eval_nonconst 0
  have hsum_zero : ∀ Ls : List (E →ᴬ[ℝ] ℝ), (∀ L ∈ Ls, L 0 = 0) →
      (Ls.map fun L => |L 0|).sum = 0 := by
    intro Ls hLs
    induction Ls with
    | nil => simp
    | cons L Ls ih =>
      simp [hLs L List.mem_cons_self, ih (fun M hM => hLs M (List.mem_cons_of_mem L hM))]
  have hv' : ∀ L ∈ r.nonconst.valleys, L 0 = 0 := fun L hL =>
    hv L (r.mem_nonconst_valleys_iff L |>.mp hL).1
  have hm' : ∀ L ∈ r.nonconst.mountains, L 0 = 0 := fun L hL =>
    hm L (r.mem_nonconst_mountains_iff L |>.mp hL).1
  simp only [HingeRepr.eval_apply, hsum_zero r.valleys hv, hsum_zero r.mountains hm,
    hsum_zero r.nonconst.valleys hv', hsum_zero r.nonconst.mountains hm', add_zero, sub_zero]
    at hev0
  exact hev0

/-- Stripping constant terms preserves vanishing at `0` on valleys and mountains. -/
theorem HingeRepr.nonconst_mem_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : HingeRepr E) (h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0) :
    ∀ L ∈ r.nonconst.valleys ++ r.nonconst.mountains, L 0 = 0 := by
  intro L hL
  rcases List.mem_append.mp hL with hL | hL
  · exact h0 L (List.mem_append_left _ (r.mem_nonconst_valleys_iff L |>.mp hL).1)
  · exact h0 L (List.mem_append_right _ (r.mem_nonconst_mountains_iff L |>.mp hL).1)

/-- Every valley or mountain remaining in `r.nonconst` is nonzero. -/
theorem HingeRepr.nonconst_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : HingeRepr E) :
    ∀ L ∈ r.nonconst.valleys ++ r.nonconst.mountains, L ≠ 0 := by
  intro L hL hzero
  rcases List.mem_append.mp hL with hL | hL
  · exact r.nonconst_valleys_contLinear_ne_zero hL
      (by rw [hzero, ContinuousAffineMap.zero_contLinear])
  · exact r.nonconst_mountains_contLinear_ne_zero hL
      (by rw [hzero, ContinuousAffineMap.zero_contLinear])

/-- Homogeneous antisymmetric difference identity: if `r.base 0 = 0`, every valley and mountain
vanishes at `0` and is nonzero, and `γ` is the local gradient vector at `0` on `Metric.ball 0 ε`
(`ε > 0`), then `r.eval x - r.eval (-x) = inner ℝ γ x` holds for every `x` (including points on
valleys and mountains, by continuity and density of the complement of the hyperplanes). -/
theorem HingeRepr.sub_neg_eq_inner_localGradient {d : ℕ}
    (r : HingeRepr (EuclideanSpace ℝ (Fin d))) (hbase : r.base 0 = 0)
    (h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0)
    (hne : ∀ L ∈ r.valleys ++ r.mountains, L ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {γ : EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ q ∈ Metric.ball 0 ε,
      (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
        gradient r.eval q + gradient r.eval (2 • 0 - q) = γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    r.eval x - r.eval (-x) = inner ℝ γ x := by
  have hhomog : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) r.eval :=
    r.isPositivelyHomogeneous_of_apply_zero hbase h0
  have hdense : Dense {q : EuclideanSpace ℝ (Fin d) |
      ∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L} :=
    dense_compl_iUnion_affineZeroSet (r.valleys ++ r.mountains)
      (fun L hL => contLinear_ne_zero_of_apply_zero (h0 L hL) (hne L hL))
  have heq_on : Set.EqOn (fun y : EuclideanSpace ℝ (Fin d) => r.eval y - r.eval (-y))
      (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ γ y)
      {q : EuclideanSpace ℝ (Fin d) | ∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L} := by
    intro q hq
    let t : ℝ := ε / (2 * (‖q‖ + 1))
    have ht : 0 < t := by positivity
    have htq_ball : t • q ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖q‖ + 1))]
      nlinarith [norm_nonneg q]
    have htq : ∀ L ∈ r.valleys ++ r.mountains, t • q ∉ affineZeroSet L := by
      intro L hL hmem
      rw [mem_affineZeroSet_iff] at hmem
      have hLq : L (t • q) = t * L q := by
        rw [continuousAffineMap_decomp L (t • q), continuousAffineMap_decomp L q, map_smul,
          smul_eq_mul, h0 L hL]
        ring
      rw [hLq] at hmem
      exact hq L hL (by simpa [mem_affineZeroSet_iff, ht.ne'] using hmem)
    have h2tq : ∀ L ∈ r.valleys ++ r.mountains, -(t • q) ∉ affineZeroSet L := by
      intro L hL hmem
      rw [mem_affineZeroSet_iff] at hmem
      have hLq : L (-(t • q)) = -L (t • q) := by
        rw [continuousAffineMap_decomp L (-(t • q)), continuousAffineMap_decomp L (t • q),
          map_neg, h0 L hL]
        ring
      rw [hLq, neg_eq_zero] at hmem
      exact htq L hL hmem
    have hd1 : HasGradientAt r.eval
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (hingeFDerivAt r (t • q))) (t • q) :=
      (hasFDerivAt_hingeEval r htq).hasGradientAt
    have hd2 : HasGradientAt r.eval
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (hingeFDerivAt r (-(t • q)))) (-(t • q)) :=
      (hasFDerivAt_hingeEval r h2tq).hasGradientAt
    have hgrad_sum : gradient r.eval (t • q) + gradient r.eval (-(t • q)) = γ := by
      simpa using hγ (t • q) htq_ball htq
    have hinner_tq : inner ℝ γ (t • q) = r.eval (t • q) - r.eval (-(t • q)) := by
      rw [← hgrad_sum, hd1.gradient, hd2.gradient, ← map_add,
        InnerProductSpace.toDual_symm_apply, add_apply]
      have h1 := hingeFDerivAt_apply_self r hbase h0 (t • q)
      have h2 := hingeFDerivAt_apply_self r hbase h0 (-(t • q))
      rw [map_neg] at h2
      linarith
    have hscaled : t * (r.eval q - r.eval (-q)) = t * inner ℝ γ q := by
      have hpos1 : r.eval (t • q) = t * r.eval q := by
        simpa [Real.rpow_one] using hhomog ht q
      have hpos2 : r.eval (-(t • q)) = t * r.eval (-q) := by
        rw [← smul_neg]
        simpa [Real.rpow_one] using hhomog ht (-q)
      have hlin : inner ℝ γ (t • q) = t * inner ℝ γ q := inner_smul_right γ q t
      linarith
    exact mul_left_cancel₀ ht.ne' hscaled
  have hcont1 : Continuous (fun y : EuclideanSpace ℝ (Fin d) => r.eval y - r.eval (-y)) :=
    r.continuous_eval.sub (r.continuous_eval.comp continuous_neg)
  have hcont2 : Continuous (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ γ y) :=
    continuous_const.inner continuous_id
  exact congrFun (hcont1.ext_on hdense hcont2 heq_on) x

/-- Homogeneous antisymmetric difference identity expressed directly with `r.localGradientVec 0`,
requiring no nonzero-hyperplane assumption because zero terms are stripped via `r.nonconst`. -/
theorem HingeRepr.sub_neg_eq_inner_localGradientVec {d : ℕ}
    (r : HingeRepr (EuclideanSpace ℝ (Fin d))) (hbase : r.base 0 = 0)
    (h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    r.eval x - r.eval (-x) = inner ℝ (r.localGradientVec 0) x := by
  let r' := r.nonconst
  have hbase' : r'.base 0 = 0 := by rw [r.nonconst_base_apply_zero h0, hbase]
  have h0' : ∀ L ∈ r'.valleys ++ r'.mountains, L 0 = 0 := r.nonconst_mem_apply_zero h0
  have hne' : ∀ L ∈ r'.valleys ++ r'.mountains, L ≠ 0 := r.nonconst_ne_zero
  have hvec : r'.localGradientVec 0 = r.localGradientVec 0 := by
    have hzero_list : ∀ Ls : List (EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ),
        (∀ L ∈ Ls, L 0 = 0) →
        (Ls.map fun L => ((2 : ℝ) * signCoeff (L 0)) • L.contLinear).sum = 0 := by
      intro Ls hLs
      induction Ls with
      | nil => simp
      | cons L Ls ih =>
        simp [hLs L List.mem_cons_self, signCoeff_zero,
          ih (fun M hM => hLs M (List.mem_cons_of_mem L hM))]
    have hv : ∀ L ∈ r.valleys, L 0 = 0 := fun L h => h0 L (List.mem_append_left _ h)
    have hm : ∀ L ∈ r.mountains, L 0 = 0 := fun L h => h0 L (List.mem_append_right _ h)
    have hv' : ∀ L ∈ r'.valleys, L 0 = 0 := fun L h => h0' L (List.mem_append_left _ h)
    have hm' : ∀ L ∈ r'.mountains, L 0 = 0 := fun L h => h0' L (List.mem_append_right _ h)
    simp only [HingeRepr.localGradientVec, localFDeriv]
    rw [hzero_list r'.valleys hv', hzero_list r'.mountains hm',
      hzero_list r.valleys hv, hzero_list r.mountains hm, r.nonconst_base_contLinear]
  have hball' : ∀ L ∈ r'.valleys ++ r'.mountains,
      (affineZeroSet L ∩ Metric.ball 0 1).Nonempty → 0 ∈ affineZeroSet L := by
    intro L hL _
    rw [mem_affineZeroSet_iff]
    exact h0' L hL
  have hγ' : ∀ q ∈ Metric.ball 0 1,
      (∀ L ∈ r'.valleys ++ r'.mountains, q ∉ affineZeroSet L) →
        gradient r'.eval q + gradient r'.eval (2 • 0 - q) = r'.localGradientVec 0 :=
    fun q hqball hq => (r'.localGradient_apply 0 hball' hqball hq).2.2
  have heq := r'.sub_neg_eq_inner_localGradient hbase' h0' hne' zero_lt_one hγ' x
  rw [← r.eval_nonconst x, ← r.eval_nonconst (-x), ← hvec]
  exact heq

end LocalGradient

section ErrataCounterexamplesAndRepairs

/-- Counterexample showing that `h(p) - h(-p) = 2 * inner ℝ γ p` fails in general for a
homogeneous hinge function with local gradient vector `γ` at `0`: for `d = 1` and `h(x) = x`, one
has `γ = 2` and `h(1) - h(-1) = 2 ≠ 4 = 2 * inner ℝ γ 1`. -/
theorem not_forall_sub_neg_eq_two_inner_localGradient :
    ¬ ∀ (d : ℕ) (r : HingeRepr (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
      (γ p : EuclideanSpace ℝ (Fin d)),
      r.base 0 = 0 →
      (∀ L ∈ r.valleys ++ r.mountains, L 0 = 0) →
      (∀ L ∈ r.valleys ++ r.mountains, L ≠ 0) →
      0 < ε →
      (∀ q ∈ Metric.ball 0 ε,
        (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
          gradient r.eval q + gradient r.eval (2 • 0 - q) = γ) →
      r.eval p - r.eval (-p) = 2 * inner ℝ γ p := by
  intro hall
  let L₀ : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).toContinuousAffineMap
  let r : HingeRepr (EuclideanSpace ℝ (Fin 1)) := ⟨L₀, [], []⟩
  let γ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  let p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hL₀_apply : ∀ x : EuclideanSpace ℝ (Fin 1), L₀ x = x 0 := fun x => by
    simp [L₀, PiLp.proj_apply]
  have hbase : r.base 0 = 0 := by simp [r, hL₀_apply]
  have h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0 := by simp [r]
  have hne : ∀ L ∈ r.valleys ++ r.mountains, L ≠ 0 := by simp [r]
  have hgrad_L₀ : ∀ q : EuclideanSpace ℝ (Fin 1),
      gradient r.eval q = EuclideanSpace.single 0 1 := by
    intro q
    have hd : HasFDerivAt r.eval L₀.contLinear q := by
      have heval : r.eval = (L₀ : EuclideanSpace ℝ (Fin 1) → ℝ) := by
        ext x; simp [r]
      rw [heval]
      exact L₀.hasFDerivAt
    rw [hd.hasGradientAt.gradient]
    ext i
    fin_cases i
    simp only [Fin.zero_eta, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm L₀.contLinear 0 =
        inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm L₀.contLinear)
          (EuclideanSpace.single 0 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hdual, InnerProductSpace.toDual_symm_apply]
    have hd0 := continuousAffineMap_decomp L₀ (EuclideanSpace.single 0 1)
    have hL1 : L₀ (EuclideanSpace.single 0 1) = 1 := by simp [hL₀_apply]
    have hL0 : L₀ 0 = 0 := by simp [hL₀_apply]
    linarith
  have hγ : ∀ q ∈ Metric.ball 0 1,
      (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
        gradient r.eval q + gradient r.eval (2 • 0 - q) = γ := by
    intro q _ _
    rw [hgrad_L₀ q, hgrad_L₀ (2 • 0 - q)]
    ext i; fin_cases i
    simp only [Fin.zero_eta, γ, EuclideanSpace.single, PiLp.single_apply, PiLp.add_apply,
      ↓reduceIte]
    norm_num
  have hcontra := hall 1 r 1 γ p hbase h0 hne zero_lt_one hγ
  have heval_p : r.eval p = 1 := by
    simp [r, hL₀_apply, p]
  have heval_negp : r.eval (-p) = -1 := by
    simp [r, hL₀_apply, p]
  have hinner : inner ℝ γ p = 2 := by
    dsimp [γ, p]
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [heval_p, heval_negp, hinner] at hcontra
  norm_num at hcontra

/-- Counterexample showing that `inner ℝ γ p = (h p + h (-p)) / 2` fails in general for a
homogeneous hinge function with local gradient vector `γ` at `0`: for `d = 1` and `h(x) = |x|`,
one has `γ = 0` and `inner ℝ γ 1 = 0 ≠ 1 = (h 1 + h (-1)) / 2`. -/
theorem not_forall_inner_localGradient_eq_add_div_two :
    ¬ ∀ (d : ℕ) (r : HingeRepr (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
      (γ p : EuclideanSpace ℝ (Fin d)),
      r.base 0 = 0 →
      (∀ L ∈ r.valleys ++ r.mountains, L 0 = 0) →
      (∀ L ∈ r.valleys ++ r.mountains, L ≠ 0) →
      0 < ε →
      (∀ q ∈ Metric.ball 0 ε,
        (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
          gradient r.eval q + gradient r.eval (2 • 0 - q) = γ) →
      inner ℝ γ p = (r.eval p + r.eval (-p)) / 2 := by
  intro hall
  let L₀ : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).toContinuousAffineMap
  let r : HingeRepr (EuclideanSpace ℝ (Fin 1)) := ⟨0, [L₀], []⟩
  let p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hL₀_apply : ∀ x : EuclideanSpace ℝ (Fin 1), L₀ x = x 0 := fun x => by
    simp [L₀, PiLp.proj_apply]
  have hbase : r.base 0 = 0 := by simp [r]
  have h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0 := by simp [r, hL₀_apply]
  have hne : ∀ L ∈ r.valleys ++ r.mountains, L ≠ 0 := by
    intro L hL hzero
    simp only [r, List.append_nil, List.mem_singleton] at hL
    have h1 : L₀ p = 1 := by simp [hL₀_apply, p]
    rw [← hL] at h1
    rw [hzero, ContinuousAffineMap.zero_apply] at h1
    exact zero_ne_one h1
  have hvec : r.localGradientVec 0 = 0 := by
    simp [HingeRepr.localGradientVec, localFDeriv, r, hL₀_apply, signCoeff_zero]
  have hball : ∀ L ∈ r.valleys ++ r.mountains,
      (affineZeroSet L ∩ Metric.ball 0 1).Nonempty → 0 ∈ affineZeroSet L := by
    intro L hL _
    rw [mem_affineZeroSet_iff]
    exact h0 L hL
  have hγ : ∀ q ∈ Metric.ball 0 1,
      (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
        gradient r.eval q + gradient r.eval (2 • 0 - q) = 0 := by
    intro q hqball hq
    exact (r.localGradient_apply 0 hball hqball hq).2.2.trans hvec
  have hcontra := hall 1 r 1 0 p hbase h0 hne zero_lt_one hγ
  have heval_p : r.eval p = 1 := by
    simp [r, hL₀_apply, p]
  have heval_negp : r.eval (-p) = 1 := by
    simp [r, hL₀_apply, p]
  rw [inner_zero_left, heval_p, heval_negp] at hcontra
  norm_num at hcontra

/-- If `h : E → ℝ` is continuous and `positivitySet h = C`, then `h` vanishes on `frontier C`. -/
theorem apply_eq_zero_of_mem_frontier_positivitySet {E : Type*} [TopologicalSpace E]
    {h : E → ℝ} (hh : Continuous h) {C : Set E}
    (hC : positivitySet h = C) {g : E} (hg : g ∈ frontier C) :
    h g = 0 := by
  have hopen : IsOpen C := by
    rw [← hC, positivitySet_def]
    exact isOpen_lt continuous_const hh
  rcases lt_trichotomy (h g) 0 with hneg | heq | hpos
  · obtain ⟨y, hyneg, hyC⟩ := mem_closure_iff.mp hg.1 {x | h x < 0}
      (isOpen_lt hh continuous_const) hneg
    rw [← hC, mem_positivitySet_iff] at hyC
    exact False.elim (lt_asymm hyneg hyC)
  · exact heq
  · have hgC : g ∈ C := by
      rw [← hC, mem_positivitySet_iff]
      exact hpos
    rw [← hopen.interior_eq] at hgC
    exact False.elim (hg.2 hgC)

/-- If `h : E → ℝ` is continuous and `positivitySet h = C`, then `h g = 0` and `h (-g) = 0` for
every `g ∈ symBoundary C`. -/
theorem apply_eq_zero_of_mem_symBoundary_positivitySet {E : Type*} [Neg E] [TopologicalSpace E]
    {h : E → ℝ} (hh : Continuous h) {C : Set E}
    (hC : positivitySet h = C) {g : E} (hg : g ∈ symBoundary C) :
    h g = 0 ∧ h (-g) = 0 := by
  obtain ⟨hg1, hg2⟩ := (mem_symBoundary_iff C g).mp hg
  exact ⟨apply_eq_zero_of_mem_frontier_positivitySet hh hC hg1,
    apply_eq_zero_of_mem_frontier_positivitySet hh hC hg2⟩

/-- For a homogeneous hinge representation `r` with positivity set `C`, the inner product of the
local gradient vector `γ` at `0` with any `g ∈ symBoundary C` vanishes (`inner ℝ γ g = 0`). -/
theorem inner_localGradient_eq_zero_of_mem_symBoundary {d : ℕ}
    {r : HingeRepr (EuclideanSpace ℝ (Fin d))} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : positivitySet r.eval = C) (hbase : r.base 0 = 0)
    (h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0)
    (hne : ∀ L ∈ r.valleys ++ r.mountains, L ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {γ : EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ q ∈ Metric.ball 0 ε,
      (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
        gradient r.eval q + gradient r.eval (2 • 0 - q) = γ)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ∈ symBoundary C) :
    inner ℝ γ g = 0 := by
  obtain ⟨hg0, hng0⟩ := apply_eq_zero_of_mem_symBoundary_positivitySet r.continuous_eval hC hg
  rw [← r.sub_neg_eq_inner_localGradient hbase h0 hne hε hγ g, hg0, hng0, sub_zero]

/-- For a homogeneous hinge representation `r` with positivity set `C`, the inner product of the
local gradient vector `γ` at `0` with any `v ∈ asymSet C` is strictly positive
(`0 < inner ℝ γ v`). -/
theorem inner_localGradient_pos_of_mem_asymSet {d : ℕ}
    {r : HingeRepr (EuclideanSpace ℝ (Fin d))} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : positivitySet r.eval = C) (hbase : r.base 0 = 0)
    (h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0)
    (hne : ∀ L ∈ r.valleys ++ r.mountains, L ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {γ : EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ q ∈ Metric.ball 0 ε,
      (∀ L ∈ r.valleys ++ r.mountains, q ∉ affineZeroSet L) →
        gradient r.eval q + gradient r.eval (2 • 0 - q) = γ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ asymSet C) :
    0 < inner ℝ γ v := by
  obtain ⟨hv1, hv2⟩ := (mem_asymSet_iff C v).mp hv
  have hv_pos : 0 < r.eval v := by
    simpa [← hC, mem_positivitySet_iff] using hv1
  have hnv_le : r.eval (-v) ≤ 0 := by
    have hnot : ¬ 0 < r.eval (-v) := by
      simpa [← hC, mem_positivitySet_iff] using hv2
    exact not_lt.mp hnot
  rw [← r.sub_neg_eq_inner_localGradient hbase h0 hne hε hγ v]
  linarith

end ErrataCounterexamplesAndRepairs

section LocalConeAndNecessity

private noncomputable def stripNonzeroAtZeroList {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    List (E →ᴬ[ℝ] ℝ) → (E →ᴬ[ℝ] ℝ) × List (E →ᴬ[ℝ] ℝ)
  | [] => (0, [])
  | L :: Ls => by
    classical
    let res := stripNonzeroAtZeroList Ls
    exact if 0 < L 0 then (L + res.1, res.2)
      else if L 0 < 0 then (-L + res.1, res.2)
      else (res.1, L :: res.2)

private theorem stripNonzeroAtZeroList_apply_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ls : List (E →ᴬ[ℝ] ℝ)) :
    ∀ L ∈ (stripNonzeroAtZeroList Ls).2, L 0 = 0 := by
  induction Ls with
  | nil => simp [stripNonzeroAtZeroList]
  | cons L Ls ih =>
    classical
    dsimp [stripNonzeroAtZeroList]
    split_ifs with h1 h2
    · exact ih
    · exact ih
    · have hL0 : L 0 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      intro M hM
      rcases List.mem_cons.mp hM with rfl | hM
      · exact hL0
      · exact ih M hM

private theorem stripNonzeroAtZeroList_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ls : List (E →ᴬ[ℝ] ℝ)) :
    ∀ᶠ v in 𝓝 (0 : E),
      (stripNonzeroAtZeroList Ls).1 v + ((stripNonzeroAtZeroList Ls).2.map fun M => |M v|).sum =
        (Ls.map fun M => |M v|).sum := by
  induction Ls with
  | nil =>
    filter_upwards with v
    simp [stripNonzeroAtZeroList]
  | cons L Ls ih =>
    classical
    dsimp [stripNonzeroAtZeroList]
    split_ifs with h1 h2
    · filter_upwards [ih, (isOpen_lt continuous_const L.continuous).mem_nhds h1] with v hv hLv
      simp only [ContinuousAffineMap.add_apply, List.map_cons, List.sum_cons, abs_of_pos hLv]
      linarith
    · filter_upwards [ih, (isOpen_lt L.continuous continuous_const).mem_nhds h2] with v hv hLv
      simp only [ContinuousAffineMap.add_apply, ContinuousAffineMap.neg_apply,
        List.map_cons, List.sum_cons, abs_of_neg hLv]
      linarith
    · filter_upwards [ih] with v hv
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- If `P` is a polytopal positivity set and `localCone P q` is neither empty nor `Set.univ`,
then `localCone P q` is the positivity set of a homogeneous hinge representation whose base and
all valley and mountain affine maps vanish at `0`. -/
theorem IsPositivitySet.exists_homog_hingeRepr_localCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hpos : IsPositivitySet P) (hP : IsPolytopalSet P) (q : E)
    (hne_empty : localCone P q ≠ ∅) (hne_univ : localCone P q ≠ Set.univ) :
    ∃ r : HingeRepr E, r.base 0 = 0 ∧ (∀ L ∈ r.valleys ++ r.mountains, L 0 = 0) ∧
      positivitySet r.eval = localCone P q := by
  obtain ⟨h₀, hh₀, hPeq⟩ := (isPositivitySet_iff P).mp hpos
  obtain ⟨r₀, rfl⟩ := (isHingeFunction_iff_hingeRepr h₀).mp hh₀
  obtain ⟨ε, hε, _, _, hinter, _⟩ := hP.exists_ball_localCone q
  let shift : E →ᴬ[ℝ] E := ContinuousAffineMap.const ℝ E q + ContinuousAffineMap.id ℝ E
  let r₁ : HingeRepr E := r₀.comp shift
  let sv := stripNonzeroAtZeroList r₁.valleys
  let sm := stripNonzeroAtZeroList r₁.mountains
  let r₂ : HingeRepr E := ⟨r₁.base + sv.1 - sm.1, sv.2, sm.2⟩
  have hr₂_zero : ∀ L ∈ r₂.valleys ++ r₂.mountains, L 0 = 0 := by
    intro L hL
    rcases List.mem_append.mp hL with hL | hL
    · exact stripNonzeroAtZeroList_apply_zero r₁.valleys L hL
    · exact stripNonzeroAtZeroList_apply_zero r₁.mountains L hL
  have hev_eval : ∀ᶠ v in 𝓝 (0 : E), r₂.eval v = r₀.eval (q + v) := by
    filter_upwards [stripNonzeroAtZeroList_eventuallyEq r₁.valleys,
      stripNonzeroAtZeroList_eventuallyEq r₁.mountains] with v hvv hvm
    have hr₁ : r₁.eval v = r₀.eval (q + v) := by
      dsimp only [r₁]
      rw [HingeRepr.eval_comp]
      simp [shift]
    rw [← hr₁]
    simp only [r₂, HingeRepr.eval_apply, ContinuousAffineMap.sub_apply,
      ContinuousAffineMap.add_apply]
    linarith
  have hr₂_eval_zero : r₂.eval 0 = r₂.base 0 := by
    have hsum_zero : ∀ Ls : List (E →ᴬ[ℝ] ℝ), (∀ L ∈ Ls, L 0 = 0) →
        (Ls.map fun L => |L 0|).sum = 0 := by
      intro Ls hLs
      induction Ls with
      | nil => simp
      | cons L Ls ih =>
        simp [hLs L List.mem_cons_self, ih (fun M hM => hLs M (List.mem_cons_of_mem L hM))]
    have hv : ∀ L ∈ r₂.valleys, L 0 = 0 := fun L h => hr₂_zero L (List.mem_append_left _ h)
    have hm : ∀ L ∈ r₂.mountains, L 0 = 0 := fun L h => hr₂_zero L (List.mem_append_right _ h)
    simp [HingeRepr.eval_apply, hsum_zero r₂.valleys hv, hsum_zero r₂.mountains hm]
  rcases lt_trichotomy (r₂.base 0) 0 with hneg | hbase0 | hpos0
  · exfalso
    have hev_neg : ∀ᶠ v in 𝓝 (0 : E), r₀.eval (q + v) < 0 := by
      filter_upwards [hev_eval,
        (isOpen_lt r₂.continuous_eval continuous_const).mem_nhds (hr₂_eval_zero ▸ hneg)] with
        v hv1 hv2
      linarith
    obtain ⟨δ, hδ, hball_neg⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev_neg
    apply hne_empty
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    let η : ℝ := min ε δ
    have hη : 0 < η := lt_min hε hδ
    let t : ℝ := η / (2 * (‖v‖ + 1))
    have ht : 0 < t := by positivity
    have htv_ball : t • v ∈ Metric.ball 0 η := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have htv_eps : t • v ∈ Metric.ball 0 ε :=
      Metric.ball_subset_ball (min_le_left _ _) htv_ball
    have htv_delta : t • v ∈ Metric.ball 0 δ :=
      Metric.ball_subset_ball (min_le_right _ _) htv_ball
    have htv_cone : t • v ∈ localCone P q ∩ Metric.ball 0 ε :=
      ⟨(isCone_localCone P q).smul hv ht, htv_eps⟩
    rw [hinter] at htv_cone
    have hqtv_pos : 0 < r₀.eval (q + t • v) := by
      simpa [← hPeq, mem_positivitySet_iff] using htv_cone.2
    exact lt_asymm hqtv_pos (hball_neg htv_delta)
  · refine ⟨r₂, hbase0, hr₂_zero, ?_⟩
    have hhomog : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) r₂.eval :=
      r₂.isPositivelyHomogeneous_of_apply_zero hbase0 hr₂_zero
    obtain ⟨δ, hδ, hball_eq⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev_eval
    let η : ℝ := min ε δ
    have hη : 0 < η := lt_min hε hδ
    ext v
    rw [mem_positivitySet_iff]
    let t : ℝ := η / (2 * (‖v‖ + 1))
    have ht : 0 < t := by positivity
    have htv_ball : t • v ∈ Metric.ball 0 η := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have htv_eps : t • v ∈ Metric.ball 0 ε :=
      Metric.ball_subset_ball (min_le_left _ _) htv_ball
    have htv_delta : t • v ∈ Metric.ball 0 δ :=
      Metric.ball_subset_ball (min_le_right _ _) htv_ball
    have htv_iff : t • v ∈ localCone P q ↔ 0 < r₂.eval (t • v) := by
      have h1 : t • v ∈ localCone P q ↔ t • v ∈ localCone P q ∩ Metric.ball 0 ε :=
        ⟨fun h => ⟨h, htv_eps⟩, fun h => h.1⟩
      rw [h1, hinter]
      simp only [Set.mem_ofPred_eq, htv_eps, true_and, ← hPeq, mem_positivitySet_iff,
        hball_eq htv_delta]
    constructor
    · intro hv_pos
      have htv_pos : 0 < r₂.eval (t • v) := by
        rw [hhomog ht v, Real.rpow_one]
        exact mul_pos ht hv_pos
      have hcone := htv_iff.mpr htv_pos
      simpa [inv_smul_smul₀ ht.ne'] using (isCone_localCone P q).smul hcone (inv_pos.mpr ht)
    · intro hv_cone
      have htv_pos : 0 < r₂.eval (t • v) := htv_iff.mp ((isCone_localCone P q).smul hv_cone ht)
      rw [hhomog ht v, Real.rpow_one] at htv_pos
      exact (mul_pos_iff_of_pos_left ht).mp htv_pos
  · exfalso
    have hev_pos : ∀ᶠ v in 𝓝 (0 : E), 0 < r₀.eval (q + v) := by
      filter_upwards [hev_eval,
        (isOpen_lt continuous_const r₂.continuous_eval).mem_nhds (hr₂_eval_zero ▸ hpos0)] with
        v hv1 hv2
      linarith
    obtain ⟨δ, hδ, hball_pos⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev_pos
    apply hne_univ
    rw [Set.eq_univ_iff_forall]
    intro v
    let η : ℝ := min ε δ
    have hη : 0 < η := lt_min hε hδ
    let t : ℝ := η / (2 * (‖v‖ + 1))
    have ht : 0 < t := by positivity
    have htv_ball : t • v ∈ Metric.ball 0 η := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have htv_eps : t • v ∈ Metric.ball 0 ε :=
      Metric.ball_subset_ball (min_le_left _ _) htv_ball
    have htv_delta : t • v ∈ Metric.ball 0 δ :=
      Metric.ball_subset_ball (min_le_right _ _) htv_ball
    have hqtv_P : q + t • v ∈ P := by
      rw [← hPeq, mem_positivitySet_iff]
      exact hball_pos htv_delta
    have htv_cone : t • v ∈ localCone P q := by
      have hmem : t • v ∈ {w ∈ Metric.ball 0 ε | q + w ∈ P} := ⟨htv_eps, hqtv_P⟩
      rw [← hinter] at hmem
      exact hmem.1
    simpa [inv_smul_smul₀ ht.ne'] using (isCone_localCone P q).smul htv_cone (inv_pos.mpr ht)

/-- The local cone `localCone P q` of any polytopal positivity set `P` at any point `q` is
itself a positivity set. -/
theorem IsPositivitySet.isPositivitySet_localCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hpos : IsPositivitySet P) (hP : IsPolytopalSet P) (q : E) :
    IsPositivitySet (localCone P q) := by
  rw [isPositivitySet_iff]
  by_cases hemp : localCone P q = ∅
  · rw [hemp]
    exact ⟨0, isHingeFunction_zero, by ext x; simp⟩
  · by_cases huniv : localCone P q = Set.univ
    · rw [huniv]
      exact ⟨fun _ => 1, isHingeFunction_const 1, by ext x; simp⟩
    · obtain ⟨r, _, _, heq⟩ := hpos.exists_homog_hingeRepr_localCone hP q hemp huniv
      exact ⟨r.eval, r.isHingeFunction_eval, heq⟩

/-- Local necessary condition for positivity sets: if `P ⊆ EuclideanSpace ℝ (Fin d)` is a
polytopal set and there exists `q` such that `Submodule.span ℝ (symBoundary (localCone P q))`
intersects `convexHull ℝ (asymSet (localCone P q))`, then `P` cannot be a positivity set. -/
theorem not_isPositivitySet_of_span_symBoundary_inter_convexHull_nonempty
    {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytopalSet P)
    (q : EuclideanSpace ℝ (Fin d))
    (hne : ((Submodule.span ℝ (symBoundary (localCone P q)) :
        Set (EuclideanSpace ℝ (Fin d))) ∩
      convexHull ℝ (asymSet (localCone P q))).Nonempty) :
    ¬ IsPositivitySet P := by
  intro hpos
  let C := localCone P q
  obtain ⟨α, hα_span, hα_conv⟩ := hne
  have hC_ne_empty : C ≠ ∅ := by
    intro hemp
    have hconv_empty : convexHull ℝ (asymSet C) = ∅ := by
      simp [hemp]
    rw [hconv_empty] at hα_conv
    exact Set.notMem_empty α hα_conv
  have hC_ne_univ : C ≠ Set.univ := by
    intro huniv
    have hconv_empty : convexHull ℝ (asymSet C) = ∅ := by
      simp [huniv]
    rw [hconv_empty] at hα_conv
    exact Set.notMem_empty α hα_conv
  obtain ⟨r₀, hbase₀, h0₀, heq₀⟩ :=
    hpos.exists_homog_hingeRepr_localCone hP q hC_ne_empty hC_ne_univ
  let r := r₀.nonconst
  have hbase : r.base 0 = 0 := by rw [r₀.nonconst_base_apply_zero h0₀, hbase₀]
  have h0 : ∀ L ∈ r.valleys ++ r.mountains, L 0 = 0 := r₀.nonconst_mem_apply_zero h0₀
  have hne_L : ∀ L ∈ r.valleys ++ r.mountains, L ≠ 0 := r₀.nonconst_ne_zero
  have heq : positivitySet r.eval = C := by simpa [r, r₀.nonconst_eval] using heq₀
  have hball : ∀ L ∈ r.valleys ++ r.mountains,
      (affineZeroSet L ∩ Metric.ball 0 1).Nonempty → 0 ∈ affineZeroSet L := by
    intro L hL _
    rw [mem_affineZeroSet_iff]
    exact h0 L hL
  obtain ⟨γ, hγ⟩ := r.localGradient 0 hball
  have hγ_only : ∀ q' ∈ Metric.ball 0 1,
      (∀ L ∈ r.valleys ++ r.mountains, q' ∉ affineZeroSet L) →
        gradient r.eval q' + gradient r.eval (2 • 0 - q') = γ :=
    fun q' hqball hq' => (hγ q' hqball hq').2.2
  obtain ⟨ι, _, w, v, hw_nonneg, hw_sum, hv_mem, hv_eq⟩ :=
    mem_convexHull_iff_exists_fintype.mp hα_conv
  have hpos_inner : 0 < inner ℝ γ α := by
    rw [← hv_eq, inner_sum]
    simp_rw [inner_smul_right]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * inner ℝ γ (v i) := by
      intro i _
      have hv_pos := inner_localGradient_pos_of_mem_asymSet heq hbase h0 hne_L zero_lt_one
        hγ_only (hv_mem i)
      exact mul_nonneg (hw_nonneg i) hv_pos.le
    have hex_pos : ∃ i ∈ (Finset.univ : Finset ι), 0 < w i * inner ℝ γ (v i) := by
      by_contra hall_nonpos
      push Not at hall_nonpos
      have hw0 : ∀ i : ι, w i = 0 := by
        intro i
        have hv_pos := inner_localGradient_pos_of_mem_asymSet heq hbase h0 hne_L zero_lt_one
          hγ_only (hv_mem i)
        have hle := hall_nonpos i (Finset.mem_univ i)
        have hge := hnonneg i (Finset.mem_univ i)
        rcases mul_eq_zero.mp (le_antisymm hle hge) with hw | hinner0
        · exact hw
        · exact False.elim (hv_pos.ne' hinner0)
      simp [hw0] at hw_sum
    exact Finset.sum_pos' hnonneg hex_pos
  obtain ⟨n, f, g, hg_eq⟩ := Submodule.mem_span_set'.mp hα_span
  have hzero_inner : inner ℝ γ α = 0 := by
    rw [← hg_eq, inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right,
      inner_localGradient_eq_zero_of_mem_symBoundary heq hbase h0 hne_L zero_lt_one hγ_only
        (g j).2,
      mul_zero]
  linarith

/-- Necessity direction of the cone characterization: if `C ⊆ EuclideanSpace ℝ (Fin d)` is a
polytopal cone that is the positivity set of a hinge function, then
`Submodule.span ℝ (symBoundary C) ∩ convexHull ℝ (asymSet C) = ∅`. -/
theorem IsPositivitySet.span_symBoundary_inter_convexHull_eq_empty
    {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsPolytopalCone C)
    (hpos : IsPositivitySet C) :
    (Submodule.span ℝ (symBoundary C) : Set (EuclideanSpace ℝ (Fin d))) ∩
      convexHull ℝ (asymSet C) = ∅ := by
  obtain ⟨hC_poly, hC_cone⟩ := (isPolytopalCone_iff C).mp hC
  rw [Set.eq_empty_iff_forall_notMem]
  intro α hα
  have hα' : α ∈ (Submodule.span ℝ (symBoundary (localCone C 0)) :
      Set (EuclideanSpace ℝ (Fin d))) ∩ convexHull ℝ (asymSet (localCone C 0)) := by
    rwa [hC_cone.localCone_zero_eq]
  exact not_isPositivitySet_of_span_symBoundary_inter_convexHull_nonempty hC_poly 0 ⟨α, hα'⟩ hpos

end LocalConeAndNecessity

end Papers.arxiv_2503_13512
