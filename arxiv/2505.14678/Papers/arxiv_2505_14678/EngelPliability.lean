module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2505_14678.EngelInstance
public import Papers.arxiv_2505_14678.Pliability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classification of Pliable Horizontal Directions in the Engel Group

This module formalizes the classification of pliable horizontal vectors in the Engel group
`EngelGroup` from Gareth Speight and Scott Zimmerman, *Directional Pliability, Whitney Extension,
and Lusin Approximation for Curves in Carnot Groups* (`arXiv:2505.14678v1`), under standard Lean
axioms.

In second-kind exponential coordinates on `EngelGroup`, a horizontal vector
`V = a X₁ + b X₂` (`engelHorVec a b`) is pliable if and only if either `a ≠ 0` or `a = b = 0`:

* For `a = b = 0`, the zero vector is pliable via smooth horizontal commutator reachability on
  `[0, 1/2]` combined with a quadratic horizontal velocity ramp on `[1/2, 1]`.
* For `a ≠ 0`, polynomial horizontal perturbations yield a smooth endpoint-jet map whose Jacobian
  at `0` is nonsingular (the four-parameter endpoint map `engelEndpointMap a b` has Jacobian
  determinant `a ^ 3 / 172800`), so the inverse function theorem provides open endpoint-jet
  reachability with arbitrarily small horizontal velocity perturbation.
* For `a = 0` and `b ≠ 0`, any $C^1_H$ curve starting at `1` whose horizontal velocity stays within
  `|b| / 2` of `b X₂` has $\dot{\gamma}_4(t) = \frac{1}{2} \gamma_1(t)^2 \dot{\gamma}_2(t)$ of the
  same sign as `b`, obstructing reachability of points `(0, b, 0, d)` where `d` has sign opposite
  to `b`.

In particular, every horizontal vector outside $\mathrm{span}\{X_2\}$ is pliable, whereas `X₂` is
not pliable, so `EngelGroup` is not a pliable Carnot group.

## Main declarations

* `Papers.«arxiv-2505.14678».engelHorVec`, `engelHorVec_apply_zero`, `engelHorVec_apply_one`,
  `engelSecondExp_symm_exp_eq_horizontalEmbed_engelHorVec`: coordinate representation of
  $a X_1 + b X_2 \in V_1$ and compatibility with `NilpotentBCHGroup.exp`.
* `Papers.«arxiv-2505.14678».engelEndpointMap`, `engelEndpointMap_zero`,
  `engelEndpointMap_coords_eq_integral`, `engelEndpointJacobian`,
  `fderiv_coords_engelEndpointMap_zero`, `det_engelEndpointJacobian`: the four-parameter horizontal
  endpoint map $F(c, d_1, d_2, d_3)$ and its Jacobian determinant $a^3 / 172800$.
* `Papers.«arxiv-2505.14678».isPliableVector_engelHorVec_iff`,
  `Papers.«arxiv-2505.14678».isPliableVector_engel_iff`: complete classification of pliable
  horizontal directions in `EngelGroup`.
* `Papers.«arxiv-2505.14678».isPliableVector_of_notMem_span_engelX2`: pliability on the open dense
  cone $V_1 \setminus \mathrm{span}\{X_2\}$.
* `Papers.«arxiv-2505.14678».not_isPliableGroup_engelGroup`: `EngelGroup` is not a pliable Carnot
  group.

## Source correspondence

* `main.tex` (`arXiv:2505.14678v1`):
  * Section 2.3 (line 450, non-pliability of the Engel group): `not_isPliableGroup_engelGroup`.
  * Section 4, Theorem 4.1 (`\label{t-engel}`, lines 1020--1108): `engelHorVec`,
    `engelEndpointMap`, `det_engelEndpointJacobian`, `isPliableVector_zero_engelGroup`,
    `isPliableVector_engelHorVec_of_ne_zero`, `not_isPliableVector_engelHorVec_zero_of_ne_zero`,
    `isPliableVector_engelHorVec_iff`, `isPliableVector_engel_iff`.
  * Section 4, line 1110 ($V_1 \setminus \mathrm{span}\{X_2\}$): `mem_span_engelX2_iff`,
    `isPliableVector_of_notMem_span_engelX2`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix NNReal Topology

namespace Papers.arxiv_2505_14678

/-! ### 1. Horizontal Vector Coordinates on `EngelGroup` -/

/-- Horizontal vector `a X₁ + b X₂` in the horizontal layer `EuclideanSpace ℝ (Fin 2)` of
`EngelGroup`. -/
@[expose]
def engelHorVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Definitional unfolding of `engelHorVec`. -/
theorem engelHorVec_def (a b : ℝ) : engelHorVec a b = WithLp.toLp 2 ![a, b] := rfl

/-- First coordinate `(engelHorVec a b) 0 = a`. -/
@[simp, grind =] theorem engelHorVec_apply_zero (a b : ℝ) : engelHorVec a b 0 = a := rfl

/-- Second coordinate `(engelHorVec a b) 1 = b`. -/
@[simp, grind =] theorem engelHorVec_apply_one (a b : ℝ) : engelHorVec a b 1 = b := rfl

/-- Zero horizontal vector `engelHorVec 0 0 = 0`. -/
@[simp, grind =]
theorem engelHorVec_zero_zero : engelHorVec 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Coordinate reconstruction `V = engelHorVec (V 0) (V 1)` for any horizontal vector `V`. -/
theorem engelHorVec_eta (V : EuclideanSpace ℝ (Fin 2)) : engelHorVec (V 0) (V 1) = V := by
  ext i; fin_cases i <;> rfl

/-- Euclidean norm formula `‖engelHorVec a b‖ = √(a² + b²)`. -/
theorem norm_engelHorVec (a b : ℝ) : ‖engelHorVec a b‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Compatibility between `NilpotentBCHGroup.exp (a • engelX1 + b • engelX2)` in second exponential
coordinates and `CarnotGroup.horizontalEmbed (engelHorVec a b)` on `EngelGroup`. -/
theorem engelSecondExp_symm_exp_eq_horizontalEmbed_engelHorVec (a b : ℝ) :
    engelSecondExpMulEquiv.symm
        (TauCeti.NilpotentBCHGroup.exp (a • engelX1 + b • engelX2)) =
      CarnotGroup.horizontalEmbed (G := EngelGroup) (engelHorVec a b) := by
  rw [engel_horizontalEmbed_eq_secondExp, engelHorVec_apply_zero, engelHorVec_apply_one]

/-! ### 2. Smooth Horizontal Curves on `ℝ` and Sequential Group Multiplication -/

private structure SmoothHorEngelCurve where
  toFun : ℝ → EngelGroup
  u₁ : ℝ → ℝ
  u₂ : ℝ → ℝ
  continuous_u₁ : Continuous u₁
  continuous_u₂ : Continuous u₂
  hasDerivAt_a : ∀ t, HasDerivAt (fun s ↦ (toFun s).a) (u₁ t) t
  hasDerivAt_b : ∀ t, HasDerivAt (fun s ↦ (toFun s).b) (u₂ t) t
  hasDerivAt_c : ∀ t, HasDerivAt (fun s ↦ (toFun s).c) ((toFun t).a * u₂ t) t
  hasDerivAt_d : ∀ t, HasDerivAt (fun s ↦ (toFun s).d) ((1 / 2 : ℝ) * (toFun t).a ^ 2 * u₂ t) t

namespace SmoothHorEngelCurve

private theorem hasDerivAt_coords (γ : SmoothHorEngelCurve) (t : ℝ) :
    HasDerivAt (HomogeneousGroup.coords ∘ γ.toFun)
      (CarnotGroup.leftTransDiff (G := EngelGroup)
        (HomogeneousGroup.coords (γ.toFun t)) (engelHorVec (γ.u₁ t) (γ.u₂ t))) t := by
  rw [engel_leftTransDiff_apply, hasDerivAt_pi]
  intro i; fin_cases i
  exacts [γ.hasDerivAt_a t, γ.hasDerivAt_b t, γ.hasDerivAt_c t, γ.hasDerivAt_d t]

private theorem continuous_toFun (γ : SmoothHorEngelCurve) : Continuous γ.toFun := by
  have hdiff : Differentiable ℝ (HomogeneousGroup.coords ∘ γ.toFun) :=
    fun t ↦ (γ.hasDerivAt_coords t).differentiableAt
  have hc : γ.toFun = HomogeneousGroup.coords.symm ∘ (HomogeneousGroup.coords ∘ γ.toFun) :=
    funext fun t ↦ (HomogeneousGroup.coords.symm_apply_apply (γ.toFun t)).symm
  rw [hc]; exact HomogeneousGroup.coords.symm.continuous.comp hdiff.continuous

private theorem continuous_vel (γ : SmoothHorEngelCurve) :
    Continuous (fun t ↦ engelHorVec (γ.u₁ t) (γ.u₂ t)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [γ.continuous_u₁, γ.continuous_u₂])

private def toC1HorizontalCurve (γ : SmoothHorEngelCurve) : C1HorizontalCurve EngelGroup 0 1 where
  toContinuousMap := ⟨fun t ↦ γ.toFun t.1, γ.continuous_toFun.comp continuous_subtype_val⟩
  deriv := ⟨fun t ↦ engelHorVec (γ.u₁ t.1) (γ.u₂ t.1), γ.continuous_vel.comp continuous_subtype_val⟩
  hasPansuDeriv' _ t := by
    let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ engelHorVec (γ.u₁ s) (γ.u₂ s)
    have hdiff_coords : Differentiable ℝ (HomogeneousGroup.coords ∘ γ.toFun) :=
      fun s ↦ (γ.hasDerivAt_coords s).differentiableAt
    have hcd_one : ContDiff ℝ 1 (HomogeneousGroup.coords ∘ γ.toFun) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨hdiff_coords, ?_⟩
      rw [show deriv (HomogeneousGroup.coords ∘ γ.toFun) =
          fun s ↦ CarnotGroup.leftTransDiff (G := EngelGroup)
            (HomogeneousGroup.coords (γ.toFun s)) (V s) from
        funext fun s ↦ (γ.hasDerivAt_coords s).deriv]
      exact Continuous.clm_apply
        ((CarnotGroup.contDiff_leftTransDiff (G := EngelGroup)).continuous.comp
          hdiff_coords.continuous) γ.continuous_vel
    have hc1h : IsC1Horizontal (Icc 0 1) γ.toFun :=
      ⟨hcd_one.contDiffOn, fun s _ ↦ ⟨V s, (γ.hasDerivAt_coords s).hasDerivWithinAt⟩⟩
    have hint_ne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
      rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one
    obtain ⟨W, _, hW⟩ := (isC1Horizontal_iff_exists_continuous_pansuDeriv
      (convex_Icc 0 1) hint_ne γ.toFun).mp hc1h
    have hu := uniqueDiffOn_Icc zero_lt_one t.1 t.2
    have hWV : W t.1 = V t.1 :=
      injective_leftTransDiff (HomogeneousGroup.coords (γ.toFun t.1))
        (((hW t.1 t.2).hasDerivWithinAt_coords.derivWithin hu).symm.trans
          ((γ.hasDerivAt_coords t.1).hasDerivWithinAt.derivWithin hu))
    have hp : HasCurvePansuDerivWithinAt γ.toFun (V t.1) (Icc 0 1) t.1 := hWV ▸ hW t.1 t.2
    rw [hasCurvePansuDerivWithinAt_def] at hp ⊢
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s ⟨hs, _⟩
    dsimp only [ContinuousMap.coe_mk, V]
    have hs_cl : max (0 : ℝ) (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
    have ht_cl : max (0 : ℝ) (min 1 t.1) = t.1 := by rw [min_eq_right t.2.2, max_eq_right t.2.1]
    simp_rw [hs_cl, ht_cl]

private theorem toC1HorizontalCurve_apply (γ : SmoothHorEngelCurve) (t : Icc (0 : ℝ) 1) :
    γ.toC1HorizontalCurve.toContinuousMap t = γ.toFun t.1 := rfl

private theorem toC1HorizontalCurve_deriv (γ : SmoothHorEngelCurve) (t : Icc (0 : ℝ) 1) :
    γ.toC1HorizontalCurve.deriv t = engelHorVec (γ.u₁ t.1) (γ.u₂ t.1) := rfl

private def compAffine (γ : SmoothHorEngelCurve) (m q : ℝ) : SmoothHorEngelCurve :=
  have haff (t : ℝ) : HasDerivAt (fun s : ℝ ↦ m * s + q) m t := by
    simpa using ((hasDerivAt_id t).const_mul m).add_const q
  { toFun t := γ.toFun (m * t + q)
    u₁ t := m * γ.u₁ (m * t + q)
    u₂ t := m * γ.u₂ (m * t + q)
    continuous_u₁ := continuous_const.mul
      (γ.continuous_u₁.comp ((continuous_const.mul continuous_id).add continuous_const))
    continuous_u₂ := continuous_const.mul
      (γ.continuous_u₂.comp ((continuous_const.mul continuous_id).add continuous_const))
    hasDerivAt_a t := by
      have h := (γ.hasDerivAt_a (m * t + q)).comp t (haff t); exact h.congr_deriv (by ring)
    hasDerivAt_b t := by
      have h := (γ.hasDerivAt_b (m * t + q)).comp t (haff t); exact h.congr_deriv (by ring)
    hasDerivAt_c t := by
      have h := (γ.hasDerivAt_c (m * t + q)).comp t (haff t); exact h.congr_deriv (by ring)
    hasDerivAt_d t := by
      have h := (γ.hasDerivAt_d (m * t + q)).comp t (haff t); exact h.congr_deriv (by ring) }

private def mulLeft (g : EngelGroup) (γ : SmoothHorEngelCurve) : SmoothHorEngelCurve where
  toFun t := g * γ.toFun t
  u₁ := γ.u₁
  u₂ := γ.u₂
  continuous_u₁ := γ.continuous_u₁
  continuous_u₂ := γ.continuous_u₂
  hasDerivAt_a t := (γ.hasDerivAt_a t).const_add g.a
  hasDerivAt_b t := (γ.hasDerivAt_b t).const_add g.b
  hasDerivAt_c t := by
    change HasDerivAt (fun s ↦ g.c + (γ.toFun s).c + g.a * (γ.toFun s).b)
      ((g.a + (γ.toFun t).a) * γ.u₂ t) t
    exact (((γ.hasDerivAt_c t).const_add g.c).add
      ((γ.hasDerivAt_b t).const_mul g.a)).congr_deriv (by ring)
  hasDerivAt_d t := by
    change HasDerivAt
      (fun s ↦ g.d + (γ.toFun s).d + g.a * (γ.toFun s).c + (1 / 2 : ℝ) * g.a ^ 2 * (γ.toFun s).b)
      ((1 / 2 : ℝ) * (g.a + (γ.toFun t).a) ^ 2 * γ.u₂ t) t
    exact ((((γ.hasDerivAt_d t).const_add g.d).add ((γ.hasDerivAt_c t).const_mul g.a)).add
      ((γ.hasDerivAt_b t).const_mul ((1 / 2 : ℝ) * g.a ^ 2))).congr_deriv (by ring)

private def seqMul (α β : SmoothHorEngelCurve) (T : ℝ)
    (hα : ∀ t, T ≤ t → α.u₁ t = 0 ∧ α.u₂ t = 0)
    (hβ : ∀ t, t ≤ T → β.toFun t = 1 ∧ β.u₁ t = 0 ∧ β.u₂ t = 0) :
    SmoothHorEngelCurve where
  toFun t := α.toFun t * β.toFun t
  u₁ t := α.u₁ t + β.u₁ t
  u₂ t := α.u₂ t + β.u₂ t
  continuous_u₁ := α.continuous_u₁.add β.continuous_u₁
  continuous_u₂ := α.continuous_u₂.add β.continuous_u₂
  hasDerivAt_a t := (α.hasDerivAt_a t).add (β.hasDerivAt_a t)
  hasDerivAt_b t := (α.hasDerivAt_b t).add (β.hasDerivAt_b t)
  hasDerivAt_c t := by
    change HasDerivAt (fun s ↦ (α.toFun s).c + (β.toFun s).c + (α.toFun s).a * (β.toFun s).b)
      (((α.toFun t).a + (β.toFun t).a) * (α.u₂ t + β.u₂ t)) t
    refine (((α.hasDerivAt_c t).add (β.hasDerivAt_c t)).add
      ((α.hasDerivAt_a t).mul (β.hasDerivAt_b t))).congr_deriv ?_
    rcases le_total t T with ht | ht
    · obtain ⟨hb1, _, hbu2⟩ := hβ t ht; rw [hb1, hbu2]; simp
    · obtain ⟨hau1, hau2⟩ := hα t ht; rw [hau1, hau2]; ring
  hasDerivAt_d t := by
    change HasDerivAt
      (fun s ↦ (α.toFun s).d + (β.toFun s).d + (α.toFun s).a * (β.toFun s).c +
        (1 / 2 : ℝ) * (α.toFun s).a ^ 2 * (β.toFun s).b)
      ((1 / 2 : ℝ) * ((α.toFun t).a + (β.toFun t).a) ^ 2 * (α.u₂ t + β.u₂ t)) t
    have ha_sq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (α.toFun s).a ^ 2)
        ((α.toFun t).a * α.u₁ t) t :=
      (((α.hasDerivAt_a t).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    refine ((((α.hasDerivAt_d t).add (β.hasDerivAt_d t)).add
      ((α.hasDerivAt_a t).mul (β.hasDerivAt_c t))).add
      (ha_sq.mul (β.hasDerivAt_b t))).congr_deriv ?_
    rcases le_total t T with ht | ht
    · obtain ⟨hb1, _, hbu2⟩ := hβ t ht; rw [hb1, hbu2]; simp
    · obtain ⟨hau1, hau2⟩ := hα t ht; rw [hau1, hau2]; ring

end SmoothHorEngelCurve

/-! ### 3. Case 0: Pliability of the Zero Vector in `EngelGroup` -/

private theorem hasDerivAt_if_le (a : ℝ) {f g f' g' : ℝ → ℝ} (hfg : f a = g a)
    (hf'g' : f' a = g' a) (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ a then f t else g t) (if x ≤ a then f' x else g' x) x := by
  rcases lt_trichotomy x a with hlt | hx | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
    refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    exact ite_eq_left_iff.mpr fun h ↦ (h ht.le).elim
  · subst hx
    rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    have hleft : HasDerivWithinAt (fun t ↦ if t ≤ x then f t else g t) (f' x) (Iic x) x :=
      (hf x).hasDerivWithinAt.congr
        (fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim)
        (ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim)
    have hright : HasDerivWithinAt (fun t ↦ if t ≤ x then f t else g t) (f' x) (Ici x) x := by
      rw [hf'g']
      refine (hg x).hasDerivWithinAt.congr (fun t ht ↦ ?_)
        (by rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, hfg])
      rcases ht.eq_or_lt with rfl | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, hfg]
      · exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim
    exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := x) ▸ hleft.union hright)
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt ht h).elim

private def smoothStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 3 * u ^ 2 - 2 * u ^ 3 else 1

private def smoothStepDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 6 * u - 6 * u ^ 2 else 0

private theorem continuous_smoothStepDeriv : Continuous smoothStepDeriv := by
  have h1 : Continuous (fun u : ℝ ↦ if u ≤ 1 then 6 * u - 6 * u ^ 2 else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      (fun u hu ↦ by rw [hu]; ring)
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const
    (fun u hu ↦ by rw [hu, ite_eq_left_iff.mpr fun h ↦ (h zero_le_one).elim]; ring)

private theorem hasDerivAt_smoothStep (u : ℝ) :
    HasDerivAt smoothStep (smoothStepDeriv u) u := by
  have hcubic (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * x - 6 * x ^ 2) x :=
    (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv
      (by ring)
  have hinner : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1)
      (if x ≤ 1 then 6 * x - 6 * x ^ 2 else 0) x :=
    hasDerivAt_if_le 1 (by ring) (by ring) hcubic (fun x ↦ hasDerivAt_const x 1)
  exact hasDerivAt_if_le 0
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h zero_le_one).elim]; ring)
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h zero_le_one).elim]; ring)
    (fun x ↦ hasDerivAt_const x 0) hinner u

private theorem abs_smoothStepDeriv_le_two (u : ℝ) : |smoothStepDeriv u| ≤ 2 := by
  unfold smoothStepDeriv; split_ifs with h0 h1
  · norm_num
  · push Not at h0; rw [abs_of_nonneg (by nlinarith)]; nlinarith [sq_nonneg (u - 1 / 2)]
  · norm_num

private theorem smoothStep_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    smoothStep t = 0 ∧ smoothStepDeriv t = 0 :=
  ⟨by unfold smoothStep; exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim,
   by unfold smoothStepDeriv; exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim⟩

private theorem smoothStep_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    smoothStep t = 1 ∧ smoothStepDeriv t = 0 := by
  rcases ht.eq_or_lt with rfl | hgt
  · exact ⟨by unfold smoothStep; norm_num, by unfold smoothStepDeriv; norm_num⟩
  · exact ⟨by unfold smoothStep
              rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (zero_lt_one.trans hgt) h).elim,
                ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim],
           by unfold smoothStepDeriv
              rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (zero_lt_one.trans hgt) h).elim,
                ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]⟩

private structure SmoothUnitStep (g : EngelGroup) (B : ℝ) where
  curve : SmoothHorEngelCurve
  before_zero : ∀ t, t ≤ 0 → curve.toFun t = 1 ∧ curve.u₁ t = 0 ∧ curve.u₂ t = 0
  after_one : ∀ t, 1 ≤ t → curve.toFun t = g ∧ curve.u₁ t = 0 ∧ curve.u₂ t = 0
  vel_le : ∀ t, ‖engelHorVec (curve.u₁ t) (curve.u₂ t)‖ ≤ B

private def smoothUnitStep1 (s : ℝ) : SmoothUnitStep ⟨s, 0, 0, 0⟩ (2 * |s|) where
  curve :=
    { toFun t := ⟨s * smoothStep t, 0, 0, 0⟩, u₁ t := s * smoothStepDeriv t, u₂ _ := 0
      continuous_u₁ := continuous_const.mul continuous_smoothStepDeriv
      continuous_u₂ := continuous_const
      hasDerivAt_a t := (hasDerivAt_smoothStep t).const_mul s
      hasDerivAt_b t := hasDerivAt_const t 0
      hasDerivAt_c t := by simpa using hasDerivAt_const t (0 : ℝ)
      hasDerivAt_d t := by simpa using hasDerivAt_const t (0 : ℝ) }
  before_zero t ht := by
    obtain ⟨hs0, hd0⟩ := smoothStep_of_nonpos ht
    exact ⟨by ext <;> simp [hs0], by simp [hd0], rfl⟩
  after_one t ht := by
    obtain ⟨hs1, hd1⟩ := smoothStep_of_one_le ht
    exact ⟨by ext <;> simp [hs1], by simp [hd1], rfl⟩
  vel_le t := by
    rw [norm_engelHorVec]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs, abs_mul]
    linarith [mul_le_mul_of_nonneg_left (abs_smoothStepDeriv_le_two t) (abs_nonneg s)]

private def smoothUnitStep2 (s : ℝ) : SmoothUnitStep ⟨0, s, 0, 0⟩ (2 * |s|) where
  curve :=
    { toFun t := ⟨0, s * smoothStep t, 0, 0⟩, u₁ _ := 0, u₂ t := s * smoothStepDeriv t
      continuous_u₁ := continuous_const
      continuous_u₂ := continuous_const.mul continuous_smoothStepDeriv
      hasDerivAt_a t := hasDerivAt_const t 0
      hasDerivAt_b t := (hasDerivAt_smoothStep t).const_mul s
      hasDerivAt_c t := by simpa using hasDerivAt_const t (0 : ℝ)
      hasDerivAt_d t := by simpa using hasDerivAt_const t (0 : ℝ) }
  before_zero t ht := by
    obtain ⟨hs0, hd0⟩ := smoothStep_of_nonpos ht
    exact ⟨by ext <;> simp [hs0], rfl, by simp [hd0]⟩
  after_one t ht := by
    obtain ⟨hs1, hd1⟩ := smoothStep_of_one_le ht
    exact ⟨by ext <;> simp [hs1], rfl, by simp [hd1]⟩
  vel_le t := by
    rw [norm_engelHorVec]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_sq_eq_abs, abs_mul]
    linarith [mul_le_mul_of_nonneg_left (abs_smoothStepDeriv_le_two t) (abs_nonneg s)]

private def smoothUnitStepMul {g₁ g₂ : EngelGroup} {B₁ B₂ : ℝ}
    (S₁ : SmoothUnitStep g₁ B₁) (S₂ : SmoothUnitStep g₂ B₂) :
    SmoothUnitStep (g₁ * g₂) (2 * (B₁ + B₂)) :=
  let α := S₁.curve.compAffine 2 0
  let β := S₂.curve.compAffine 2 (-1)
  have hα (t : ℝ) (ht : (1 / 2 : ℝ) ≤ t) : α.u₁ t = 0 ∧ α.u₂ t = 0 := by
    obtain ⟨_, hu1, hu2⟩ := S₁.after_one (2 * t + 0) (by linarith)
    exact ⟨by dsimp [α, SmoothHorEngelCurve.compAffine]; rw [hu1, mul_zero],
      by dsimp [α, SmoothHorEngelCurve.compAffine]; rw [hu2, mul_zero]⟩
  have hβ (t : ℝ) (ht : t ≤ (1 / 2 : ℝ)) : β.toFun t = 1 ∧ β.u₁ t = 0 ∧ β.u₂ t = 0 := by
    obtain ⟨h1, hu1, hu2⟩ := S₂.before_zero (2 * t + -1) (by linarith)
    exact ⟨h1, by dsimp [β, SmoothHorEngelCurve.compAffine]; rw [hu1, mul_zero],
      by dsimp [β, SmoothHorEngelCurve.compAffine]; rw [hu2, mul_zero]⟩
  { curve := α.seqMul β (1 / 2) hα hβ
    before_zero t ht := by
      obtain ⟨h1a, hu1a, hu2a⟩ := S₁.before_zero (2 * t + 0) (by linarith)
      obtain ⟨h1b, hu1b, hu2b⟩ := S₂.before_zero (2 * t + -1) (by linarith)
      dsimp [SmoothHorEngelCurve.seqMul, α, β, SmoothHorEngelCurve.compAffine]
      exact ⟨by rw [h1a, h1b, mul_one], by rw [hu1a, hu1b]; ring, by rw [hu2a, hu2b]; ring⟩
    after_one t ht := by
      obtain ⟨h1a, hu1a, hu2a⟩ := S₁.after_one (2 * t + 0) (by linarith)
      obtain ⟨h1b, hu1b, hu2b⟩ := S₂.after_one (2 * t + -1) (by linarith)
      dsimp [SmoothHorEngelCurve.seqMul, α, β, SmoothHorEngelCurve.compAffine]
      exact ⟨by rw [h1a, h1b], by rw [hu1a, hu1b]; ring, by rw [hu2a, hu2b]; ring⟩
    vel_le t := by
      have hsum : engelHorVec ((α.seqMul β (1 / 2) hα hβ).u₁ t)
          ((α.seqMul β (1 / 2) hα hβ).u₂ t) =
          (2 : ℝ) • engelHorVec (S₁.curve.u₁ (2 * t + 0)) (S₁.curve.u₂ (2 * t + 0)) +
            (2 : ℝ) • engelHorVec (S₂.curve.u₁ (2 * t + -1)) (S₂.curve.u₂ (2 * t + -1)) := by
        ext i; fin_cases i <;>
          simp [SmoothHorEngelCurve.seqMul, α, β, SmoothHorEngelCurve.compAffine]
      rw [hsum]
      have htri := norm_add_le
        ((2 : ℝ) • engelHorVec (S₁.curve.u₁ (2 * t + 0)) (S₁.curve.u₂ (2 * t + 0)))
        ((2 : ℝ) • engelHorVec (S₂.curve.u₁ (2 * t + -1)) (S₂.curve.u₂ (2 * t + -1)))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two] at htri
      linarith [S₁.vel_le (2 * t + 0), S₂.vel_le (2 * t + -1)] }

private def smoothUnitStepInv {g : EngelGroup} {B : ℝ} (S : SmoothUnitStep g B) :
    SmoothUnitStep g⁻¹ B where
  curve := (S.curve.compAffine (-1) 1).mulLeft g⁻¹
  before_zero t ht := by
    obtain ⟨hg, hu1, hu2⟩ := S.after_one (-1 * t + 1) (by linarith)
    dsimp [SmoothHorEngelCurve.mulLeft, SmoothHorEngelCurve.compAffine]
    exact ⟨by rw [hg, inv_mul_cancel], by rw [hu1, mul_zero], by rw [hu2, mul_zero]⟩
  after_one t ht := by
    obtain ⟨h1, hu1, hu2⟩ := S.before_zero (-1 * t + 1) (by linarith)
    dsimp [SmoothHorEngelCurve.mulLeft, SmoothHorEngelCurve.compAffine]
    exact ⟨by rw [h1, mul_one], by rw [hu1, mul_zero], by rw [hu2, mul_zero]⟩
  vel_le t := by
    have hneg : engelHorVec (((S.curve.compAffine (-1) 1).mulLeft g⁻¹).u₁ t)
        (((S.curve.compAffine (-1) 1).mulLeft g⁻¹).u₂ t) =
        -engelHorVec (S.curve.u₁ (-1 * t + 1)) (S.curve.u₂ (-1 * t + 1)) := by
      ext i; fin_cases i <;> simp [SmoothHorEngelCurve.mulLeft, SmoothHorEngelCurve.compAffine]
    rw [hneg, norm_neg]; exact S.vel_le (-1 * t + 1)

private def smoothUnitStepCast {g₁ g₂ : EngelGroup} {B₁ B₂ : ℝ}
    (hg : g₁ = g₂) (hB : B₁ ≤ B₂) (S : SmoothUnitStep g₁ B₁) : SmoothUnitStep g₂ B₂ where
  curve := S.curve
  before_zero := S.before_zero
  after_one t ht := hg ▸ S.after_one t ht
  vel_le t := (S.vel_le t).trans hB

private def smoothUnitStepComm12 (s t : ℝ) :
    SmoothUnitStep ⟨0, 0, s * t, (1 / 2 : ℝ) * s ^ 2 * t⟩ (16 * (|s| + |t|)) :=
  smoothUnitStepCast (by ext <;> simp; ring) (by rw [abs_neg, abs_neg]; linarith)
    (smoothUnitStepMul
      (smoothUnitStepMul (smoothUnitStep1 s) (smoothUnitStep2 t))
      (smoothUnitStepMul (smoothUnitStep1 (-s)) (smoothUnitStep2 (-t))))

private def smoothUnitStepComm112 (u s t : ℝ) :
    SmoothUnitStep ⟨0, 0, 0, u * s * t⟩ (16 * |u| + 128 * (|s| + |t|)) :=
  smoothUnitStepCast (by ext <;> simp; ring) (by rw [abs_neg]; linarith)
    (smoothUnitStepMul
      (smoothUnitStepMul (smoothUnitStep1 u) (smoothUnitStepComm12 s t))
      (smoothUnitStepMul (smoothUnitStep1 (-u)) (smoothUnitStepInv (smoothUnitStepComm12 s t))))

private def smoothReachStep (g : EngelGroup) :
    SmoothUnitStep g (600 * engelUpperBoundFun g) := by
  let c' := g.c - g.a * g.b
  let s := √|c'|
  let t := if 0 ≤ c' then √|c'| else -√|c'|
  have hst : s * t = c' := by
    dsimp [s, t]; split_ifs with hc0
    · rw [← sq, Real.sq_sqrt (abs_nonneg c'), abs_of_nonneg hc0]
    · push Not at hc0; rw [mul_neg, ← sq, Real.sq_sqrt (abs_nonneg c'), abs_of_neg hc0, neg_neg]
  have habs_s : |s| = √|c'| := abs_of_nonneg (Real.sqrt_nonneg _)
  have habs_t : |t| = √|c'| := by dsimp [t]; split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  let d₁ := (1 / 2 : ℝ) * g.a ^ 2 * g.b + (1 / 2 : ℝ) * s ^ 2 * t + g.a * c'
  let d'' := g.d - d₁
  let r := |d''| ^ (1 / 3 : ℝ)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (abs_nonneg d'') _
  have hr3 : r ^ 3 = |d''| := by
    dsimp [r]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (abs_nonneg d'')]; norm_num
  let u := if 0 ≤ d'' then r else -r
  have hur : u * r * r = d'' := by
    dsimp [u]; split_ifs with hd0
    · rw [show r * r * r = r ^ 3 by ring, hr3, abs_of_nonneg hd0]
    · push Not at hd0; rw [show -r * r * r = -(r ^ 3) by ring, hr3, abs_of_neg hd0, neg_neg]
  have habs_u : |u| = r := by dsimp [u]; split_ifs <;> simp [abs_of_nonneg hr_nn]
  refine smoothUnitStepCast ?_ ?_
    (smoothUnitStepMul
      (smoothUnitStepMul (smoothUnitStep1 g.a) (smoothUnitStep2 g.b))
      (smoothUnitStepMul (smoothUnitStepComm12 s t) (smoothUnitStepComm112 u r r)))
  · rw [hst, hur]; ext <;> simp [c', d'', d₁]; ring
  · rw [habs_s, habs_t, habs_u, abs_of_nonneg hr_nn]
    have hge : |g.a| + |g.b| + 4 * √|c'| + 10 * r = engelUpperBoundFun g := rfl
    rw [← hge]; linarith [abs_nonneg g.a, abs_nonneg g.b, Real.sqrt_nonneg |c'|, hr_nn]

private def quadRamp (t : ℝ) : ℝ := if t ≤ 0 then 0 else (1 / 2 : ℝ) * t ^ 2
private def quadRampDeriv (t : ℝ) : ℝ := if t ≤ 0 then 0 else t

private theorem hasDerivAt_quadRamp (t : ℝ) : HasDerivAt quadRamp (quadRampDeriv t) t :=
  hasDerivAt_if_le 0 (f' := fun _ ↦ 0) (g' := fun x ↦ x) (by ring) rfl
    (fun x ↦ hasDerivAt_const x 0)
    (fun x ↦ ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)) t

private theorem continuous_quadRampDeriv : Continuous quadRampDeriv :=
  Continuous.if_le continuous_const continuous_id continuous_id continuous_const
    (fun _ hx ↦ hx.symm)

private def smoothRampCurve (W : EuclideanSpace ℝ (Fin 2)) : SmoothHorEngelCurve where
  toFun t := CarnotGroup.horizontalEmbed (quadRamp t • W)
  u₁ t := quadRampDeriv t * W 0
  u₂ t := quadRampDeriv t * W 1
  continuous_u₁ := continuous_quadRampDeriv.mul continuous_const
  continuous_u₂ := continuous_quadRampDeriv.mul continuous_const
  hasDerivAt_a t := (hasDerivAt_quadRamp t).mul_const (W 0)
  hasDerivAt_b t := (hasDerivAt_quadRamp t).mul_const (W 1)
  hasDerivAt_c t := by
    change HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (quadRamp s * W 0) * (quadRamp s * W 1))
      ((quadRamp t * W 0) * (quadRampDeriv t * W 1)) t
    exact ((((hasDerivAt_quadRamp t).pow 2).const_mul
      ((1 / 2 : ℝ) * (W 0 * W 1))).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)
  hasDerivAt_d t := by
    change HasDerivAt (fun s ↦ (1 / 6 : ℝ) * (quadRamp s * W 0) ^ 2 * (quadRamp s * W 1))
      ((1 / 2 : ℝ) * (quadRamp t * W 0) ^ 2 * (quadRampDeriv t * W 1)) t
    exact ((((hasDerivAt_quadRamp t).pow 3).const_mul
      ((1 / 6 : ℝ) * (W 0 ^ 2 * W 1))).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)

private theorem continuous_engelUpperBound : Continuous engelUpperBoundFun := by
  have hc (i : Fin 4) : Continuous (fun g : EngelGroup ↦ engelCoordsHomeomorph g i) :=
    (continuous_apply i).comp engelCoordsHomeomorph.continuous
  have ha : Continuous (fun g : EngelGroup ↦ g.a) := hc 0
  have hb : Continuous (fun g : EngelGroup ↦ g.b) := hc 1
  have hc' : Continuous (fun g : EngelGroup ↦ g.c - g.a * g.b) := (hc 2).sub (ha.mul hb)
  have hst : Continuous (fun g : EngelGroup ↦ (g.c - g.a * g.b) * √|g.c - g.a * g.b|) :=
    hc'.mul (Real.continuous_sqrt.comp (continuous_abs.comp hc'))
  have hd1 : Continuous (fun g : EngelGroup ↦
      (1 / 2 : ℝ) * g.a ^ 2 * g.b + (1 / 2 : ℝ) * ((g.c - g.a * g.b) * √|g.c - g.a * g.b|) +
        g.a * (g.c - g.a * g.b)) :=
    (((continuous_const.mul (ha.pow 2)).mul hb).add (continuous_const.mul hst)).add (ha.mul hc')
  have hr : Continuous (fun g : EngelGroup ↦ |g.d -
      ((1 / 2 : ℝ) * g.a ^ 2 * g.b + (1 / 2 : ℝ) * ((g.c - g.a * g.b) * √|g.c - g.a * g.b|) +
        g.a * (g.c - g.a * g.b))| ^ (1 / 3 : ℝ)) :=
    (continuous_abs.comp ((hc 3).sub hd1)).rpow_const fun _ ↦ Or.inr (by positivity)
  have heq : engelUpperBoundFun = fun g : EngelGroup ↦
      |g.a| + |g.b| + 4 * √|g.c - g.a * g.b| + 10 * |g.d -
        ((1 / 2 : ℝ) * g.a ^ 2 * g.b + (1 / 2 : ℝ) * ((g.c - g.a * g.b) * √|g.c - g.a * g.b|) +
          g.a * (g.c - g.a * g.b))| ^ (1 / 3 : ℝ) := by
    ext g; rw [engelUpperBoundFun_def]; dsimp only
    have hsq : (1 / 2 : ℝ) * (√|g.c - g.a * g.b|) ^ 2 *
        (if 0 ≤ g.c - g.a * g.b then √|g.c - g.a * g.b| else -√|g.c - g.a * g.b|) =
        (1 / 2 : ℝ) * ((g.c - g.a * g.b) * √|g.c - g.a * g.b|) := by
      rw [mul_assoc, Real.sq_sqrt (abs_nonneg _)]
      split_ifs with h0
      · rw [abs_of_nonneg h0]
      · push Not at h0; rw [abs_of_neg h0, mul_neg, neg_mul, neg_neg]
    rw [hsq]
  rw [heq]
  exact (((continuous_abs.comp ha).add (continuous_abs.comp hb)).add
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp hc')))).add
    (continuous_const.mul hr)

/-- The zero horizontal vector `0 ∈ V₁` is pliable in `EngelGroup`. -/
theorem isPliableVector_zero_engelGroup : IsPliableVector (G := EngelGroup) 0 := by
  rw [isPliableVector_iff_forall_pos]
  intro ε hε
  let F_ub : EngelGroup × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    1200 * engelUpperBoundFun (p.1 * (CarnotGroup.horizontalEmbed ((1 / 4 : ℝ) • p.2))⁻¹)
  have hemb_cont : Continuous (fun p : EngelGroup × EuclideanSpace ℝ (Fin 2) ↦
      (CarnotGroup.horizontalEmbed (G := EngelGroup) ((1 / 4 : ℝ) • p.2))⁻¹) :=
    (CarnotGroup.continuous_horizontalEmbed.comp
      ((continuous_const (y := (1 / 4 : ℝ))).smul continuous_snd)).inv
  have hF_cont : Continuous F_ub :=
    continuous_const.mul (continuous_engelUpperBound.comp (continuous_fst.mul hemb_cont))
  have hF_0 : F_ub (1, 0) = 0 := by
    dsimp [F_ub]
    rw [smul_zero, CarnotGroup.horizontalEmbed_zero, inv_one, mul_one, engelUpperBoundFun_def]; simp
  obtain ⟨η₁, hη₁, hball⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt (ε / 2) (half_pos hε)
  let η := min (ε / 2) η₁
  refine ⟨η, lt_min (half_pos hε) hη₁, fun z Z hZ hz ↦ ?_⟩
  rw [sub_zero] at hZ; rw [CarnotGroup.horizontalEmbed_zero] at hz
  let w : EngelGroup := z * (CarnotGroup.horizontalEmbed ((1 / 4 : ℝ) • Z))⁻¹
  have hw_lt : 1200 * engelUpperBoundFun w < ε / 2 := by
    have hdist : dist (z, Z) ((1 : EngelGroup), (0 : EuclideanSpace ℝ (Fin 2))) < η₁ := by
      rw [Prod.dist_eq]
      exact max_lt (hz.trans_le (min_le_right _ _))
        (by rw [dist_zero_right]; exact hZ.trans_le (min_le_right _ _))
    have hf := hball hdist; rw [hF_0, Real.dist_eq, sub_zero] at hf
    exact (le_abs_self _).trans_lt hf
  let S := smoothReachStep w
  let α := S.curve.compAffine 2 0
  let β := (smoothRampCurve ((1 / 2 : ℝ) • Z)).compAffine 2 (-1)
  have hα_after (t : ℝ) (ht : (1 / 2 : ℝ) ≤ t) : α.u₁ t = 0 ∧ α.u₂ t = 0 := by
    obtain ⟨_, hu1, hu2⟩ := S.after_one (2 * t + 0) (by linarith)
    exact ⟨by dsimp [α, SmoothHorEngelCurve.compAffine]; rw [hu1, mul_zero],
      by dsimp [α, SmoothHorEngelCurve.compAffine]; rw [hu2, mul_zero]⟩
  have hβ_before (t : ℝ) (ht : t ≤ (1 / 2 : ℝ)) : β.toFun t = 1 ∧ β.u₁ t = 0 ∧ β.u₂ t = 0 := by
    have hle : 2 * t + -1 ≤ 0 := by linarith
    have hq0 : quadRamp (2 * t + -1) = 0 := by
      unfold quadRamp; exact ite_eq_left_iff.mpr fun h ↦ (h hle).elim
    have hd0 : quadRampDeriv (2 * t + -1) = 0 := by
      unfold quadRampDeriv; exact ite_eq_left_iff.mpr fun h ↦ (h hle).elim
    exact ⟨by dsimp [β, SmoothHorEngelCurve.compAffine, smoothRampCurve]
              rw [hq0, zero_smul, CarnotGroup.horizontalEmbed_zero],
      by dsimp [β, SmoothHorEngelCurve.compAffine, smoothRampCurve]; rw [hd0]; ring,
      by dsimp [β, SmoothHorEngelCurve.compAffine, smoothRampCurve]; rw [hd0]; ring⟩
  let γ_sm := α.seqMul β (1 / 2) hα_after hβ_before
  refine ⟨γ_sm.toC1HorizontalCurve, ⟨?_, ?_⟩, fun t ↦ ?_⟩
  · obtain ⟨h0a, hu1a, hu2a⟩ := S.before_zero (2 * (0 : ℝ) + 0) (by norm_num)
    obtain ⟨h0b, hu1b, hu2b⟩ := hβ_before 0 (by norm_num)
    refine Prod.ext ?_ ?_
    · change α.toFun 0 * β.toFun 0 = 1
      dsimp [α, SmoothHorEngelCurve.compAffine]; rw [h0a, h0b, mul_one]
    · ext i; fin_cases i
      · change 2 * S.curve.u₁ (2 * (0 : ℝ) + 0) + β.u₁ 0 = 0; rw [hu1a, hu1b]; ring
      · change 2 * S.curve.u₂ (2 * (0 : ℝ) + 0) + β.u₂ 0 = 0; rw [hu2a, hu2b]; ring
  · obtain ⟨h1a, hu1a, hu2a⟩ := S.after_one (2 * (1 : ℝ) + 0) (by norm_num)
    have hqr1 : quadRamp (2 * (1 : ℝ) + -1) = 1 / 2 := by unfold quadRamp; norm_num
    have hqd1 : quadRampDeriv (2 * (1 : ℝ) + -1) = 1 := by unfold quadRampDeriv; norm_num
    have h14 : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • Z) = (1 / 4 : ℝ) • Z := by rw [smul_smul]; norm_num
    refine Prod.ext ?_ ?_
    · change α.toFun 1 * β.toFun 1 = z
      dsimp only [α, β, SmoothHorEngelCurve.compAffine, smoothRampCurve, w]
      rw [h1a, hqr1, h14]
      exact inv_mul_cancel_right z _
    · ext i; fin_cases i
      · change 2 * S.curve.u₁ (2 * (1 : ℝ) + 0) +
          2 * (quadRampDeriv (2 * (1 : ℝ) + -1) * (((1 / 2 : ℝ) • Z) 0)) = Z 0
        rw [hu1a, hqd1]; simp
      · change 2 * S.curve.u₂ (2 * (1 : ℝ) + 0) +
          2 * (quadRampDeriv (2 * (1 : ℝ) + -1) * (((1 / 2 : ℝ) • Z) 1)) = Z 1
        rw [hu2a, hqd1]; simp
  · rw [sub_zero, SmoothHorEngelCurve.toC1HorizontalCurve_deriv]
    have hsplit : engelHorVec (γ_sm.u₁ t.1) (γ_sm.u₂ t.1) =
        (2 : ℝ) • engelHorVec (S.curve.u₁ (2 * t.1 + 0)) (S.curve.u₂ (2 * t.1 + 0)) +
          quadRampDeriv (2 * t.1 + -1) • Z := by
      ext i; fin_cases i <;>
        simp [γ_sm, SmoothHorEngelCurve.seqMul, α, β, SmoothHorEngelCurve.compAffine,
          smoothRampCurve] <;> ring
    rw [hsplit]
    have h1 : ‖(2 : ℝ) • engelHorVec (S.curve.u₁ (2 * t.1 + 0)) (S.curve.u₂ (2 * t.1 + 0))‖ <
        ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith [S.vel_le (2 * t.1 + 0)]
    have hqd_bd : |quadRampDeriv (2 * t.1 + -1)| ≤ 1 := by
      unfold quadRampDeriv; split_ifs with hle
      · norm_num
      · push Not at hle; rw [abs_of_nonneg hle.le]; linarith [t.2.2]
    have h2 : ‖quadRampDeriv (2 * t.1 + -1) • Z‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |quadRampDeriv (2 * t.1 + -1)| * ‖Z‖
        _ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right hqd_bd (norm_nonneg Z)
        _ < ε / 2 := by simpa using hZ.trans_le (min_le_left _ _)
    linarith [norm_add_le
      ((2 : ℝ) • engelHorVec (S.curve.u₁ (2 * t.1 + 0)) (S.curve.u₂ (2 * t.1 + 0)))
      (quadRampDeriv (2 * t.1 + -1) • Z)]

/-! ### 4. Case 1: Polynomial Horizontal Perturbations and the Inverse Function Theorem -/

private def engelPolyC1 (a : ℝ) (p : Fin 6 → ℝ) : Fin 3 → ℝ := ![a, p 0 / 2, p 1 / 3]
private def engelPolyC2 (b : ℝ) (p : Fin 6 → ℝ) : Fin 5 → ℝ := ![b, p 2, p 3, p 4, p 5]

private def engelPolyGamma1 (a : ℝ) (p : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, engelPolyC1 a p i * t ^ (i.1 + 1)

private def engelPolyGamma2 (b : ℝ) (p : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin 5, engelPolyC2 b p j * (t ^ (j.1 + 1) / (j.1 + 1 : ℝ))

private def engelPolyGamma3 (a b : ℝ) (p : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 5,
    engelPolyC1 a p i * engelPolyC2 b p j * (t ^ (i.1 + j.1 + 2) / (i.1 + j.1 + 2 : ℝ))

private def engelPolyGamma4 (a b : ℝ) (p : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j : Fin 5,
    engelPolyC1 a p i₁ * engelPolyC1 a p i₂ * engelPolyC2 b p j *
      (t ^ (i₁.1 + i₂.1 + j.1 + 3) / (i₁.1 + i₂.1 + j.1 + 3 : ℝ))

private def engelPolyU1 (a : ℝ) (p : Fin 6 → ℝ) (t : ℝ) : ℝ := a + p 0 * t + p 1 * t ^ 2

private def engelPolyU2 (b : ℝ) (p : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin 5, engelPolyC2 b p j * t ^ j.1

private theorem hasDerivAt_pow_div_succ (c : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * (s ^ (k + 1) / (k + 1 : ℝ))) (c * t ^ k) t := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  exact (((hasDerivAt_pow (k + 1) t).div_const (k + 1 : ℝ)).congr_deriv
    (by push_cast; field_simp [hk])).const_mul c

private def engelPolyCurve (a b : ℝ) (p : Fin 6 → ℝ) : SmoothHorEngelCurve where
  toFun t :=
    ⟨engelPolyGamma1 a p t, engelPolyGamma2 b p t,
      engelPolyGamma3 a b p t, engelPolyGamma4 a b p t⟩
  u₁ := engelPolyU1 a p
  u₂ := engelPolyU2 b p
  continuous_u₁ := by unfold engelPolyU1; fun_prop
  continuous_u₂ := by unfold engelPolyU2; fun_prop
  hasDerivAt_a t := by
    change HasDerivAt (engelPolyGamma1 a p) (engelPolyU1 a p t) t
    unfold engelPolyGamma1 engelPolyU1
    refine (HasDerivAt.fun_sum fun (i : Fin 3) _ ↦
      (hasDerivAt_pow (i.1 + 1) t).const_mul (engelPolyC1 a p i)).congr_deriv ?_
    simp [engelPolyC1, Fin.sum_univ_three]; ring
  hasDerivAt_b t := by
    change HasDerivAt (engelPolyGamma2 b p) (engelPolyU2 b p t) t
    unfold engelPolyGamma2 engelPolyU2
    exact HasDerivAt.fun_sum fun (j : Fin 5) _ ↦ hasDerivAt_pow_div_succ (engelPolyC2 b p j) j.1 t
  hasDerivAt_c t := by
    change HasDerivAt (engelPolyGamma3 a b p) (engelPolyGamma1 a p t * engelPolyU2 b p t) t
    unfold engelPolyGamma3
    have hd : HasDerivAt
        (fun s ↦ ∑ i : Fin 3, ∑ j : Fin 5,
          engelPolyC1 a p i * engelPolyC2 b p j * (s ^ (i.1 + j.1 + 2) / (i.1 + j.1 + 2 : ℝ)))
        (∑ i : Fin 3, ∑ j : Fin 5,
          engelPolyC1 a p i * engelPolyC2 b p j * t ^ (i.1 + j.1 + 1)) t :=
      HasDerivAt.fun_sum fun (i : Fin 3) _ ↦ HasDerivAt.fun_sum fun (j : Fin 5) _ ↦ by
        have hk : (i.1 + j.1 + 2 : ℝ) = ((i.1 + j.1 + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
        simpa only [hk] using hasDerivAt_pow_div_succ (engelPolyC1 a p i * engelPolyC2 b p j)
          (i.1 + j.1 + 1) t
    refine hd.congr_deriv ?_
    unfold engelPolyGamma1 engelPolyU2; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show i.1 + j.1 + 1 = (i.1 + 1) + j.1 by omega, pow_add]; ring
  hasDerivAt_d t := by
    change HasDerivAt (engelPolyGamma4 a b p)
      ((1 / 2 : ℝ) * engelPolyGamma1 a p t ^ 2 * engelPolyU2 b p t) t
    unfold engelPolyGamma4
    have hd_sum : HasDerivAt
        (fun s ↦ ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j : Fin 5,
          engelPolyC1 a p i₁ * engelPolyC1 a p i₂ * engelPolyC2 b p j *
            (s ^ (i₁.1 + i₂.1 + j.1 + 3) / (i₁.1 + i₂.1 + j.1 + 3 : ℝ)))
        (∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j : Fin 5,
          engelPolyC1 a p i₁ * engelPolyC1 a p i₂ * engelPolyC2 b p j *
            t ^ (i₁.1 + i₂.1 + j.1 + 2)) t :=
      HasDerivAt.fun_sum fun (i₁ : Fin 3) _ ↦ HasDerivAt.fun_sum fun (i₂ : Fin 3) _ ↦
        HasDerivAt.fun_sum fun (j : Fin 5) _ ↦ by
          have hk : (i₁.1 + i₂.1 + j.1 + 3 : ℝ) = ((i₁.1 + i₂.1 + j.1 + 2 : ℕ) + 1 : ℝ) := by
            push_cast; ring
          simpa only [hk] using hasDerivAt_pow_div_succ
            (engelPolyC1 a p i₁ * engelPolyC1 a p i₂ * engelPolyC2 b p j)
            (i₁.1 + i₂.1 + j.1 + 2) t
    refine (hd_sum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    unfold engelPolyGamma1 engelPolyU2
    simp [Fin.sum_univ_three, Fin.sum_univ_five]; ring

/-- The four-parameter polynomial horizontal endpoint map `F(c, d₁, d₂, d₃) = γ_{c,d₁,d₂,d₃}(1)` on
`EngelGroup` for horizontal base direction `(a, b)`, where `q = ![c, d₁, d₂, d₃]` perturbs
`u₁(t) = a + c t` and `u₂(t) = b + d₁ t + d₂ t² + d₃ t³`. -/
def engelEndpointMap (a b : ℝ) (q : Fin 4 → ℝ) : EngelGroup :=
  (engelPolyCurve a b ![q 0, 0, q 1, q 2, q 3, 0]).toFun 1

/-- Unfolding formula for the coordinates of `engelEndpointMap`. -/
theorem engelEndpointMap_def (a b : ℝ) (q : Fin 4 → ℝ) :
    engelCoords (engelEndpointMap a b q) =
      ![a + q 0 / 2, b + q 1 / 2 + q 2 / 3 + q 3 / 4,
        (engelEndpointMap a b q).c, (engelEndpointMap a b q).d] := by
  ext i; fin_cases i
  · simp [engelEndpointMap, engelPolyCurve, engelPolyGamma1, engelPolyC1, Fin.sum_univ_three]
  · simp [engelEndpointMap, engelPolyCurve, engelPolyGamma2, engelPolyC2, Fin.sum_univ_five]; ring
  · rfl
  · rfl

/-- At zero perturbation, `engelEndpointMap a b 0` equals `horizontalEmbed (engelHorVec a b)`. -/
@[simp, grind =]
theorem engelEndpointMap_zero (a b : ℝ) :
    engelEndpointMap a b 0 = CarnotGroup.horizontalEmbed (G := EngelGroup) (engelHorVec a b) := by
  have hemb : CarnotGroup.horizontalEmbed (G := EngelGroup) (engelHorVec a b) =
      ⟨a, b, (1 / 2 : ℝ) * a * b, (1 / 6 : ℝ) * a ^ 2 * b⟩ := rfl
  rw [hemb]; ext
  · simp [engelEndpointMap, engelPolyCurve, engelPolyGamma1, engelPolyC1, Fin.sum_univ_three]
  · simp [engelEndpointMap, engelPolyCurve, engelPolyGamma2, engelPolyC2, Fin.sum_univ_five]
  · simp [engelEndpointMap, engelPolyCurve, engelPolyGamma3, engelPolyC1, engelPolyC2,
      Fin.sum_univ_three, Fin.sum_univ_five]; ring
  · simp [engelEndpointMap, engelPolyCurve, engelPolyGamma4, engelPolyC1, engelPolyC2,
      Fin.sum_univ_three, Fin.sum_univ_five]; ring

/-- Integral formula for the coordinates of `engelEndpointMap a b q`, matching the horizontal lift
integrals `γ₃(1) = ∫₀¹ u₂(t) γ₁(t) dt` and `γ₄(1) = (1/2) ∫₀¹ u₂(t) γ₁(t)² dt`. -/
theorem engelEndpointMap_coords_eq_integral (a b : ℝ) (q : Fin 4 → ℝ) :
    (engelEndpointMap a b q).a = a + q 0 / 2 ∧
    (engelEndpointMap a b q).b = b + q 1 / 2 + q 2 / 3 + q 3 / 4 ∧
    (engelEndpointMap a b q).c =
      ∫ t in (0 : ℝ)..1,
        (b + q 1 * t + q 2 * t ^ 2 + q 3 * t ^ 3) * (a * t + q 0 / 2 * t ^ 2) ∧
    (engelEndpointMap a b q).d =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        (b + q 1 * t + q 2 * t ^ 2 + q 3 * t ^ 3) * (a * t + q 0 / 2 * t ^ 2) ^ 2 := by
  let p : Fin 6 → ℝ := ![q 0, 0, q 1, q 2, q 3, 0]
  let γ := engelPolyCurve a b p
  have hg1 (t : ℝ) : (γ.toFun t).a = a * t + q 0 / 2 * t ^ 2 := by
    simp [γ, p, engelPolyCurve, engelPolyGamma1, engelPolyC1, Fin.sum_univ_three]
  have hu2 (t : ℝ) : γ.u₂ t = b + q 1 * t + q 2 * t ^ 2 + q 3 * t ^ 3 := by
    simp [γ, p, engelPolyCurve, engelPolyU2, engelPolyC2, Fin.sum_univ_five]
  have hc0 : (γ.toFun 0).c = 0 := by
    simp [γ, engelPolyCurve, engelPolyGamma3, Fin.sum_univ_three, Fin.sum_univ_five]
  have hd0 : (γ.toFun 0).d = 0 := by
    simp [γ, engelPolyCurve, engelPolyGamma4, Fin.sum_univ_three, Fin.sum_univ_five]
  refine ⟨by change (γ.toFun 1).a = _; rw [hg1 1]; ring,
    by simp [engelEndpointMap, engelPolyCurve, engelPolyGamma2, engelPolyC2, Fin.sum_univ_five]
       ring, ?_, ?_⟩
  · have hc_cont : Continuous
        (fun t : ℝ ↦ (b + q 1 * t + q 2 * t ^ 2 + q 3 * t ^ 3) * (a * t + q 0 / 2 * t ^ 2)) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (γ.toFun t).c)
      (fun t _ ↦ (γ.hasDerivAt_c t).congr_deriv (by rw [hg1 t, hu2 t]; ring))
      (hc_cont.intervalIntegrable 0 1)
    change (γ.toFun 1).c = _; rw [hftc, hc0, sub_zero]
  · have hd_cont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) *
        ((b + q 1 * t + q 2 * t ^ 2 + q 3 * t ^ 3) * (a * t + q 0 / 2 * t ^ 2) ^ 2)) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (γ.toFun t).d)
      (fun t _ ↦ (γ.hasDerivAt_d t).congr_deriv (by rw [hg1 t, hu2 t]; ring))
      (hd_cont.intervalIntegrable 0 1)
    change (γ.toFun 1).d = _; rw [← intervalIntegral.integral_const_mul, hftc, hd0, sub_zero]

/-- Explicit $4 \times 4$ Jacobian matrix of `HomogeneousGroup.coords ∘ engelEndpointMap a b` at
`0`. -/
@[expose]
def engelEndpointJacobian (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 0, 0; 0, 1 / 2, 1 / 3, 1 / 4;
     b / 6, a / 3, a / 4, a / 5; a * b / 8, a ^ 2 / 8, a ^ 2 / 10, a ^ 2 / 12]

/-- Definitional unfolding of `engelEndpointJacobian`. -/
theorem engelEndpointJacobian_def (a b : ℝ) :
    engelEndpointJacobian a b =
      !![1 / 2, 0, 0, 0; 0, 1 / 2, 1 / 3, 1 / 4;
         b / 6, a / 3, a / 4, a / 5; a * b / 8, a ^ 2 / 8, a ^ 2 / 10, a ^ 2 / 12] := rfl

/-- Determinant `(engelEndpointJacobian a b).det = a ^ 3 / 172800`
($\neq 0$ whenever $a \neq 0$). -/
@[simp, grind =]
theorem det_engelEndpointJacobian (a b : ℝ) :
    (engelEndpointJacobian a b).det = a ^ 3 / 172800 := by
  rw [engelEndpointJacobian_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three]; ring

private def engelJetMap (a b : ℝ) (p : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![engelPolyGamma1 a p 1, engelPolyGamma2 b p 1, engelPolyGamma3 a b p 1,
    engelPolyGamma4 a b p 1, engelPolyU1 a p 1, engelPolyU2 b p 1]

private def engelJetMatrix (a b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1 / 2, 1 / 3, 0, 0, 0, 0; 0, 0, 1 / 2, 1 / 3, 1 / 4, 1 / 5;
     b / 6, b / 12, a / 3, a / 4, a / 5, a / 6;
     a * b / 8, a * b / 15, a ^ 2 / 8, a ^ 2 / 10, a ^ 2 / 12, a ^ 2 / 14;
     1, 1, 0, 0, 0, 0; 0, 0, 1, 1, 1, 1]

private def engelJetDeriv (a b : ℝ) : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    ∑ m : Fin 6, engelJetMatrix a b k m •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) m

private theorem contDiff_engelJetMap (a b : ℝ) : ContDiff ℝ ⊤ (engelJetMap a b) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  have hc1 (i : Fin 3) : ContDiff ℝ ⊤ (fun p : Fin 6 → ℝ ↦ engelPolyC1 a p i) := by
    fin_cases i
    exacts [contDiff_const, (contDiff_apply ℝ _ 0).div_const 2, (contDiff_apply ℝ _ 1).div_const 3]
  have hc2 (j : Fin 5) : ContDiff ℝ ⊤ (fun p : Fin 6 → ℝ ↦ engelPolyC2 b p j) := by
    fin_cases j
    exacts [contDiff_const, contDiff_apply ℝ _ 2, contDiff_apply ℝ _ 3, contDiff_apply ℝ _ 4,
      contDiff_apply ℝ _ 5]
  fin_cases k
  · change ContDiff ℝ ⊤ (fun p ↦ engelPolyGamma1 a p 1); unfold engelPolyGamma1
    exact ContDiff.sum fun i _ ↦ (hc1 i).mul contDiff_const
  · change ContDiff ℝ ⊤ (fun p ↦ engelPolyGamma2 b p 1); unfold engelPolyGamma2
    exact ContDiff.sum fun j _ ↦ (hc2 j).mul contDiff_const
  · change ContDiff ℝ ⊤ (fun p ↦ engelPolyGamma3 a b p 1); unfold engelPolyGamma3
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ((hc1 i).mul (hc2 j)).mul contDiff_const
  · change ContDiff ℝ ⊤ (fun p ↦ engelPolyGamma4 a b p 1); unfold engelPolyGamma4
    exact contDiff_const.mul (ContDiff.sum fun i₁ _ ↦ ContDiff.sum fun i₂ _ ↦
      ContDiff.sum fun j _ ↦ (((hc1 i₁).mul (hc1 i₂)).mul (hc2 j)).mul contDiff_const)
  · change ContDiff ℝ ⊤ (fun p ↦ engelPolyU1 a p 1); unfold engelPolyU1
    exact (contDiff_const.add ((contDiff_apply ℝ _ 0).mul contDiff_const)).add
      ((contDiff_apply ℝ _ 1).mul contDiff_const)
  · change ContDiff ℝ ⊤ (fun p ↦ engelPolyU2 b p 1); unfold engelPolyU2
    exact ContDiff.sum fun j _ ↦ (hc2 j).mul contDiff_const

private theorem hasFDerivAt_engelJetMap_zero (a b : ℝ) :
    HasFDerivAt (engelJetMap a b) (engelJetDeriv a b) 0 := by
  let pr := fun m : Fin 6 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) m
  let dc1 : Fin 3 → (Fin 6 → ℝ) →L[ℝ] ℝ := ![0, (1 / 2 : ℝ) • pr 0, (1 / 3 : ℝ) • pr 1]
  let dc2 : Fin 5 → (Fin 6 → ℝ) →L[ℝ] ℝ := ![0, pr 2, pr 3, pr 4, pr 5]
  have hdc1 (i : Fin 3) : HasFDerivAt (fun p : Fin 6 → ℝ ↦ engelPolyC1 a p i) (dc1 i) 0 := by
    fin_cases i
    · simpa [dc1, engelPolyC1] using hasFDerivAt_const a (0 : Fin 6 → ℝ)
    · exact (((pr 0).hasFDerivAt.mul_const (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ by dsimp [engelPolyC1, pr]; ring)).congr_fderiv
        (by ext v; simp [dc1, pr])
    · exact (((pr 1).hasFDerivAt.mul_const (1 / 3 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ by dsimp [engelPolyC1, pr]; ring)).congr_fderiv
        (by ext v; simp [dc1, pr])
  have hdc2 (j : Fin 5) : HasFDerivAt (fun p : Fin 6 → ℝ ↦ engelPolyC2 b p j) (dc2 j) 0 := by
    fin_cases j
    · simpa [dc2, engelPolyC2] using hasFDerivAt_const b (0 : Fin 6 → ℝ)
    · exact (pr 2).hasFDerivAt
    · exact (pr 3).hasFDerivAt
    · exact (pr 4).hasFDerivAt
    · exact (pr 5).hasFDerivAt
  unfold engelJetDeriv; rw [hasFDerivAt_pi]; intro k; fin_cases k
  · change HasFDerivAt (fun p ↦ engelPolyGamma1 a p 1) _ 0; unfold engelPolyGamma1
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ ↦
      (hdc1 i).mul_const ((1 : ℝ) ^ (i.1 + 1))).congr_fderiv ?_
    ext v; simp [dc1, pr, engelJetMatrix, Fin.sum_univ_three, Fin.sum_univ_six]
  · change HasFDerivAt (fun p ↦ engelPolyGamma2 b p 1) _ 0; unfold engelPolyGamma2
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 5) _ ↦
      (hdc2 j).mul_const ((1 : ℝ) ^ (j.1 + 1) / (j.1 + 1 : ℝ))).congr_fderiv ?_
    ext v; simp [dc2, pr, engelJetMatrix, Fin.sum_univ_five, Fin.sum_univ_six]; ring
  · change HasFDerivAt (fun p ↦ engelPolyGamma3 a b p 1) _ 0; unfold engelPolyGamma3
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 5) _ ↦
        (((hdc1 i).mul (hdc2 j)).mul_const
          ((1 : ℝ) ^ (i.1 + j.1 + 2) / (i.1 + j.1 + 2 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v; simp [dc1, dc2, pr, engelPolyC1, engelPolyC2, engelJetMatrix, Fin.sum_univ_three,
      Fin.sum_univ_five, Fin.sum_univ_six]; ring
  · change HasFDerivAt (fun p ↦ engelPolyGamma4 a b p 1) _ 0; unfold engelPolyGamma4
    refine ((HasFDerivAt.fun_sum (u := Finset.univ) fun (i₁ : Fin 3) _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun (i₂ : Fin 3) _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 5) _ ↦
          ((((hdc1 i₁).mul (hdc1 i₂)).mul (hdc2 j)).mul_const
            ((1 : ℝ) ^ (i₁.1 + i₂.1 + j.1 + 3) /
              (i₁.1 + i₂.1 + j.1 + 3 : ℝ))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [dc1, dc2, pr, engelPolyC1, engelPolyC2, engelJetMatrix, Fin.sum_univ_three,
      Fin.sum_univ_five, Fin.sum_univ_six]; ring
  · change HasFDerivAt (fun p ↦ engelPolyU1 a p 1) _ 0; unfold engelPolyU1
    refine (((hasFDerivAt_const a (0 : Fin 6 → ℝ)).add
      ((pr 0).hasFDerivAt.mul_const (1 : ℝ))).add
      ((pr 1).hasFDerivAt.mul_const ((1 : ℝ) ^ 2))).congr_fderiv ?_
    ext v; simp [pr, engelJetMatrix, Fin.sum_univ_six]
  · change HasFDerivAt (fun p ↦ engelPolyU2 b p 1) _ 0; unfold engelPolyU2
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 5) _ ↦
      (hdc2 j).mul_const ((1 : ℝ) ^ j.1)).congr_fderiv ?_
    ext v; simp [dc2, pr, engelJetMatrix, Fin.sum_univ_five, Fin.sum_univ_six]

/-- Differential of `HomogeneousGroup.coords ∘ engelEndpointMap a b` at `0 : Fin 4 → ℝ`. -/
theorem fderiv_coords_engelEndpointMap_zero (a b : ℝ) (v : Fin 4 → ℝ) :
    fderiv ℝ (HomogeneousGroup.coords ∘ engelEndpointMap a b) 0 v =
      (engelEndpointJacobian a b).mulVec v := by
  let emb : (Fin 4 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    ContinuousLinearMap.pi
      ![ContinuousLinearMap.proj 0, 0, ContinuousLinearMap.proj 1,
        ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 3, 0]
  let proj4 : (Fin 6 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castLE (by decide) i)
  have hcomp : HomogeneousGroup.coords ∘ engelEndpointMap a b =
      proj4 ∘ engelJetMap a b ∘ emb := by
    ext q i
    have hemb_q : emb q = ![q 0, 0, q 1, q 2, q 3, 0] := by ext m; fin_cases m <;> rfl
    rw [Function.comp_apply, show HomogeneousGroup.coords (engelEndpointMap a b q) =
      engelCoords (engelEndpointMap a b q) from engelCoordsHomeomorph_apply _]
    fin_cases i <;>
      exact congrFun (congrArg (fun p ↦ engelCoords ((engelPolyCurve a b p).toFun 1)) hemb_q).symm _
  have hfd : HasFDerivAt (proj4 ∘ engelJetMap a b ∘ emb)
      (proj4.comp ((engelJetDeriv a b).comp emb)) 0 := by
    have h1 : HasFDerivAt (engelJetMap a b) (engelJetDeriv a b) (emb 0) := by
      rw [map_zero]; exact hasFDerivAt_engelJetMap_zero a b
    exact proj4.hasFDerivAt.comp 0 (h1.comp 0 emb.hasFDerivAt)
  rw [hcomp, hfd.fderiv]; ext i; fin_cases i <;>
    simp [proj4, emb, engelJetDeriv, engelJetMatrix, engelEndpointJacobian, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Fin.sum_univ_six]

private theorem injective_engelJetDeriv {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Function.Injective (engelJetDeriv a b) := by
  intro v₁ v₂ hv_eq
  let v := v₁ - v₂
  have hv : engelJetDeriv a b v = 0 := by dsimp [v]; rw [map_sub, hv_eq, sub_self]
  have hrow (k : Fin 6) : ∑ m : Fin 6, engelJetMatrix a b k m * v m = 0 := by
    simpa [engelJetDeriv] using congrFun hv k
  have h0 : (1 / 2 : ℝ) * v 0 + (1 / 3 : ℝ) * v 1 = 0 := by
    simpa [engelJetMatrix, Fin.sum_univ_six] using hrow 0
  have h1 : (1 / 2 : ℝ) * v 2 + (1 / 3 : ℝ) * v 3 + (1 / 4 : ℝ) * v 4 + (1 / 5 : ℝ) * v 5 = 0 := by
    simpa [engelJetMatrix, Fin.sum_univ_six] using hrow 1
  have h2 : (b / 6 : ℝ) * v 0 + (b / 12 : ℝ) * v 1 + (a / 3 : ℝ) * v 2 + (a / 4 : ℝ) * v 3 +
      (a / 5 : ℝ) * v 4 + (a / 6 : ℝ) * v 5 = 0 := by
    simpa [engelJetMatrix, Fin.sum_univ_six] using hrow 2
  have h3 : (a * b / 8 : ℝ) * v 0 + (a * b / 15 : ℝ) * v 1 + (a ^ 2 / 8 : ℝ) * v 2 +
      (a ^ 2 / 10 : ℝ) * v 3 + (a ^ 2 / 12 : ℝ) * v 4 + (a ^ 2 / 14 : ℝ) * v 5 = 0 := by
    simpa [engelJetMatrix, Fin.sum_univ_six] using hrow 3
  have h4 : v 0 + v 1 = 0 := by simpa [engelJetMatrix, Fin.sum_univ_six] using hrow 4
  have h5 : v 2 + v 3 + v 4 + v 5 = 0 := by simpa [engelJetMatrix, Fin.sum_univ_six] using hrow 5
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  rw [hv0, hv1] at h2 h3
  have h2' := (mul_eq_zero.mp (show a * ((1 / 3 : ℝ) * v 2 + (1 / 4 : ℝ) * v 3 +
    (1 / 5 : ℝ) * v 4 + (1 / 6 : ℝ) * v 5) = 0 by linarith)).resolve_left ha
  have h3' := (mul_eq_zero.mp (show a ^ 2 * ((1 / 8 : ℝ) * v 2 + (1 / 10 : ℝ) * v 3 +
    (1 / 12 : ℝ) * v 4 + (1 / 14 : ℝ) * v 5) = 0 by linarith)).resolve_left (pow_ne_zero 2 ha)
  have hv2 : v 2 = 0 := by linarith
  have hv3 : v 3 = 0 := by linarith
  have hv4 : v 4 = 0 := by linarith
  have hv5 : v 5 = 0 := by linarith
  exact sub_eq_zero.mp (by ext m; fin_cases m <;> assumption)

/-- Every horizontal vector `a X₁ + b X₂` with `a ≠ 0` is pliable in `EngelGroup`. -/
theorem isPliableVector_engelHorVec_of_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsPliableVector (G := EngelGroup) (engelHorVec a b) := by
  rw [isPliableVector_iff_forall_pos]
  intro ε hε
  have hstrict : HasStrictFDerivAt (engelJetMap a b) (engelJetDeriv a b) 0 :=
    ((contDiff_engelJetMap a b).contDiffAt).hasStrictFDerivAt
      (hasFDerivAt_engelJetMap_zero a b) (by simp)
  have hsurj : LinearMap.range (engelJetDeriv a b).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (injective_engelJetDeriv ha b))
  have hmap : Filter.map (engelJetMap a b) (𝓝 0) = 𝓝 (engelJetMap a b 0) :=
    hstrict.map_nhds_eq_of_surj hsurj
  let r : ℝ := ε / 7
  have hr_pos : 0 < r := div_pos hε (by positivity)
  have himg_nhds : engelJetMap a b '' Metric.ball 0 r ∈ 𝓝 (engelJetMap a b 0) :=
    hmap ▸ Filter.image_mem_map (Metric.ball_mem_nhds 0 hr_pos)
  let packJet : EngelGroup × EuclideanSpace ℝ (Fin 2) → (Fin 6 → ℝ) := fun q ↦
    ![q.1.a, q.1.b, q.1.c, q.1.d, q.2 0, q.2 1]
  have hpack_cont : Continuous packJet := by
    have hc (i : Fin 4) :
        Continuous (fun q : EngelGroup × EuclideanSpace ℝ (Fin 2) ↦ engelCoords q.1 i) :=
      ((continuous_apply i).comp (engelCoordsHomeomorph.continuous.comp continuous_fst)).congr
        fun q ↦ congrFun (engelCoordsHomeomorph_apply q.1) i
    have hhor (j : Fin 2) :
        Continuous (fun q : EngelGroup × EuclideanSpace ℝ (Fin 2) ↦ q.2 j) :=
      (continuous_apply j).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous.comp continuous_snd)
    refine continuous_pi fun k ↦ ?_
    fin_cases k; exacts [hc 0, hc 1, hc 2, hc 3, hhor 0, hhor 1]
  let V := engelHorVec a b
  have hV_emb : CarnotGroup.horizontalEmbed (G := EngelGroup) V =
      ⟨a, b, (1 / 2 : ℝ) * a * b, (1 / 6 : ℝ) * a ^ 2 * b⟩ := rfl
  have hpack_V : packJet (CarnotGroup.horizontalEmbed V, V) = engelJetMap a b 0 := by
    rw [hV_emb]; ext k; fin_cases k
    · simp [packJet, engelJetMap, engelPolyGamma1, engelPolyC1, Fin.sum_univ_three]
    · simp [packJet, engelJetMap, engelPolyGamma2, engelPolyC2, Fin.sum_univ_five]
    · simp [packJet, engelJetMap, engelPolyGamma3, engelPolyC1, engelPolyC2,
        Fin.sum_univ_three, Fin.sum_univ_five]; ring
    · simp [packJet, engelJetMap, engelPolyGamma4, engelPolyC1, engelPolyC2,
        Fin.sum_univ_three, Fin.sum_univ_five]; ring
    · simp [packJet, V, engelJetMap, engelPolyU1]
    · simp [packJet, V, engelJetMap, engelPolyU2, engelPolyC2, Fin.sum_univ_five]
  have hpre : packJet ⁻¹' (engelJetMap a b '' Metric.ball 0 r) ∈
      𝓝 (CarnotGroup.horizontalEmbed V, V) :=
    hpack_cont.continuousAt.preimage_mem_nhds (hpack_V ▸ himg_nhds)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨η, hη, fun z Z hZ hz ↦ ?_⟩
  have hmem : (z, Z) ∈ Metric.ball (CarnotGroup.horizontalEmbed V, V) η := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hz (by rwa [dist_eq_norm])
  obtain ⟨p, hp_ball, hp_eq⟩ := hball hmem
  have hp_norm : ‖p‖ < r := by simpa [dist_zero_right] using Metric.mem_ball.mp hp_ball
  have hp_term (m : Fin 6) (k : ℕ) (t : Icc (0 : ℝ) 1) : |p m * t.1 ^ k| ≤ ‖p‖ := by
    rw [abs_mul, abs_pow, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ t.2.1 t.2.2)).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p m)
  let γ := engelPolyCurve a b p
  refine ⟨γ.toC1HorizontalCurve, ⟨?_, ?_⟩, fun t ↦ ?_⟩
  · refine Prod.ext ?_ ?_
    · change γ.toFun 0 = 1
      ext
      · simp [γ, engelPolyCurve, engelPolyGamma1]
      · simp [γ, engelPolyCurve, engelPolyGamma2]
      · simp [γ, engelPolyCurve, engelPolyGamma3]
      · simp [γ, engelPolyCurve, engelPolyGamma4]
    · ext i; fin_cases i
      · simp [SmoothHorEngelCurve.toC1HorizontalCurve_deriv, γ, engelPolyCurve, engelPolyU1]
      · simp [SmoothHorEngelCurve.toC1HorizontalCurve_deriv, γ, engelPolyCurve, engelPolyU2,
          engelPolyC2, Fin.sum_univ_five]
  · refine Prod.ext ?_ ?_
    · ext; exacts [congrFun hp_eq 0, congrFun hp_eq 1, congrFun hp_eq 2, congrFun hp_eq 3]
    · ext i; fin_cases i; exacts [congrFun hp_eq 4, congrFun hp_eq 5]
  · rw [SmoothHorEngelCurve.toC1HorizontalCurve_deriv]
    have hdiff : engelHorVec (γ.u₁ t.1) (γ.u₂ t.1) - V =
        engelHorVec (p 0 * t.1 ^ 1 + p 1 * t.1 ^ 2)
          (p 2 * t.1 ^ 1 + p 3 * t.1 ^ 2 + p 4 * t.1 ^ 3 + p 5 * t.1 ^ 4) := by
      ext i; fin_cases i
      · simp [γ, engelPolyCurve, engelPolyU1, V]; ring
      · simp [γ, engelPolyCurve, engelPolyU2, engelPolyC2, Fin.sum_univ_five, V]; ring
    rw [hdiff, norm_engelHorVec]
    have hbd1 : |p 0 * t.1 ^ 1 + p 1 * t.1 ^ 2| ≤ 2 * ‖p‖ := by
      linarith [abs_add_le (p 0 * t.1 ^ 1) (p 1 * t.1 ^ 2), hp_term 0 1 t, hp_term 1 2 t]
    have hbd2 : |p 2 * t.1 ^ 1 + p 3 * t.1 ^ 2 + p 4 * t.1 ^ 3 + p 5 * t.1 ^ 4| ≤ 4 * ‖p‖ := by
      linarith [abs_add_le (p 2 * t.1 ^ 1 + p 3 * t.1 ^ 2 + p 4 * t.1 ^ 3) (p 5 * t.1 ^ 4),
        abs_add_le (p 2 * t.1 ^ 1 + p 3 * t.1 ^ 2) (p 4 * t.1 ^ 3),
        abs_add_le (p 2 * t.1 ^ 1) (p 3 * t.1 ^ 2),
        hp_term 2 1 t, hp_term 3 2 t, hp_term 4 3 t, hp_term 5 4 t]
    have hsqrt_le : √((p 0 * t.1 ^ 1 + p 1 * t.1 ^ 2) ^ 2 +
        (p 2 * t.1 ^ 1 + p 3 * t.1 ^ 2 + p 4 * t.1 ^ 3 + p 5 * t.1 ^ 4) ^ 2) ≤ 6 * ‖p‖ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq1 : (p 0 * t.1 ^ 1 + p 1 * t.1 ^ 2) ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd1 2
      have hsq2 : (p 2 * t.1 ^ 1 + p 3 * t.1 ^ 2 + p 4 * t.1 ^ 3 + p 5 * t.1 ^ 4) ^ 2 ≤
          (4 * ‖p‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd2 2
      nlinarith [sq_nonneg ‖p‖]
    have h6r : 6 * r < ε := by dsimp [r]; linarith
    linarith

/-! ### 5. Case 2: Non-Pliability Along $\mathrm{span}\{X_2\} \setminus \{0\}$ and Main Theorem -/

/-- Every nonzero multiple `b X₂` (`b ≠ 0`) is **not** pliable in `EngelGroup`, because
$\dot{\gamma}_4(t) = \frac{1}{2} \gamma_1(t)^2 \dot{\gamma}_2(t)$ forces $\gamma_4(1)$ to share the
sign of `b` whenever $\|\gamma'(t) - b X_2\| < |b| / 2$. -/
theorem not_isPliableVector_engelHorVec_zero_of_ne_zero {b : ℝ} (hb : b ≠ 0) :
    ¬ IsPliableVector (G := EngelGroup) (engelHorVec 0 b) := by
  intro hpli
  have hε : 0 < |b| / 2 := half_pos (abs_pos.mpr hb)
  obtain ⟨η, hη, hbuild⟩ :=
    (isPliableVector_iff_forall_pos (G := EngelGroup) (engelHorVec 0 b)).mp hpli (|b| / 2) hε
  let φ : ℝ → EngelGroup := fun y ↦ engelCoordsHomeomorph.symm ![0, b, 0, y]
  have hφ_cont : Continuous φ :=
    engelCoordsHomeomorph.symm.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_const, continuous_const, continuous_const, continuous_id])
  have hφ0 : φ 0 = CarnotGroup.horizontalEmbed (G := EngelGroup) (engelHorVec 0 b) := by
    change engelCoordsHomeomorph.symm ![0, b, 0, 0] =
      (⟨0, b, (1 / 2 : ℝ) * 0 * b, (1 / 6 : ℝ) * 0 ^ 2 * b⟩ : EngelGroup)
    ext <;> simp
  obtain ⟨δ₀, hδ₀, hφ_ball⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := 0)) η hη
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  let y : ℝ := if 0 < b then -δ else δ
  have hy_dist : dist y 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero]; dsimp [y]
    split_ifs <;> simp only [abs_neg, abs_of_pos hδ] <;> exact half_lt_self hδ₀
  have hz_dist : dist (φ y) (CarnotGroup.horizontalEmbed (G := EngelGroup) (engelHorVec 0 b)) < η :=
    hφ0 ▸ hφ_ball hy_dist
  obtain ⟨γ, hft, hvel⟩ := hbuild (φ y) (engelHorVec 0 b) (by rw [sub_self, norm_zero]; exact hη)
    hz_dist
  let cl : ℝ → Icc (0 : ℝ) 1 := fun s ↦
    ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩⟩
  have hcl_cont : Continuous cl :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hcl_eq : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1), cl s = ⟨s, hs⟩ := fun {s} hs ↦ by
    ext; dsimp [cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let fd : ℝ → ℝ := fun s ↦ (γ.toContinuousMap (cl s)).d
  let fd' : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (γ.toContinuousMap (cl s)).a ^ 2 * (γ.deriv (cl s) 1)
  have hfd_cont : Continuous fd :=
    ((continuous_apply 3).comp engelCoordsHomeomorph.continuous).comp
      (γ.toContinuousMap.continuous.comp hcl_cont)
  have hfd_0 : fd 0 = 0 := by
    have hγ0 : γ.toContinuousMap ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 := by
      simpa using congrArg Prod.fst hft.1
    dsimp [fd]; rw [hcl_eq ⟨le_rfl, zero_le_one⟩, hγ0]; rfl
  have hfd_1 : fd 1 = y := by
    have hγ1 : γ.toContinuousMap ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = φ y := by
      simpa using congrArg Prod.fst hft.2
    dsimp [fd]; rw [hcl_eq ⟨zero_le_one, le_rfl⟩, hγ1]; rfl
  have hfd_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt fd (fd' t) (Icc 0 1) t := by
    have hd3 := hasDerivWithinAt_pi.mp
      (γ.hasPansuDeriv' zero_lt_one ⟨t, ht⟩).hasDerivWithinAt_coords 3
    have hrhs : CarnotGroup.leftTransDiff (G := EngelGroup)
        (HomogeneousGroup.coords (γ.toContinuousMap (cl t))) (γ.deriv ⟨t, ht⟩) 3 = fd' t := by
      rw [engel_leftTransDiff_apply]; dsimp [fd']; rw [hcl_eq ht]
    exact hrhs ▸ hd3
  have hv1_close (t : Icc (0 : ℝ) 1) : |γ.deriv t 1 - b| < |b| / 2 := by
    refine (?_ : |γ.deriv t 1 - b| ≤ ‖γ.deriv t - engelHorVec 0 b‖).trans_lt (hvel t)
    rw [← engelHorVec_eta (γ.deriv t - engelHorVec 0 b), norm_engelHorVec]
    simp only [PiLp.sub_apply, engelHorVec_apply_zero, sub_zero, engelHorVec_apply_one]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (γ.deriv t 0)])
  rcases lt_or_gt_of_ne hb.symm with hb_pos | hb_neg
  · have hmono : MonotoneOn fd (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hfd_cont.continuousOn
        (fun t ht ↦ (hfd_deriv t (interior_subset ht)).mono interior_subset)
        (fun t _ ↦ by
          have hc := hv1_close (cl t); rw [abs_of_pos hb_pos] at hc
          have hv_pos : 0 < γ.deriv (cl t) 1 := by linarith [(abs_lt.mp hc).1]
          exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hv_pos.le)
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    rw [hfd_0, hfd_1] at hle; dsimp only [y] at hle
    rw [ite_eq_left_iff.mpr fun h ↦ (h hb_pos).elim] at hle; linarith
  · have hmono : MonotoneOn (fun s ↦ -fd s) (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hfd_cont.neg.continuousOn
        (fun t ht ↦ (hfd_deriv t (interior_subset ht)).neg.mono interior_subset)
        (fun t _ ↦ by
          have hc := hv1_close (cl t); rw [abs_of_neg hb_neg] at hc
          have hv_neg : γ.deriv (cl t) 1 < 0 := by linarith [(abs_lt.mp hc).2]
          dsimp [fd']
          linarith [mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (γ.toContinuousMap (cl t)).a))
            hv_neg.le])
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp only at hle; rw [hfd_0, hfd_1] at hle; dsimp only [y] at hle
    rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hb_neg.le h).elim] at hle; linarith

/-- **Classification of pliable horizontal directions in the Engel group**: a horizontal vector
`V = a X₁ + b X₂` (`engelHorVec a b`) in `EngelGroup` is pliable if and only if either `a ≠ 0` or
`a = 0 ∧ b = 0`. -/
theorem isPliableVector_engelHorVec_iff (a b : ℝ) :
    IsPliableVector (G := EngelGroup) (engelHorVec a b) ↔ a ≠ 0 ∨ (a = 0 ∧ b = 0) := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb; simp [isPliableVector_zero_engelGroup]
    · simp [hb, not_isPliableVector_engelHorVec_zero_of_ne_zero hb]
  · simp [ha, isPliableVector_engelHorVec_of_ne_zero ha b]

/-- Vector-level classification of pliable directions in `EngelGroup`: `V ∈ V₁` is pliable if and
only if `V 0 ≠ 0` or `V = 0`. -/
theorem isPliableVector_engel_iff (V : EuclideanSpace ℝ (Fin 2)) :
    IsPliableVector (G := EngelGroup) V ↔ V 0 ≠ 0 ∨ V = 0 := by
  conv_lhs => rw [← engelHorVec_eta V]
  rw [isPliableVector_engelHorVec_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨h0, h1⟩; rw [← engelHorVec_eta V, h0, h1, engelHorVec_zero_zero]
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- Characterization of the non-pliable line $\mathrm{span}\{X_2\}$ in horizontal coordinates:
`V ∈ Submodule.span ℝ {engelHorVec 0 1} ↔ V 0 = 0`. -/
@[simp, grind =]
theorem mem_span_engelX2_iff (V : EuclideanSpace ℝ (Fin 2)) :
    V ∈ Submodule.span ℝ {engelHorVec 0 1} ↔ V 0 = 0 := by
  rw [Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨r, rfl⟩; simp, fun h0 ↦ ⟨V 1, by ext i; fin_cases i <;> simp [h0]⟩⟩

/-- Every horizontal vector outside $\mathrm{span}\{X_2\}$ is pliable in `EngelGroup`. -/
theorem isPliableVector_of_notMem_span_engelX2 {V : EuclideanSpace ℝ (Fin 2)}
    (hV : V ∉ Submodule.span ℝ {engelHorVec 0 1}) :
    IsPliableVector (G := EngelGroup) V := by
  rw [mem_span_engelX2_iff] at hV
  exact (isPliableVector_engel_iff V).mpr (Or.inl hV)

/-- The Engel group is **not** a pliable Carnot group (`X₂ = engelHorVec 0 1` is non-pliable). -/
theorem not_isPliableGroup_engelGroup : ¬ IsPliableGroup EngelGroup := by
  rw [isPliableGroup_def]; intro hall
  exact not_isPliableVector_engelHorVec_zero_of_ne_zero one_ne_zero (hall (engelHorVec 0 1))

end Papers.arxiv_2505_14678
