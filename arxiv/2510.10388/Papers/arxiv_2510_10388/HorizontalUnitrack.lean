module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10388.NaturalParam

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MetricVariation

/-!
# Horizontal Unitrack Dynamics: Theorems A and F

Formalization of the modified bicycle map `φ : Y → Y` in Section 3 and the arc-length and
vertical-amplitude monotonicity theorems (Theorems A and F) in Section 4 of Ivan Molodyk,
*On the Complexity of Bicycle Unitracks* (`arXiv:2510.10388`). For Theorem C (oriented area),
see `Papers.arxiv_2510_10388.OrientedArea`.

## Main declarations

* `HorizontalUnitrack`: accessors (`a`, `b`, `toFun`, `domain`, `x`, `y`, `vel`, `unitTangent`,
  `curveLength`) and endpoint properties.
* `unitrackMap`, `unitrackIter`: the modified bicycle map `φ : Y → Y` given by
  `γ ↦ γ + T - (1, 0)` and its iterates `γ_n = φ^n(γ_0)`, together with well-definedness
  `isHorizontalUnitrack_unitrackMap`.
* `HorizontalUnitrack.IsTrivial`, `isTrivial_iff_curveLength_eq_one`, `straightUnitrack`:
  characterization of trivial (straight horizontal) unitracks.
* `curveLength_unitrackIter_monotone`, `curveLength_unitrackIter_strictMono`: monotonicity and
  **Theorem A** (strict growth of arc length for non-trivial seeds).
* `horizontalAmplitude`, `verticalAmplitude`, `horizontalAmplitude_le_curveLength`.
* `maxY_lt_unitrackMap_of_not_isTrivial`, `unitrackMap_minY_lt_of_not_isTrivial`,
  `verticalAmplitude_lt_unitrackMap`, `verticalAmplitude_unitrackIter_strictMono`: **Theorem F**
  and strict vertical extremum expansion for non-trivial horizontal unitracks.

## Source correspondence

* Section 3, modified map `φ : Y → Y`: `unitrackMap`, `unitrackIter`
* Section 3, Proposition 3.1 (well-definedness of `φ`): `isHorizontalUnitrack_unitrackMap`
* Section 1 / 4, Theorem A: `curveLength_unitrackIter_monotone`,
  `curveLength_unitrackIter_strictMono`
* Section 4, horizontal and vertical amplitudes: `horizontalAmplitude`, `verticalAmplitude`
* Section 4, Remark (Theorem F): `maxY_lt_unitrackMap_of_not_isTrivial`,
  `unitrackMap_minY_lt_of_not_isTrivial`, `verticalAmplitude_lt_unitrackMap`,
  `verticalAmplitude_unitrackIter_strictMono`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10388

/-! ### Accessors and endpoint properties of `HorizontalUnitrack` -/

namespace HorizontalUnitrack

/-- Underlying immersed planar curve. -/
def toCurve (γ : HorizontalUnitrack) : ImmersedPlanarCurve := γ.1

/-- Left endpoint of the parameter interval. -/
def a (γ : HorizontalUnitrack) : ℝ := γ.1.a

/-- Right endpoint of the parameter interval. -/
def b (γ : HorizontalUnitrack) : ℝ := γ.1.b

/-- Parametrized map `ℝ → ℝ²`. -/
def toFun (γ : HorizontalUnitrack) : ℝ → EuclideanSpace ℝ (Fin 2) := γ.1.toFun

/-- Closed parameter interval `[γ.a, γ.b]`. -/
def domain (γ : HorizontalUnitrack) : Set ℝ := γ.1.domain

/-- Horizontal coordinate `x(t)`. -/
def x (γ : HorizontalUnitrack) (t : ℝ) : ℝ := γ.1.x t

/-- Vertical coordinate `y(t)`. -/
def y (γ : HorizontalUnitrack) (t : ℝ) : ℝ := γ.1.y t

/-- Velocity vector `derivWithin γ.toFun γ.domain t`. -/
noncomputable def vel (γ : HorizontalUnitrack) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := γ.1.vel t

/-- Unit tangent vector `γ.vel t / ‖γ.vel t‖`. -/
noncomputable def unitTangent (γ : HorizontalUnitrack) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ.1.unitTangent t

/-- Arc length of `γ`. -/
noncomputable def curveLength (γ : HorizontalUnitrack) : ℝ := γ.1.curveLength

theorem hab (γ : HorizontalUnitrack) : γ.a < γ.b := γ.1.hab

@[ext]
theorem ext {γ₁ γ₂ : HorizontalUnitrack}
    (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b) (hfun : γ₁.toFun = γ₂.toFun) : γ₁ = γ₂ :=
  Subtype.ext (ImmersedPlanarCurve.ext ha hb hfun)

theorem isHorizontalUnitrack (γ : HorizontalUnitrack) : γ.toCurve.IsHorizontalUnitrack := γ.2

theorem toFun_a (γ : HorizontalUnitrack) : γ.toFun γ.a = planePt 0 0 := γ.2.1

theorem toFun_b (γ : HorizontalUnitrack) : γ.toFun γ.b = planePt 1 0 := γ.2.2.1

@[simp]
theorem x_a (γ : HorizontalUnitrack) : γ.x γ.a = 0 := by
  change planeX (γ.toFun γ.a) = 0
  rw [γ.toFun_a, planeX_planePt]

@[simp]
theorem x_b (γ : HorizontalUnitrack) : γ.x γ.b = 1 := by
  change planeX (γ.toFun γ.b) = 1
  rw [γ.toFun_b, planeX_planePt]

@[simp]
theorem y_a (γ : HorizontalUnitrack) : γ.y γ.a = 0 := by
  change planeY (γ.toFun γ.a) = 0
  rw [γ.toFun_a, planeY_planePt]

@[simp]
theorem y_b (γ : HorizontalUnitrack) : γ.y γ.b = 0 := by
  change planeY (γ.toFun γ.b) = 0
  rw [γ.toFun_b, planeY_planePt]

theorem unitTangent_a (γ : HorizontalUnitrack) : γ.unitTangent γ.a = planePt 1 0 :=
  ((isHorizontalUnitrack_iff_unitTangent γ.toCurve).1 γ.2).2.2.1

theorem unitTangent_b (γ : HorizontalUnitrack) : γ.unitTangent γ.b = planePt 1 0 :=
  ((isHorizontalUnitrack_iff_unitTangent γ.toCurve).1 γ.2).2.2.2.1

theorem iteratedDerivWithin_unitTangent_a (γ : HorizontalUnitrack) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDerivWithin k γ.unitTangent γ.domain γ.a = 0 :=
  (((isHorizontalUnitrack_iff_unitTangent γ.toCurve).1 γ.2).2.2.2.2 k hk).1

theorem iteratedDerivWithin_unitTangent_b (γ : HorizontalUnitrack) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDerivWithin k γ.unitTangent γ.domain γ.b = 0 :=
  (((isHorizontalUnitrack_iff_unitTangent γ.toCurve).1 γ.2).2.2.2.2 k hk).2

end HorizontalUnitrack

/-! ### The modified bicycle map `φ : Y → Y` -/

/-- Pointwise formula for the modified bicycle map `φ(γ)(t) = γ(t) + T(t) - (1, 0)`. -/
noncomputable def unitrackMapFun (γ : ImmersedPlanarCurve) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  bicycleMapFun γ t - planePt 1 0

/-- Underlying `PlanarCurve` of `unitrackMap` before packaging immersion and flatness. -/
noncomputable def unitrackMapCurve (γ : ImmersedPlanarCurve) : PlanarCurve :=
  ⟨γ.a, γ.b, unitrackMapFun γ⟩

theorem vel_unitrackMapCurve (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    (unitrackMapCurve γ).vel t = (bicycleMap γ).vel t := by
  have hd : HasDerivWithinAt (unitrackMapFun γ)
      ((bicycleMap γ).vel t - 0) γ.domain t :=
    ((bicycleMap γ).hasDerivWithinAt_toFun ht).sub (hasDerivWithinAt_const t γ.domain _)
  rw [sub_zero] at hd
  exact hd.derivWithin (γ.uniqueDiffOn_domain t ht)

/-- The modified bicycle map sends immersed curves to immersed curves. -/
theorem isImmersed_unitrackMapCurve (γ : ImmersedPlanarCurve) :
    (unitrackMapCurve γ).IsImmersed := by
  refine ⟨γ.hab, (bicycleMap γ).contDiffOn.sub contDiffOn_const, fun t ht ↦ ?_⟩
  change (unitrackMapCurve γ).vel t ≠ 0
  rw [vel_unitrackMapCurve γ ht]
  exact (bicycleMap γ).immersed t ht

/-- **Proposition 3.1**: if `γ ∈ Y`, then `φ(γ) = γ + T - (1, 0)` belongs to `Y`. -/
theorem isHorizontalUnitrack_unitrackMap (γ : ImmersedPlanarCurve)
    (hγ : γ.IsHorizontalUnitrack) :
    ImmersedPlanarCurve.IsHorizontalUnitrack
      ⟨unitrackMapCurve γ, isImmersed_unitrackMapCurve γ⟩ := by
  let φγ : ImmersedPlanarCurve := ⟨unitrackMapCurve γ, isImmersed_unitrackMapCurve γ⟩
  change φγ.IsHorizontalUnitrack
  rw [isHorizontalUnitrack_iff_unitTangent] at hγ ⊢
  rcases hγ with ⟨ha, hb, hta, htb, hflat⟩
  have hvel_eq : EqOn φγ.vel (fun t ↦ γ.vel t + derivWithin γ.unitTangent γ.domain t)
      γ.domain := fun t ht ↦ by
    change (unitrackMapCurve γ).vel t = _
    rw [vel_unitrackMapCurve γ ht, bicycleMap_vel γ ht]
  have hderiv_unit : ContDiffOn ℝ ∞ (derivWithin γ.unitTangent γ.domain) γ.domain :=
    γ.contDiffOn_unitTangent.derivWithin γ.uniqueDiffOn_domain (by simp)
  have hvel_a : ∀ k : ℕ, iteratedDerivWithin k φγ.vel γ.domain γ.a =
      iteratedDerivWithin k γ.vel γ.domain γ.a := fun k ↦ by
    rw [iteratedDerivWithin_congr hvel_eq γ.a_mem_domain]
    change iteratedDerivWithin k (γ.vel + derivWithin γ.unitTangent γ.domain) γ.domain γ.a = _
    rw [iteratedDerivWithin_add γ.a_mem_domain γ.uniqueDiffOn_domain
        ((γ.contDiffOn_vel.contDiffWithinAt γ.a_mem_domain).of_le (by simp))
        ((hderiv_unit.contDiffWithinAt γ.a_mem_domain).of_le (by simp)),
      ← iteratedDerivWithin_succ', (hflat (k + 1) (by omega)).1, add_zero]
  have hvel_b : ∀ k : ℕ, iteratedDerivWithin k φγ.vel γ.domain γ.b =
      iteratedDerivWithin k γ.vel γ.domain γ.b := fun k ↦ by
    rw [iteratedDerivWithin_congr hvel_eq γ.b_mem_domain]
    change iteratedDerivWithin k (γ.vel + derivWithin γ.unitTangent γ.domain) γ.domain γ.b = _
    rw [iteratedDerivWithin_add γ.b_mem_domain γ.uniqueDiffOn_domain
        ((γ.contDiffOn_vel.contDiffWithinAt γ.b_mem_domain).of_le (by simp))
        ((hderiv_unit.contDiffWithinAt γ.b_mem_domain).of_le (by simp)),
      ← iteratedDerivWithin_succ', (hflat (k + 1) (by omega)).2, add_zero]
  have hunit_a : ∀ k : ℕ, iteratedDerivWithin k φγ.unitTangent γ.domain γ.a =
      iteratedDerivWithin k γ.unitTangent γ.domain γ.a :=
    iteratedDerivWithin_unitTangent_eq_of_vel_eq γ.uniqueDiffOn_domain φγ.contDiffOn_vel
      γ.contDiffOn_vel φγ.immersed γ.immersed γ.a_mem_domain hvel_a
  have hunit_b : ∀ k : ℕ, iteratedDerivWithin k φγ.unitTangent γ.domain γ.b =
      iteratedDerivWithin k γ.unitTangent γ.domain γ.b :=
    iteratedDerivWithin_unitTangent_eq_of_vel_eq γ.uniqueDiffOn_domain φγ.contDiffOn_vel
      γ.contDiffOn_vel φγ.immersed γ.immersed γ.b_mem_domain hvel_b
  refine ⟨?_, ?_, ?_, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩
  · change γ.toFun γ.a + γ.unitTangent γ.a - planePt 1 0 = planePt 0 0
    rw [ha, hta]
    simp
  · change γ.toFun γ.b + γ.unitTangent γ.b - planePt 1 0 = planePt 1 0
    rw [hb, htb]
    simp
  · change φγ.unitTangent γ.a = planePt 1 0
    simpa [hta] using hunit_a 0
  · change φγ.unitTangent γ.b = planePt 1 0
    simpa [htb] using hunit_b 0
  · change iteratedDerivWithin k φγ.unitTangent γ.domain γ.a = 0
    rw [hunit_a k, (hflat k hk).1]
  · change iteratedDerivWithin k φγ.unitTangent γ.domain γ.b = 0
    rw [hunit_b k, (hflat k hk).2]

/-- The modified bicycle map `φ : Y → Y` on horizontal unitracks. -/
noncomputable def unitrackMap (γ : HorizontalUnitrack) : HorizontalUnitrack :=
  ⟨⟨unitrackMapCurve γ.toCurve, isImmersed_unitrackMapCurve γ.toCurve⟩,
    isHorizontalUnitrack_unitrackMap γ.toCurve γ.2⟩

/-- The `n`-th iterate `γ_n = φ^n(γ_0)` in `Y`. -/
noncomputable def unitrackIter (γ₀ : HorizontalUnitrack) (n : ℕ) : HorizontalUnitrack :=
  unitrackMap^[n] γ₀

@[simp]
theorem unitrackIter_zero (γ₀ : HorizontalUnitrack) : unitrackIter γ₀ 0 = γ₀ := rfl

@[simp]
theorem unitrackIter_succ (γ₀ : HorizontalUnitrack) (n : ℕ) :
    unitrackIter γ₀ (n + 1) = unitrackMap (unitrackIter γ₀ n) :=
  Function.iterate_succ_apply' unitrackMap n γ₀

@[simp]
theorem unitrackMap_a (γ : HorizontalUnitrack) : (unitrackMap γ).a = γ.a := rfl

@[simp]
theorem unitrackMap_b (γ : HorizontalUnitrack) : (unitrackMap γ).b = γ.b := rfl

@[simp]
theorem unitrackMap_domain (γ : HorizontalUnitrack) : (unitrackMap γ).domain = γ.domain := rfl

theorem unitrackMap_toFun (γ : HorizontalUnitrack) (t : ℝ) :
    (unitrackMap γ).toFun t = γ.toFun t + γ.unitTangent t - planePt 1 0 := rfl

@[simp]
theorem unitrackIter_a (γ₀ : HorizontalUnitrack) (n : ℕ) : (unitrackIter γ₀ n).a = γ₀.a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unitrackIter_succ, ih]

@[simp]
theorem unitrackIter_b (γ₀ : HorizontalUnitrack) (n : ℕ) : (unitrackIter γ₀ n).b = γ₀.b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unitrackIter_succ, ih]

@[simp]
theorem unitrackIter_domain (γ₀ : HorizontalUnitrack) (n : ℕ) :
    (unitrackIter γ₀ n).domain = γ₀.domain := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unitrackIter_succ, ih]

theorem unitrackMap_x (γ : HorizontalUnitrack) (t : ℝ) :
    (unitrackMap γ).x t = γ.x t + planeX (γ.unitTangent t) - 1 := by
  change planeX (γ.toFun t + γ.unitTangent t - planePt 1 0) = _
  simp
  rfl

theorem unitrackMap_y (γ : HorizontalUnitrack) (t : ℝ) :
    (unitrackMap γ).y t = (bicycleMap γ.toCurve).y t := by
  change planeY (bicycleMapFun γ.toCurve t - planePt 1 0) = planeY (bicycleMapFun γ.toCurve t)
  simp

theorem curveLength_unitrackMap_eq_bicycleMap (γ : HorizontalUnitrack) :
    (unitrackMap γ).curveLength = (bicycleMap γ.toCurve).curveLength := by
  change ∫ t in γ.a..γ.b, ‖(unitrackMapCurve γ.toCurve).vel t‖ =
    ∫ t in γ.a..γ.b, ‖(bicycleMap γ.toCurve).vel t‖
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le γ.hab.le] at ht
  rw [vel_unitrackMapCurve γ.toCurve ht]

theorem maxY_unitrackMap_eq_bicycleMap (γ : HorizontalUnitrack) :
    (unitrackMap γ).toCurve.1.maxY = (bicycleMap γ.toCurve).1.maxY := by
  change sSup ((unitrackMap γ).y '' γ.domain) = sSup ((bicycleMap γ.toCurve).y '' γ.domain)
  congr 1
  ext z
  simp [unitrackMap_y]

theorem minY_unitrackMap_eq_bicycleMap (γ : HorizontalUnitrack) :
    (unitrackMap γ).toCurve.1.minY = (bicycleMap γ.toCurve).1.minY := by
  change sInf ((unitrackMap γ).y '' γ.domain) = sInf ((bicycleMap γ.toCurve).y '' γ.domain)
  congr 1
  ext z
  simp [unitrackMap_y]

/-! ### Trivial unitracks and Theorem A -/

/-- A horizontal unitrack is trivial if `y(t) = 0` identically on `[a, b]`. -/
def HorizontalUnitrack.IsTrivial (γ : HorizontalUnitrack) : Prop :=
  ∀ t ∈ γ.domain, γ.y t = 0

theorem HorizontalUnitrack.isTrivial_def (γ : HorizontalUnitrack) :
    γ.IsTrivial ↔ ∀ t ∈ γ.domain, γ.y t = 0 :=
  Iff.rfl

/-- Every horizontal unitrack has length at least `1`. -/
theorem one_le_curveLength (γ : HorizontalUnitrack) : 1 ≤ γ.curveLength := by
  have hdist := γ.toCurve.dist_endpoints_le_curveLength
  have h1 : ‖γ.toCurve.toFun γ.toCurve.b - γ.toCurve.toFun γ.toCurve.a‖ = 1 := by
    change ‖γ.toFun γ.b - γ.toFun γ.a‖ = 1
    rw [γ.toFun_a, γ.toFun_b]
    have hsub : planePt 1 0 - planePt 0 0 = planePt 1 0 := by
      ext i
      fin_cases i <;> simp
    rw [hsub]
    have hsq : ‖planePt 1 0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_planeX_sq_add_planeY_sq]
      simp
    nlinarith [norm_nonneg (planePt 1 0)]
  exact h1 ▸ hdist

theorem isTrivial_iff_const_unitTangent (γ : HorizontalUnitrack) :
    γ.IsTrivial ↔ ∀ t ∈ γ.domain, γ.unitTangent t = γ.unitTangent γ.a := by
  constructor
  · intro htriv
    have hy0 : ∀ t ∈ γ.domain, derivWithin γ.toCurve.y γ.toCurve.domain t = 0 := fun t ht ↦ by
      have hc : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 γ.domain t :=
        hasDerivWithinAt_const t γ.domain (0 : ℝ)
      have hsame : HasDerivWithinAt γ.toCurve.y 0 γ.domain t :=
        hc.congr (fun u hu ↦ htriv u hu) (htriv t ht)
      exact hsame.derivWithin (γ.toCurve.uniqueDiffOn_domain t ht)
    have hTy0 : ∀ t ∈ γ.domain, planeY (γ.unitTangent t) = 0 := fun t ht ↦ by
      change planeY (‖γ.toCurve.vel t‖⁻¹ • γ.toCurve.vel t) = 0
      rw [planeY_smul, ← γ.toCurve.derivWithin_y ht, hy0 t ht, mul_zero]
    have hTx_sq : ∀ t ∈ γ.domain, planeX (γ.unitTangent t) ^ 2 = 1 := fun t ht ↦ by
      have h1 : ‖γ.unitTangent t‖ ^ 2 = 1 := by
        change ‖γ.toCurve.unitTangent t‖ ^ 2 = 1
        rw [γ.toCurve.norm_unitTangent ht, one_pow]
      rw [norm_sq_eq_planeX_sq_add_planeY_sq, hTy0 t ht] at h1
      linarith
    have hTx_ne : ∀ t ∈ γ.domain, planeX (γ.unitTangent t) ≠ 0 := fun t ht h0 ↦ by
      have hsq := hTx_sq t ht
      rw [h0] at hsq
      norm_num at hsq
    have hTx_pos : ∀ t ∈ γ.domain, 0 < planeX (γ.unitTangent t) := by
      intro t ht
      by_contra hle
      push Not at hle
      have hlt : planeX (γ.unitTangent t) < 0 := lt_of_le_of_ne hle (hTx_ne t ht)
      have ha_pos : 0 < planeX (γ.unitTangent γ.a) := by
        rw [γ.unitTangent_a, planeX_planePt]
        exact zero_lt_one
      have hcont : ContinuousOn (fun u ↦ planeX (γ.unitTangent u)) γ.domain :=
        continuous_planeX.comp_continuousOn γ.toCurve.continuousOn_unitTangent
      have hivt : (0 : ℝ) ∈ (fun u ↦ planeX (γ.unitTangent u)) '' Icc γ.a t :=
        intermediate_value_Icc' ht.1 (hcont.mono fun u hu ↦ ⟨hu.1, hu.2.trans ht.2⟩)
          ⟨hlt.le, ha_pos.le⟩
      rcases hivt with ⟨u, hu, hu0⟩
      exact hTx_ne u ⟨hu.1, hu.2.trans ht.2⟩ hu0
    intro t ht
    have hTx1 : planeX (γ.unitTangent t) = 1 := by
      have hsq := hTx_sq t ht
      have hpos := hTx_pos t ht
      nlinarith
    rw [γ.unitTangent_a]
    exact planePt_ext hTx1 (hTy0 t ht)
  · intro hconst t ht
    have hTy0 : ∀ u ∈ γ.domain, derivWithin γ.toCurve.y γ.toCurve.domain u = 0 := fun u hu ↦ by
      rw [γ.toCurve.derivWithin_y hu]
      have hvel : γ.toCurve.vel u = ‖γ.toCurve.vel u‖ • γ.unitTangent u := by
        change γ.toCurve.vel u = ‖γ.toCurve.vel u‖ • γ.toCurve.unitTangent u
        rw [ImmersedPlanarCurve.unitTangent_def, smul_smul,
          mul_inv_cancel₀ (γ.toCurve.norm_vel_pos hu).ne', one_smul]
      rw [hvel, planeY_smul, hconst u hu, γ.unitTangent_a, planeY_planePt, mul_zero]
    have hy_const : γ.y t = γ.y γ.a := by
      refine (convex_Icc γ.a γ.b).is_const_of_fderivWithin_eq_zero
        γ.toCurve.differentiableOn_y (fun v hv ↦ ContinuousLinearMap.ext_ring ?_)
        ht γ.toCurve.a_mem_domain
      have hd := (γ.toCurve.differentiableOn_y v hv).hasDerivWithinAt.hasFDerivWithinAt
      change (fderivWithin ℝ γ.toCurve.y γ.toCurve.domain v) 1 = (0 : ℝ →L[ℝ] ℝ) 1
      rw [hd.fderivWithin (γ.toCurve.uniqueDiffOn_domain v hv)]
      simpa using hTy0 v hv
    rw [hy_const, γ.y_a]

/-- A horizontal unitrack is trivial if and only if its arc length equals `1`. -/
theorem isTrivial_iff_curveLength_eq_one (γ : HorizontalUnitrack) :
    γ.IsTrivial ↔ γ.curveLength = 1 := by
  let c := γ.toCurve
  constructor
  · intro htriv
    have hconst := (isTrivial_iff_const_unitTangent γ).1 htriv
    have hvel_x : ∀ t ∈ c.domain, ‖c.vel t‖ = derivWithin c.x c.domain t := by
      intro t ht
      have hvel : c.vel t = ‖c.vel t‖ • c.unitTangent t := by
        rw [ImmersedPlanarCurve.unitTangent_def, smul_smul,
          mul_inv_cancel₀ (c.norm_vel_pos ht).ne', one_smul]
      rw [c.derivWithin_x ht]
      have hcu : c.unitTangent t = planePt 1 0 := (hconst t ht).trans γ.unitTangent_a
      conv_rhs => rw [hvel, planeX_smul, hcu, planeX_planePt, mul_one]
    have hint_x : IntervalIntegrable (derivWithin c.x c.domain) volume c.a c.b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le c.hab.le]
      exact c.continuousOn_norm_vel.congr fun t ht ↦ (hvel_x t ht).symm
    have hftc : ∫ t in c.a..c.b, derivWithin c.x c.domain t = c.x c.b - c.x c.a := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le c.hab.le
        c.continuousOn_x (fun t ht ↦ ?_) hint_x
      have hdom : c.domain ∈ 𝓝[>] t :=
        mem_nhdsWithin.mpr ⟨Iio c.b, isOpen_Iio, ht.2,
          fun u hu ↦ ⟨ht.1.le.trans hu.2.le, hu.1.le⟩⟩
      exact ((c.differentiableOn_x t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt).mono_of_mem_nhdsWithin hdom
    change ∫ t in c.a..c.b, ‖c.vel t‖ = 1
    have hcongr : ∫ t in c.a..c.b, ‖c.vel t‖ = ∫ t in c.a..c.b, derivWithin c.x c.domain t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le c.hab.le] at ht
        exact hvel_x t ht
    rw [hcongr, hftc]
    change γ.x γ.b - γ.x γ.a = 1
    rw [γ.x_b, γ.x_a, sub_zero]
  · intro hlen
    have hdiff_nonneg : ∀ t ∈ c.domain, 0 ≤ ‖c.vel t‖ - derivWithin c.x c.domain t := fun t ht ↦ by
      rw [c.derivWithin_x ht, sub_nonneg]
      have hsq : planeX (c.vel t) ^ 2 ≤ ‖c.vel t‖ ^ 2 := by
        rw [norm_sq_eq_planeX_sq_add_planeY_sq]
        linarith [sq_nonneg (planeY (c.vel t))]
      exact (le_abs_self _).trans (abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _)))
    have hcont_x' : ContinuousOn (derivWithin c.x c.domain) c.domain :=
      (continuous_planeX.comp_continuousOn c.continuousOn_vel).congr fun t ht ↦ c.derivWithin_x ht
    have hint_x' : IntervalIntegrable (derivWithin c.x c.domain) volume c.a c.b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le c.hab.le]
      exact hcont_x'
    have hftc : ∫ t in c.a..c.b, derivWithin c.x c.domain t = 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le c.hab.le
        c.continuousOn_x (fun t ht ↦ by
          have hdom : c.domain ∈ 𝓝[>] t :=
            mem_nhdsWithin.mpr ⟨Iio c.b, isOpen_Iio, ht.2,
              fun u hu ↦ ⟨ht.1.le.trans hu.2.le, hu.1.le⟩⟩
          exact ((c.differentiableOn_x t
            (Ioo_subset_Icc_self ht)).hasDerivWithinAt).mono_of_mem_nhdsWithin hdom) hint_x'
      have hxba : c.x c.b - c.x c.a = 1 := by
        change γ.x γ.b - γ.x γ.a = 1
        rw [γ.x_b, γ.x_a, sub_zero]
      linarith
    have hint0 : ∫ t in c.a..c.b, (‖c.vel t‖ - derivWithin c.x c.domain t) = 0 := by
      rw [intervalIntegral.integral_sub c.intervalIntegrable_norm_vel hint_x']
      change c.curveLength - ∫ t in c.a..c.b, derivWithin c.x c.domain t = 0
      change γ.curveLength - ∫ t in c.a..c.b, derivWithin c.x c.domain t = 0
      linarith
    have hzero := eq_zero_of_integral_eq_zero_of_nonneg c.hab
      (c.continuousOn_norm_vel.sub hcont_x') hdiff_nonneg hint0
    have hy0 : ∀ t ∈ c.domain, derivWithin c.y c.domain t = 0 := fun t ht ↦ by
      have heq : ‖c.vel t‖ = planeX (c.vel t) := by
        have := hzero t ht
        dsimp only [Pi.sub_apply] at this
        rw [c.derivWithin_x ht] at this
        linarith
      have hsq : ‖c.vel t‖ ^ 2 = planeX (c.vel t) ^ 2 := by rw [heq]
      rw [norm_sq_eq_planeX_sq_add_planeY_sq] at hsq
      have hpy2 : planeY (c.vel t) ^ 2 = 0 := by linarith
      rw [c.derivWithin_y ht]
      exact sq_eq_zero_iff.mp hpy2
    intro t ht
    have hy_const : c.y t = c.y c.a := by
      refine (convex_Icc c.a c.b).is_const_of_fderivWithin_eq_zero
        c.differentiableOn_y (fun v hv ↦ ContinuousLinearMap.ext_ring ?_)
        ht c.a_mem_domain
      have hd := (c.differentiableOn_y v hv).hasDerivWithinAt.hasFDerivWithinAt
      change (fderivWithin ℝ c.y c.domain v) 1 = (0 : ℝ →L[ℝ] ℝ) 1
      rw [hd.fderivWithin (c.uniqueDiffOn_domain v hv)]
      simpa using hy0 v hv
    change c.y t = 0
    rw [hy_const]
    exact γ.y_a

theorem one_lt_curveLength_of_not_isTrivial {γ : HorizontalUnitrack} (h : ¬ γ.IsTrivial) :
    1 < γ.curveLength :=
  lt_of_le_of_ne (one_le_curveLength γ)
    (fun heq ↦ h ((isTrivial_iff_curveLength_eq_one γ).mpr heq.symm))

theorem isTrivial_unitrackMap_iff (γ : HorizontalUnitrack) :
    (unitrackMap γ).IsTrivial ↔ γ.IsTrivial := by
  constructor
  · intro hphi
    rw [isTrivial_iff_curveLength_eq_one] at hphi ⊢
    have hle1 : 1 ≤ γ.curveLength := one_le_curveLength γ
    have hle2 : γ.curveLength ≤ (unitrackMap γ).curveLength := by
      rw [curveLength_unitrackMap_eq_bicycleMap]
      exact curveLength_le_bicycleMap γ.toCurve
    linarith
  · intro htriv t ht
    have hconst := (isTrivial_iff_const_unitTangent γ).1 htriv t ht
    rw [unitrackMap_y, bicycleMap_y]
    have hyt : γ.toCurve.y t = 0 := htriv t ht
    have hut : γ.toCurve.unitTangent t = planePt 1 0 := hconst.trans γ.unitTangent_a
    rw [hyt, hut, planeY_planePt, zero_add]

theorem not_isTrivial_unitrackIter {γ₀ : HorizontalUnitrack} (h : ¬ γ₀.IsTrivial) :
    ∀ n : ℕ, ¬ (unitrackIter γ₀ n).IsTrivial
  | 0 => h
  | n + 1 => fun htriv ↦ by
    rw [unitrackIter_succ, isTrivial_unitrackMap_iff] at htriv
    exact not_isTrivial_unitrackIter h n htriv

/-- The canonical straight horizontal unitrack `t ↦ (t, 0)` on `[0, 1]`. -/
noncomputable def straightUnitrack : HorizontalUnitrack :=
  let c : PlanarCurve := ⟨0, 1, fun t ↦ planePt t 0⟩
  have hc_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ planePt t 0) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  have hc_hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ planePt u 0) (planePt 1 0) t := fun t ↦ by
    have h1 : (fun u : ℝ ↦ planePt u 0) = fun u : ℝ ↦ u • planePt 1 0 := by
      funext u
      apply planePt_ext <;> simp
    rw [h1]
    simpa using (hasDerivAt_id t).smul_const (planePt 1 0)
  let γ : ImmersedPlanarCurve :=
    ⟨c, ⟨zero_lt_one, hc_cd.contDiffOn, fun t ht ↦ by
      change derivWithin (fun u ↦ planePt u 0) (Icc 0 1) t ≠ 0
      rw [(hc_hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      intro h0
      have : planeX (planePt 1 0) = 0 := by rw [h0, planeX_zero]
      simp at this⟩⟩
  ⟨γ, (isHorizontalUnitrack_iff_unitTangent γ).2 <| by
    have hunit : EqOn γ.unitTangent (fun _ ↦ planePt 1 0) γ.domain := fun t ht ↦ by
      have hv : γ.vel t = planePt 1 0 :=
        (hc_hd t).hasDerivWithinAt.derivWithin (γ.uniqueDiffOn_domain t ht)
      rw [ImmersedPlanarCurve.unitTangent_def, hv]
      have hn : ‖planePt 1 0‖ = 1 := by
        have hsq : ‖planePt 1 0‖ ^ 2 = 1 := by
          rw [norm_sq_eq_planeX_sq_add_planeY_sq]
          simp
        nlinarith [norm_nonneg (planePt 1 0)]
      rw [hn, inv_one, one_smul]
    refine ⟨rfl, rfl, hunit γ.a_mem_domain, hunit γ.b_mem_domain, fun k hk ↦ ⟨?_, ?_⟩⟩
    · rw [iteratedDerivWithin_congr hunit γ.a_mem_domain, iteratedDerivWithin_const]
      simp [Nat.ne_of_gt hk]
    · rw [iteratedDerivWithin_congr hunit γ.b_mem_domain, iteratedDerivWithin_const]
      simp [Nat.ne_of_gt hk]⟩

theorem straightUnitrack_isTrivial : straightUnitrack.IsTrivial := fun _ _ ↦ rfl

theorem unitrackMap_straightUnitrack :
    ∀ t ∈ straightUnitrack.domain,
      (unitrackMap straightUnitrack).toFun t = straightUnitrack.toFun t := by
  intro t ht
  have hconst := (isTrivial_iff_const_unitTangent straightUnitrack).1 straightUnitrack_isTrivial
  rw [unitrackMap_toFun, hconst t ht, straightUnitrack.unitTangent_a]
  ext i
  fin_cases i <;> simp [HorizontalUnitrack.toFun, straightUnitrack]

/-- For every horizontal unitrack `γ₀` (including trivial ones), the arc length of
`γ_n = φ^n(γ₀)` is monotonically non-decreasing in `n`. -/
theorem curveLength_unitrackIter_monotone (γ₀ : HorizontalUnitrack) :
    Monotone (fun n ↦ (unitrackIter γ₀ n).curveLength) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [unitrackIter_succ, curveLength_unitrackMap_eq_bicycleMap]
  exact curveLength_le_bicycleMap (unitrackIter γ₀ n).toCurve

/-- **Theorem A**: For every non-trivial horizontal unitrack `γ₀`, the arc length of `γ_n = φ^n(γ₀)`
is strictly increasing with `n`. -/
theorem curveLength_unitrackIter_strictMono (γ₀ : HorizontalUnitrack) (h : ¬ γ₀.IsTrivial) :
    StrictMono (fun n ↦ (unitrackIter γ₀ n).curveLength) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hnot := not_isTrivial_unitrackIter h n
  have hnc : ∃ t ∈ (unitrackIter γ₀ n).domain,
      (unitrackIter γ₀ n).unitTangent t ≠
        (unitrackIter γ₀ n).unitTangent (unitrackIter γ₀ n).a := by
    by_contra hconst
    push Not at hconst
    exact hnot ((isTrivial_iff_const_unitTangent _).2 hconst)
  rw [unitrackIter_succ, curveLength_unitrackMap_eq_bicycleMap]
  exact curveLength_lt_bicycleMap_of_not_const_unitTangent (unitrackIter γ₀ n).toCurve hnc

/-! ### Amplitudes and Theorem F -/

/-- The horizontal amplitude `H(γ) = max x - min x` of a planar curve. -/
noncomputable def horizontalAmplitude (γ : PlanarCurve) : ℝ :=
  sSup (γ.x '' γ.domain) - sInf (γ.x '' γ.domain)

/-- The vertical amplitude `V(γ) = max y - min y` of a planar curve. -/
noncomputable def verticalAmplitude (γ : PlanarCurve) : ℝ :=
  γ.maxY - γ.minY

theorem horizontalAmplitude_def (γ : PlanarCurve) :
    horizontalAmplitude γ = sSup (γ.x '' γ.domain) - sInf (γ.x '' γ.domain) :=
  rfl

theorem verticalAmplitude_def (γ : PlanarCurve) :
    verticalAmplitude γ = γ.maxY - γ.minY :=
  rfl

/-- Horizontal amplitude is bounded above by arc length. -/
theorem horizontalAmplitude_le_curveLength (γ : ImmersedPlanarCurve) :
    horizontalAmplitude γ.1 ≤ γ.curveLength := by
  have hcomp : IsCompact (γ.1.x '' γ.1.domain) :=
    isCompact_Icc.image_of_continuousOn γ.continuousOn_x
  have hne : (γ.1.x '' γ.1.domain).Nonempty :=
    (nonempty_Icc.mpr γ.hab.le).image γ.1.x
  obtain ⟨t₂, ht₂, hmax⟩ := hcomp.sSup_mem hne
  obtain ⟨t₁, ht₁, hmin⟩ := hcomp.sInf_mem hne
  have hvar : BoundedVariationOn γ.toFun γ.domain := by
    change eVariationOn γ.toFun (Icc γ.1.a γ.1.b) ≠ ⊤
    rw [TauCeti.eVariationOn_eq_lintegral_enorm_derivWithin (γ.contDiffOn.of_le (by simp))]
    have hint : IntegrableOn (fun t ↦ ‖γ.vel t‖) (Icc γ.1.a γ.1.b) volume :=
      γ.continuousOn_norm_vel.integrableOn_Icc
    have hint' : IntegrableOn (fun t ↦ ‖derivWithin γ.toFun (Icc γ.1.a γ.1.b) t‖)
        (Icc γ.1.a γ.1.b) volume := hint
    exact lt_top_iff_ne_top.mp (by
      simpa [HasFiniteIntegral, eNorm_norm] using hint'.hasFiniteIntegral)
  have hdist : ‖γ.toFun t₂ - γ.toFun t₁‖ ≤ γ.curveLength := by
    have hd := hvar.dist_le ht₂ ht₁
    rwa [dist_eq_norm, ← γ.curveLength_eq_toReal_eVariationOn] at hd
  have hx_le : γ.1.x t₂ - γ.1.x t₁ ≤ ‖γ.toFun t₂ - γ.toFun t₁‖ := by
    have h1 : |planeX (γ.toFun t₂ - γ.toFun t₁)| ≤ ‖γ.toFun t₂ - γ.toFun t₁‖ := by
      have hsq : planeX (γ.toFun t₂ - γ.toFun t₁) ^ 2 ≤ ‖γ.toFun t₂ - γ.toFun t₁‖ ^ 2 := by
        rw [norm_sq_eq_planeX_sq_add_planeY_sq]
        linarith [sq_nonneg (planeY (γ.toFun t₂ - γ.toFun t₁))]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
    have h2 : γ.1.x t₂ - γ.1.x t₁ = planeX (γ.toFun t₂ - γ.toFun t₁) := by
      rw [planeX_sub]
      rfl
    rw [h2]
    exact (le_abs_self _).trans h1
  rw [horizontalAmplitude_def, ← hmax, ← hmin]
  exact hx_le.trans hdist

theorem maxY_le_unitrackMap (γ : HorizontalUnitrack) :
    γ.toCurve.1.maxY ≤ (unitrackMap γ).toCurve.1.maxY := by
  rw [maxY_unitrackMap_eq_bicycleMap]
  by_cases hpos : 0 < γ.toCurve.1.maxY
  · have hleft : γ.toCurve.y γ.toCurve.a < γ.toCurve.1.maxY := by
      change γ.y γ.a < γ.toCurve.1.maxY
      rwa [γ.y_a]
    exact (maxY_lt_bicycleMap_of_left_lt γ.toCurve hleft).le
  · push Not at hpos
    have h0_le : 0 ≤ γ.toCurve.1.maxY := by
      rw [← γ.y_a]
      exact PlanarCurve.le_maxY γ.toCurve.continuousOn_y γ.toCurve.a_mem_domain
    have h0_eq : γ.toCurve.1.maxY = 0 := le_antisymm hpos h0_le
    rw [h0_eq, ← maxY_unitrackMap_eq_bicycleMap, ← (unitrackMap γ).y_a]
    exact PlanarCurve.le_maxY (unitrackMap γ).toCurve.continuousOn_y
      (unitrackMap γ).toCurve.a_mem_domain

theorem unitrackMap_minY_le (γ : HorizontalUnitrack) :
    (unitrackMap γ).toCurve.1.minY ≤ γ.toCurve.1.minY := by
  rw [minY_unitrackMap_eq_bicycleMap]
  by_cases hneg : γ.toCurve.1.minY < 0
  · have hleft : γ.toCurve.1.minY < γ.toCurve.y γ.toCurve.a := by
      change γ.toCurve.1.minY < γ.y γ.a
      rwa [γ.y_a]
    exact (bicycleMap_minY_lt_of_lt_left γ.toCurve hleft).le
  · push Not at hneg
    have hle_0 : γ.toCurve.1.minY ≤ 0 := by
      rw [← γ.y_a]
      exact PlanarCurve.minY_le γ.toCurve.continuousOn_y γ.toCurve.a_mem_domain
    have h0_eq : γ.toCurve.1.minY = 0 := le_antisymm hle_0 hneg
    rw [h0_eq, ← minY_unitrackMap_eq_bicycleMap, ← (unitrackMap γ).y_a]
    exact PlanarCurve.minY_le (unitrackMap γ).toCurve.continuousOn_y
      (unitrackMap γ).toCurve.a_mem_domain

private theorem exists_unitrackMap_y_sign (γ : HorizontalUnitrack) {σ t₀ : ℝ}
    (ht₀ : t₀ ∈ γ.domain) (hσ : σ * γ.y t₀ < 0) :
    ∃ t ∈ (unitrackMap γ).domain, 0 < σ * (unitrackMap γ).y t := by
  have ht₀_ioo : t₀ ∈ Ioo γ.toCurve.a γ.toCurve.b := by
    refine ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩
    · rintro rfl; change σ * γ.y γ.a < 0 at hσ; rw [γ.y_a, mul_zero] at hσ; exact lt_irrefl 0 hσ
    · rintro rfl; change σ * γ.y γ.b < 0 at hσ; rw [γ.y_b, mul_zero] at hσ; exact lt_irrefl 0 hσ
  let s₀ : ℝ := γ.toCurve.arcLength t₀
  have hs₀_ioo : s₀ ∈ Ioo 0 γ.toCurve.curveLength := by
    rw [← γ.toCurve.arcLength_a, ← γ.toCurve.arcLength_b]
    exact ⟨γ.toCurve.strictMonoOn_arcLength γ.toCurve.a_mem_domain ht₀ ht₀_ioo.1,
      γ.toCurve.strictMonoOn_arcLength ht₀ γ.toCurve.b_mem_domain ht₀_ioo.2⟩
  have hys₀ : σ * planeY (γ.toCurve.naturalParam s₀) < 0 := by
    change σ * planeY (γ.toCurve.toFun (γ.toCurve.arcLengthInv (γ.toCurve.arcLength t₀))) < 0
    rwa [γ.toCurve.arcLengthInv_arcLength ht₀]
  let g : ℝ → ℝ := fun s ↦ σ * (Real.exp s * planeY (γ.toCurve.naturalParam s))
  have hsub : Icc s₀ γ.toCurve.curveLength ⊆ γ.toCurve.naturalParamDomain :=
    fun s hs ↦ ⟨hs₀_ioo.1.le.trans hs.1, hs.2⟩
  have hy_cd : ContDiffOn ℝ ∞ (fun s ↦ planeY (γ.toCurve.naturalParam s))
      γ.toCurve.naturalParamDomain :=
    contDiff_planeY.comp_contDiffOn γ.toCurve.contDiffOn_naturalParam
  obtain ⟨sstar, hsstar_mem, hslope⟩ := exists_deriv_eq_slope g hs₀_ioo.2
    (continuousOn_const.mul (Real.continuous_exp.continuousOn.mul (hy_cd.continuousOn.mono hsub)))
    ((differentiableOn_const σ).mul (Real.differentiable_exp.differentiableOn.mul
      ((hy_cd.differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans hsub))))
  have hg_end : g γ.toCurve.curveLength = 0 := by
    have hyL : planeY (γ.toCurve.naturalParam γ.toCurve.curveLength) = 0 := by
      rw [γ.toCurve.naturalParam_curveLength]; exact γ.y_b
    dsimp [g]; rw [hyL, mul_zero, mul_zero]
  have hg_start : g s₀ < 0 := by
    dsimp [g]; rw [← mul_assoc, mul_comm σ (Real.exp s₀), mul_assoc]
    exact mul_neg_of_pos_of_neg (Real.exp_pos s₀) hys₀
  have hslope_pos : 0 < (g γ.toCurve.curveLength - g s₀) / (γ.toCurve.curveLength - s₀) :=
    div_pos (by linarith) (sub_pos.mpr hs₀_ioo.2)
  have hsstar_ioo : sstar ∈ Ioo 0 γ.toCurve.curveLength :=
    ⟨hs₀_ioo.1.trans hsstar_mem.1, hsstar_mem.2⟩
  have hsstar_dom : sstar ∈ γ.toCurve.naturalParamDomain := Ioo_subset_Icc_self hsstar_ioo
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hy_hd : HasDerivAt (fun u ↦ planeY (γ.toCurve.naturalParam u))
      (planeY (derivWithin γ.toCurve.naturalParam γ.toCurve.naturalParamDomain sstar)) sstar :=
    (L.hasFDerivAt.comp_hasDerivWithinAt sstar
      ((γ.toCurve.contDiffOn_naturalParam.differentiableOn (by simp)) sstar
        hsstar_dom).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hsstar_ioo.1 hsstar_ioo.2)
  have hg_hd : HasDerivAt g (Real.exp sstar * (σ * (planeY (γ.toCurve.naturalParam sstar) +
      planeY (derivWithin γ.toCurve.naturalParam γ.toCurve.naturalParamDomain sstar)))) sstar := by
    convert ((Real.hasDerivAt_exp sstar).mul hy_hd).const_mul σ using 1; ring
  have hderiv_eq := hg_hd.deriv
  have hsum_pos : 0 < σ * (planeY (γ.toCurve.naturalParam sstar) +
      planeY (derivWithin γ.toCurve.naturalParam γ.toCurve.naturalParamDomain sstar)) :=
    pos_of_mul_pos_right (by linarith) (Real.exp_pos sstar).le
  refine ⟨γ.toCurve.arcLengthInv sstar, γ.toCurve.mapsTo_arcLengthInv hsstar_dom, ?_⟩
  have hphi_y : (unitrackMap γ).y (γ.toCurve.arcLengthInv sstar) =
      planeY (γ.toCurve.naturalParam sstar) +
        planeY (derivWithin γ.toCurve.naturalParam γ.toCurve.naturalParamDomain sstar) := by
    rw [unitrackMap_y, bicycleMap_y,
      γ.toCurve.derivWithin_naturalParam_eq_unitTangent hsstar_dom]; rfl
  rwa [hphi_y]

/-- **Section 4 Remark (strict vertical maximum expansion)**: for every non-trivial horizontal
unitrack `γ`, `max y` strictly increases under `φ`. -/
theorem maxY_lt_unitrackMap_of_not_isTrivial (γ : HorizontalUnitrack) (h : ¬ γ.IsTrivial) :
    γ.toCurve.1.maxY < (unitrackMap γ).toCurve.1.maxY := by
  by_cases hpos : 0 < γ.toCurve.1.maxY
  · rw [maxY_unitrackMap_eq_bicycleMap]
    have hleft : γ.toCurve.y γ.toCurve.a < γ.toCurve.1.maxY := by
      change γ.y γ.a < γ.toCurve.1.maxY; rwa [γ.y_a]
    exact maxY_lt_bicycleMap_of_left_lt γ.toCurve hleft
  · push Not at hpos
    have h0_le : 0 ≤ γ.toCurve.1.maxY := by
      rw [← γ.y_a]; exact PlanarCurve.le_maxY γ.toCurve.continuousOn_y γ.toCurve.a_mem_domain
    have hmax0 : γ.toCurve.1.maxY = 0 := le_antisymm hpos h0_le
    rw [HorizontalUnitrack.isTrivial_def] at h; push Not at h
    obtain ⟨t₀, ht₀, hne⟩ := h
    have hy0_lt : 1 * γ.y t₀ < 0 := by
      rw [one_mul]
      exact lt_of_le_of_ne
        ((PlanarCurve.le_maxY γ.toCurve.continuousOn_y ht₀).trans_eq hmax0) hne
    obtain ⟨tstar, htstar, hphi⟩ := exists_unitrackMap_y_sign γ ht₀ hy0_lt
    rw [one_mul] at hphi
    have hle := PlanarCurve.le_maxY (unitrackMap γ).toCurve.continuousOn_y htstar
    rw [hmax0]
    exact hphi.trans_le hle

/-- **Section 4 Remark (strict vertical minimum expansion)**: for every non-trivial horizontal
unitrack `γ`, `min y` strictly decreases under `φ`. -/
theorem unitrackMap_minY_lt_of_not_isTrivial (γ : HorizontalUnitrack) (h : ¬ γ.IsTrivial) :
    (unitrackMap γ).toCurve.1.minY < γ.toCurve.1.minY := by
  by_cases hneg : γ.toCurve.1.minY < 0
  · rw [minY_unitrackMap_eq_bicycleMap]
    have hleft : γ.toCurve.1.minY < γ.toCurve.y γ.toCurve.a := by
      change γ.toCurve.1.minY < γ.y γ.a; rwa [γ.y_a]
    exact bicycleMap_minY_lt_of_lt_left γ.toCurve hleft
  · push Not at hneg
    have hle_0 : γ.toCurve.1.minY ≤ 0 := by
      rw [← γ.y_a]; exact PlanarCurve.minY_le γ.toCurve.continuousOn_y γ.toCurve.a_mem_domain
    have hmin0 : γ.toCurve.1.minY = 0 := le_antisymm hle_0 hneg
    rw [HorizontalUnitrack.isTrivial_def] at h; push Not at h
    obtain ⟨t₀, ht₀, hne⟩ := h
    have hy0_pos : (-1) * γ.y t₀ < 0 := by
      have hpos : 0 < γ.y t₀ := lt_of_le_of_ne
        (hmin0.symm.trans_le (PlanarCurve.minY_le γ.toCurve.continuousOn_y ht₀)) hne.symm
      linarith
    obtain ⟨tstar, htstar, hphi⟩ := exists_unitrackMap_y_sign γ ht₀ hy0_pos
    have hphi' : (unitrackMap γ).y tstar < 0 := by linarith
    have hle : (unitrackMap γ).toCurve.1.minY ≤ (unitrackMap γ).y tstar :=
      PlanarCurve.minY_le (unitrackMap γ).toCurve.continuousOn_y htstar
    rw [hmin0]
    exact hle.trans_lt hphi'

/-- **Theorem F (one-step version)**: For any non-trivial horizontal unitrack `γ`, the vertical
amplitude strictly increases under `φ`. -/
theorem verticalAmplitude_lt_unitrackMap (γ : HorizontalUnitrack) (h : ¬ γ.IsTrivial) :
    verticalAmplitude γ.toCurve.1 < verticalAmplitude (unitrackMap γ).toCurve.1 := by
  rw [HorizontalUnitrack.isTrivial_def] at h
  push Not at h
  rcases h with ⟨t₀, ht₀, hne⟩
  rw [verticalAmplitude_def, verticalAmplitude_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin_lt : γ.toCurve.1.minY < 0 :=
      (PlanarCurve.minY_le γ.toCurve.continuousOn_y ht₀).trans_lt hlt
    have hmin_strict : (unitrackMap γ).toCurve.1.minY < γ.toCurve.1.minY := by
      rw [minY_unitrackMap_eq_bicycleMap]
      have hleft : γ.toCurve.1.minY < γ.toCurve.y γ.toCurve.a := by
        change γ.toCurve.1.minY < γ.y γ.a
        rwa [γ.y_a]
      exact bicycleMap_minY_lt_of_lt_left γ.toCurve hleft
    linarith [maxY_le_unitrackMap γ]
  · have hmax_pos : 0 < γ.toCurve.1.maxY :=
      hgt.trans_le (PlanarCurve.le_maxY γ.toCurve.continuousOn_y ht₀)
    have hmax_strict : γ.toCurve.1.maxY < (unitrackMap γ).toCurve.1.maxY := by
      rw [maxY_unitrackMap_eq_bicycleMap]
      have hleft : γ.toCurve.y γ.toCurve.a < γ.toCurve.1.maxY := by
        change γ.y γ.a < γ.toCurve.1.maxY
        rwa [γ.y_a]
      exact maxY_lt_bicycleMap_of_left_lt γ.toCurve hleft
    linarith [unitrackMap_minY_le γ]

/-- **Theorem F**: For every non-trivial horizontal unitrack `γ₀`, the vertical amplitude of
`γ_n = φ^n(γ₀)` is strictly increasing with `n`. -/
theorem verticalAmplitude_unitrackIter_strictMono (γ₀ : HorizontalUnitrack) (h : ¬ γ₀.IsTrivial) :
    StrictMono (fun n ↦ verticalAmplitude (unitrackIter γ₀ n).toCurve.1) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [unitrackIter_succ]
  exact verticalAmplitude_lt_unitrackMap (unitrackIter γ₀ n) (not_isTrivial_unitrackIter h n)

end Papers.arxiv_2510_10388
