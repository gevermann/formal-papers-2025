module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2510_10388.HorizontalUnitrack

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Graph Rigidity Theorem for Horizontal Unitracks (Theorem I)

Formalization of Section 4 (`\label{graphs}`) and Section 5 ("Proof of Theorem `graphs`") of
Ivan Molodyk, *On the Complexity of Bicycle Unitracks* (`arXiv:2510.10388`): if every iterate
`γ_n = φ^n(γ_0)` of a horizontal unitrack `γ_0 ∈ Y` is the graph `y_n(t) = f_n(x_n(t))` of a
smooth function `f_n`, then `γ_0` is trivial (`y_0 ≡ 0`) and `f_n(x) = 0` for all `n ∈ ℕ` and
`x ∈ [0, 1]`.

## Main declarations

* `IsSmoothGraphOnUnitInterval`: predicate expressing that `γ ∈ Y` is the graph
  `y(t) = f(x(t))` of a `C^∞` function `f` on `[0, 1]`.
* `derivWithin_x_pos_of_isSmoothGraph`, `strictMonoOn_x_of_isSmoothGraph`: immersion plus graph
  representation forces `x'(t) > 0` everywhere on `[γ.a, γ.b]`.
* `horizontalStep`, `contDiffOn_horizontalStep`,
  `horizontalStep_eq_one_sub_derivWithin_x_div`, `unitrackMap_x_eq_sub_horizontalStep`:
  the horizontal displacement function `s_n(x) = 1 - cos(arctan(f_n'(x)))`, its `C^∞` regularity,
  its parametric formula, and **Proposition `s_n`** (`x_{n+1}(t) = x_n(t) - s_n(x_n(t))`).
* `unitrackIter_x_antitone`, `unitrackIter_x_props`, `limitX`,
  `tendsto_unitrackIter_x_limitX`, `monotoneOn_limitX`: **Proposition `x_nprop`** and
  **Corollary `limit`** (`L(t) = lim_{n → ∞} x_n(t)`).
* `exists_nat_unitrackIter_x_sub_lt`, `exists_nat_horizontalStep_lt`: **Corollaries `cor1` and
  `cor2`**.
* `graphCurve`, `curveLength_graphCurve_lt_of_abs_deriv_lt`,
  `curveLength_graphCurve_lt_of_cos_arctan_deriv_gt`: **Lemmas `length-est` and
  `impr-length-est`**.
* `subCurveLength`, `subCurveLength_le_div_one_sub`, `subCurveLength_le_limitX_sub`:
  **Proposition `est1`** and **Proposition `est2`** bounding `Len(γ_0|_{[p, q]})`.
* `isTrivial_of_forall_isSmoothGraph`, `forall_eq_zero_of_forall_isSmoothGraph`,
  `exists_not_isSmoothGraph_of_not_isTrivial`, `isTrivial_of_forall_isSmoothGraph_univ`:
  **Theorem `graphs` (Theorem I)** in unit-interval, function-vanishing, contrapositive, and
  unconstrained-domain forms.

## Source correspondence

* Section 4 / 5, Theorem `graphs` (Theorem I): `isTrivial_of_forall_isSmoothGraph`,
  `forall_eq_zero_of_forall_isSmoothGraph`, `exists_not_isSmoothGraph_of_not_isTrivial`,
  `isTrivial_of_forall_isSmoothGraph_univ`
* Section 5.1, function `s_n`, Remark, and Proposition `s_n`: `horizontalStep`,
  `contDiffOn_horizontalStep`, `horizontalStep_eq_one_sub_derivWithin_x_div`,
  `unitrackMap_x_eq_sub_horizontalStep`
* Section 5.2, Proposition `x_nprop` and Corollary `limit`: `unitrackIter_x_antitone`,
  `unitrackIter_x_props`, `limitX`, `tendsto_unitrackIter_x_limitX`, `monotoneOn_limitX`
* Section 5.3, Corollaries `cor1`/`cor2`, Lemmas `length-est`/`impr-length-est`, and
  Propositions `est1`/`est2`: `exists_nat_unitrackIter_x_sub_lt`, `exists_nat_horizontalStep_lt`,
  `graphCurve`, `curveLength_graphCurve_lt_of_abs_deriv_lt`,
  `curveLength_graphCurve_lt_of_cos_arctan_deriv_gt`, `subCurveLength_le_div_one_sub`,
  `subCurveLength_le_limitX_sub`
* Section 5.4, Final step: `curveLength_le_one_of_forall_isSmoothGraph`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2510_10388

/-! ### Smooth graph condition and positivity of `x'(t)` -/

/-- A horizontal unitrack `γ ∈ Y` is the smooth graph of `f : [0, 1] → ℝ` if `f` is `C^∞` on
`[0, 1]`, `x([γ.a, γ.b]) ⊆ [0, 1]`, and `y(t) = f(x(t))` for all `t ∈ [γ.a, γ.b]`. -/
def IsSmoothGraphOnUnitInterval (γ : HorizontalUnitrack) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Icc 0 1) ∧
  ∀ t ∈ γ.domain, γ.x t ∈ Icc 0 1 ∧ γ.y t = f (γ.x t)

theorem derivWithin_y_eq_of_isSmoothGraph {γ : HorizontalUnitrack} {f : ℝ → ℝ}
    (hfg : IsSmoothGraphOnUnitInterval γ f) {t : ℝ} (ht : t ∈ γ.domain) :
    derivWithin γ.toCurve.y γ.domain t =
      derivWithin f (Icc 0 1) (γ.x t) * derivWithin γ.toCurve.x γ.domain t := by
  have hf_diff : DifferentiableOn ℝ f (Icc 0 1) := hfg.1.differentiableOn (by simp)
  have hcomp : HasDerivWithinAt (f ∘ γ.toCurve.x)
      (derivWithin γ.toCurve.x γ.domain t • derivWithin f (Icc 0 1) (γ.x t)) γ.domain t :=
    HasDerivWithinAt.scomp t
      (hf_diff (γ.x t) (hfg.2 t ht).1).hasDerivWithinAt
      (γ.toCurve.differentiableOn_x t ht).hasDerivWithinAt
      (fun u hu ↦ (hfg.2 u hu).1)
  have hcongr : EqOn γ.toCurve.y (f ∘ γ.toCurve.x) γ.domain := fun u hu ↦ (hfg.2 u hu).2
  have hy_hd : HasDerivWithinAt γ.toCurve.y
      (derivWithin f (Icc 0 1) (γ.x t) * derivWithin γ.toCurve.x γ.domain t) γ.domain t := by
    convert hcomp.congr hcongr (hcongr ht) using 1
    simp [smul_eq_mul, mul_comm]
  exact hy_hd.derivWithin (γ.toCurve.uniqueDiffOn_domain t ht)

theorem derivWithin_x_ne_zero_of_isSmoothGraph {γ : HorizontalUnitrack} {f : ℝ → ℝ}
    (hfg : IsSmoothGraphOnUnitInterval γ f) {t : ℝ} (ht : t ∈ γ.domain) :
    derivWithin γ.toCurve.x γ.domain t ≠ 0 := by
  intro hx0
  have hy0 : derivWithin γ.toCurve.y γ.domain t = 0 := by
    rw [derivWithin_y_eq_of_isSmoothGraph hfg ht, hx0, mul_zero]
  have hvel0 : γ.toCurve.vel t = 0 := by
    have ht' : t ∈ γ.toCurve.domain := ht
    apply planePt_ext
    · rw [← γ.toCurve.derivWithin_x ht']
      exact hx0
    · rw [← γ.toCurve.derivWithin_y ht']
      exact hy0
  exact γ.toCurve.immersed t ht hvel0

private theorem derivWithin_x_pos_of_derivWithin_x_ne_zero (γ : HorizontalUnitrack)
    (hne : ∀ u ∈ γ.domain, derivWithin γ.toCurve.x γ.domain u ≠ 0)
    {t : ℝ} (ht : t ∈ γ.domain) :
    0 < derivWithin γ.toCurve.x γ.domain t := by
  have hcont : ContinuousOn (derivWithin γ.toCurve.x γ.domain) γ.domain :=
    (continuous_planeX.comp_continuousOn γ.toCurve.continuousOn_vel).congr fun u hu ↦ by
      have hu' : u ∈ γ.toCurve.domain := hu
      exact γ.toCurve.derivWithin_x hu'
  obtain ⟨t₀, ht₀_mem, ht₀_deriv⟩ := exists_deriv_eq_slope γ.toCurve.x γ.hab
    γ.toCurve.continuousOn_x (fun u hu ↦
      (γ.toCurve.differentiableOn_x u (Ioo_subset_Icc_self hu)).mono Ioo_subset_Icc_self)
  have ht₀_dom : t₀ ∈ γ.domain := Ioo_subset_Icc_self ht₀_mem
  have ht₀_dw : derivWithin γ.toCurve.x γ.domain t₀ =
      (γ.toCurve.x γ.b - γ.toCurve.x γ.a) / (γ.b - γ.a) := by
    have hd := ((γ.toCurve.differentiableOn_x t₀ ht₀_dom).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht₀_mem.1 ht₀_mem.2))
    change derivWithin γ.toCurve.x γ.toCurve.domain t₀ = _
    rw [← hd.deriv]
    exact ht₀_deriv
  have ht₀_pos : 0 < derivWithin γ.toCurve.x γ.domain t₀ := by
    rw [ht₀_dw]
    have hxb : γ.toCurve.x γ.b = 1 := γ.x_b
    have hxa : γ.toCurve.x γ.a = 0 := γ.x_a
    rw [hxb, hxa, sub_zero]
    exact div_pos zero_lt_one (sub_pos.mpr γ.hab)
  by_contra hle
  push Not at hle
  have ht_neg : derivWithin γ.toCurve.x γ.domain t < 0 := lt_of_le_of_ne hle (hne t ht)
  rcases le_total t t₀ with htt₀ | ht₀t
  · have hivt : (0 : ℝ) ∈ (derivWithin γ.toCurve.x γ.domain) '' Icc t t₀ :=
      intermediate_value_Icc htt₀ (hcont.mono (Icc_subset_Icc ht.1 ht₀_dom.2))
        ⟨ht_neg.le, ht₀_pos.le⟩
    rcases hivt with ⟨u, hu, hu0⟩
    exact hne u ⟨ht.1.trans hu.1, hu.2.trans ht₀_dom.2⟩ hu0
  · have hivt : (0 : ℝ) ∈ (derivWithin γ.toCurve.x γ.domain) '' Icc t₀ t :=
      intermediate_value_Icc' ht₀t (hcont.mono (Icc_subset_Icc ht₀_dom.1 ht.2))
        ⟨ht_neg.le, ht₀_pos.le⟩
    rcases hivt with ⟨u, hu, hu0⟩
    exact hne u ⟨ht₀_dom.1.trans hu.1, hu.2.trans ht.2⟩ hu0

private theorem strictMonoOn_x_of_derivWithin_x_ne_zero (γ : HorizontalUnitrack)
    (hne : ∀ u ∈ γ.domain, derivWithin γ.toCurve.x γ.domain u ≠ 0) :
    StrictMonoOn γ.toCurve.x γ.domain := by
  refine strictMonoOn_of_deriv_pos (convex_Icc γ.a γ.b) γ.toCurve.continuousOn_x fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have htd : t ∈ γ.domain := Ioo_subset_Icc_self ht
  have hd := ((γ.toCurve.differentiableOn_x t htd).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2))
  rw [hd.deriv]
  exact derivWithin_x_pos_of_derivWithin_x_ne_zero γ hne htd

/-- On any smooth graph unitrack `γ ∈ Y`, the horizontal derivative `x'(t)` is strictly positive
everywhere on `[γ.a, γ.b]`. -/
theorem derivWithin_x_pos_of_isSmoothGraph {γ : HorizontalUnitrack} {f : ℝ → ℝ}
    (hfg : IsSmoothGraphOnUnitInterval γ f) {t : ℝ} (ht : t ∈ γ.domain) :
    0 < derivWithin γ.toCurve.x γ.domain t :=
  derivWithin_x_pos_of_derivWithin_x_ne_zero γ
    (fun _ hu ↦ derivWithin_x_ne_zero_of_isSmoothGraph hfg hu) ht

theorem strictMonoOn_x_of_isSmoothGraph {γ : HorizontalUnitrack} {f : ℝ → ℝ}
    (hfg : IsSmoothGraphOnUnitInterval γ f) :
    StrictMonoOn γ.toCurve.x γ.domain :=
  strictMonoOn_x_of_derivWithin_x_ne_zero γ
    (fun _ hu ↦ derivWithin_x_ne_zero_of_isSmoothGraph hfg hu)

/-! ### Horizontal displacement `s_n` and Proposition `s_n` -/

/-- The horizontal displacement function `s_n(x) = 1 - cos(arctan(f'(x)))`. -/
noncomputable def horizontalStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - Real.cos (Real.arctan (derivWithin f (Icc 0 1) x))

theorem horizontalStep_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ horizontalStep f x := by
  dsimp [horizontalStep]
  rw [Real.cos_arctan, sub_nonneg, one_div]
  exact inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (derivWithin f (Icc 0 1) x)]))

theorem horizontalStep_lt_one (f : ℝ → ℝ) (x : ℝ) : horizontalStep f x < 1 := by
  dsimp [horizontalStep]
  rw [Real.cos_arctan, sub_lt_self_iff, one_div]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [sq_nonneg (derivWithin f (Icc 0 1) x)]))

/-- **Section 5.1 Remark**: if `f` is `C^∞` on `[0, 1]`, then `s_n(x) = 1 - cos(arctan(f'(x)))`
is also `C^∞` on `[0, 1]`. -/
theorem contDiffOn_horizontalStep {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (horizontalStep f) (Set.Icc 0 1) := by
  have hd : ContDiffOn ℝ ∞ (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have harctan : ContDiffOn ℝ ∞ (fun x ↦ Real.arctan (derivWithin f (Icc 0 1) x)) (Icc 0 1) :=
    Real.contDiff_arctan.comp_contDiffOn hd
  have hcos : ContDiffOn ℝ ∞
      (fun x ↦ Real.cos (Real.arctan (derivWithin f (Icc 0 1) x))) (Icc 0 1) :=
    Real.contDiff_cos.comp_contDiffOn harctan
  exact contDiffOn_const.sub hcos

/-- **Section 5.1 formula**: parametric expression
`s_n(x_n(t)) = 1 - x_n'(t) / sqrt(x_n'(t)^2 + y_n'(t)^2)`. -/
theorem horizontalStep_eq_one_sub_derivWithin_x_div {γ : HorizontalUnitrack} {f : ℝ → ℝ}
    (hfg : IsSmoothGraphOnUnitInterval γ f) {t : ℝ} (ht : t ∈ γ.domain) :
    horizontalStep f (γ.x t) =
      1 - derivWithin γ.toCurve.x γ.domain t /
        Real.sqrt (derivWithin γ.toCurve.x γ.domain t ^ 2 +
          derivWithin γ.toCurve.y γ.domain t ^ 2) := by
  let vx := derivWithin γ.toCurve.x γ.domain t
  let m := derivWithin f (Icc 0 1) (γ.x t)
  have hvx_pos : 0 < vx := derivWithin_x_pos_of_isSmoothGraph hfg ht
  have hvy : derivWithin γ.toCurve.y γ.domain t = m * vx :=
    derivWithin_y_eq_of_isSmoothGraph hfg ht
  have hsq : Real.sqrt (vx ^ 2 + (m * vx) ^ 2) = vx * Real.sqrt (1 + m ^ 2) := by
    have hfac : vx ^ 2 + (m * vx) ^ 2 = vx ^ 2 * (1 + m ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg vx), Real.sqrt_sq hvx_pos.le]
  dsimp [horizontalStep]
  change 1 - Real.cos (Real.arctan m) =
    1 - vx / Real.sqrt (vx ^ 2 + derivWithin γ.toCurve.y γ.domain t ^ 2)
  rw [Real.cos_arctan, hvy, hsq, one_div, div_mul_cancel_left₀ hvx_pos.ne']

/-- **Proposition `s_n`**: On a smooth graph unitrack `γ`, the horizontal coordinate transforms by
`x_{n+1}(t) = x_n(t) - s_n(x_n(t))`. -/
theorem unitrackMap_x_eq_sub_horizontalStep {γ : HorizontalUnitrack} {f : ℝ → ℝ}
    (hfg : IsSmoothGraphOnUnitInterval γ f) {t : ℝ} (ht : t ∈ γ.domain) :
    (unitrackMap γ).x t = γ.x t - horizontalStep f (γ.x t) := by
  let vx := derivWithin γ.toCurve.x γ.domain t
  let m := derivWithin f (Icc 0 1) (γ.x t)
  have hvx_pos : 0 < vx := derivWithin_x_pos_of_isSmoothGraph hfg ht
  have hvy : derivWithin γ.toCurve.y γ.domain t = m * vx :=
    derivWithin_y_eq_of_isSmoothGraph hfg ht
  have hvel_sq : ‖γ.toCurve.vel t‖ ^ 2 = (vx * √(1 + m ^ 2)) ^ 2 := by
    rw [norm_sq_eq_planeX_sq_add_planeY_sq, ← γ.toCurve.derivWithin_x ht,
      ← γ.toCurve.derivWithin_y ht]
    change derivWithin γ.toCurve.x γ.domain t ^ 2 + derivWithin γ.toCurve.y γ.domain t ^ 2 = _
    rw [hvy]
    have hsq : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 :=
      Real.sq_sqrt (by linarith [sq_nonneg m])
    calc
      vx ^ 2 + (m * vx) ^ 2 = vx ^ 2 * (1 + m ^ 2) := by ring
      _ = vx ^ 2 * √(1 + m ^ 2) ^ 2 := by rw [hsq]
      _ = (vx * √(1 + m ^ 2)) ^ 2 := by ring
  have hvel_norm : ‖γ.toCurve.vel t‖ = vx * √(1 + m ^ 2) := by
    have hpos2 : 0 < vx * √(1 + m ^ 2) :=
      mul_pos hvx_pos (Real.sqrt_pos.mpr (by linarith [sq_nonneg m]))
    nlinarith [γ.toCurve.norm_vel_pos ht]
  have hTx : planeX (γ.unitTangent t) = 1 - horizontalStep f (γ.x t) := by
    dsimp [horizontalStep]
    rw [Real.cos_arctan, sub_sub_cancel]
    change planeX (‖γ.toCurve.vel t‖⁻¹ • γ.toCurve.vel t) = 1 / √(1 + m ^ 2)
    rw [planeX_smul, ← γ.toCurve.derivWithin_x ht, hvel_norm]
    have hsqrt_ne : √(1 + m ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [sq_nonneg m])).ne'
    change (vx * √(1 + m ^ 2))⁻¹ * vx = 1 / √(1 + m ^ 2)
    field_simp [hvx_pos.ne', hsqrt_ne]
  rw [unitrackMap_x, hTx]
  ring

/-! ### Monotone sequence `x_n(t)` and limit function `L(t)` (Proposition `x_nprop`) -/

theorem unitrackIter_x_antitone {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {t : ℝ} (ht : t ∈ γ₀.domain) :
    Antitone (fun n : ℕ ↦ (unitrackIter γ₀ n).x t) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  obtain ⟨f, hf⟩ := hgraph n
  have htn : t ∈ (unitrackIter γ₀ n).domain := by simpa using ht
  rw [unitrackIter_succ, unitrackMap_x_eq_sub_horizontalStep hf htn]
  linarith [horizontalStep_nonneg f ((unitrackIter γ₀ n).x t)]

/-- **Proposition `x_nprop`**: bundled properties of the horizontal projections `x_n`. -/
theorem unitrackIter_x_props {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f) (n : ℕ) :
    ContDiffOn ℝ ∞ (unitrackIter γ₀ n).toCurve.x γ₀.domain ∧
    (unitrackIter γ₀ n).x γ₀.a = 0 ∧
    (unitrackIter γ₀ n).x γ₀.b = 1 ∧
    StrictMonoOn (unitrackIter γ₀ n).toCurve.x γ₀.domain ∧
    (∀ t ∈ γ₀.domain, (unitrackIter γ₀ (n + 1)).x t ≤ (unitrackIter γ₀ n).x t) := by
  obtain ⟨fn, hfn⟩ := hgraph n
  have hd : (unitrackIter γ₀ n).toCurve.domain = γ₀.domain := unitrackIter_domain γ₀ n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hd ▸ (unitrackIter γ₀ n).toCurve.contDiffOn_x
  · rw [← unitrackIter_a γ₀ n, (unitrackIter γ₀ n).x_a]
  · rw [← unitrackIter_b γ₀ n, (unitrackIter γ₀ n).x_b]
  · exact hd ▸ strictMonoOn_x_of_isSmoothGraph hfn
  · exact fun t ht ↦ unitrackIter_x_antitone hgraph ht (Nat.le_succ n)

/-- Pointwise limit `L(t) = lim_{n → ∞} x_n(t) = inf_n x_n(t)` of the horizontal coordinates. -/
noncomputable def limitX (γ₀ : HorizontalUnitrack) (t : ℝ) : ℝ :=
  sInf (Set.range fun n : ℕ ↦ (unitrackIter γ₀ n).x t)

theorem tendsto_unitrackIter_x_limitX {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {t : ℝ} (ht : t ∈ γ₀.domain) :
    Tendsto (fun n : ℕ ↦ (unitrackIter γ₀ n).x t) atTop (𝓝 (limitX γ₀ t)) := by
  have hant := unitrackIter_x_antitone hgraph ht
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ (unitrackIter γ₀ n).x t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨f, hf⟩ := hgraph n
    have htn : t ∈ (unitrackIter γ₀ n).domain := by simpa using ht
    exact (hf.2 t htn).1.1
  exact tendsto_atTop_isGLB hant (isGLB_csInf (Set.range_nonempty _) hbdd)

theorem limitX_le_unitrackIter_x {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {t : ℝ} (ht : t ∈ γ₀.domain) (n : ℕ) :
    limitX γ₀ t ≤ (unitrackIter γ₀ n).x t := by
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ (unitrackIter γ₀ k).x t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨f, hf⟩ := hgraph k
    exact (hf.2 t (by simpa using ht)).1.1
  exact csInf_le hbdd ⟨n, rfl⟩

theorem limitX_a (γ₀ : HorizontalUnitrack) : limitX γ₀ γ₀.a = 0 := by
  have hrange : (Set.range fun n : ℕ ↦ (unitrackIter γ₀ n).x γ₀.a) = {0} := by
    ext z
    simp only [mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      have ha : (unitrackIter γ₀ n).a = γ₀.a := unitrackIter_a γ₀ n
      rw [← ha, (unitrackIter γ₀ n).x_a]
    · rintro rfl
      exact ⟨0, γ₀.x_a⟩
  rw [limitX, hrange, csInf_singleton]

theorem limitX_b (γ₀ : HorizontalUnitrack) : limitX γ₀ γ₀.b = 1 := by
  have hrange : (Set.range fun n : ℕ ↦ (unitrackIter γ₀ n).x γ₀.b) = {1} := by
    ext z
    simp only [mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      have hb : (unitrackIter γ₀ n).b = γ₀.b := unitrackIter_b γ₀ n
      rw [← hb, (unitrackIter γ₀ n).x_b]
    · rintro rfl
      exact ⟨0, γ₀.x_b⟩
  rw [limitX, hrange, csInf_singleton]

theorem monotoneOn_limitX {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f) :
    MonotoneOn (limitX γ₀) γ₀.domain := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine le_of_tendsto_of_tendsto (tendsto_unitrackIter_x_limitX hgraph ht₁)
    (tendsto_unitrackIter_x_limitX hgraph ht₂) (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨f, hf⟩ := hgraph n
  have h1 : t₁ ∈ (unitrackIter γ₀ n).domain := by simpa using ht₁
  have h2 : t₂ ∈ (unitrackIter γ₀ n).domain := by simpa using ht₂
  exact (strictMonoOn_x_of_isSmoothGraph hf).monotoneOn h1 h2 hle

theorem limitX_mem_Icc {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {t : ℝ} (ht : t ∈ γ₀.domain) :
    limitX γ₀ t ∈ Icc 0 1 := by
  have hmono := monotoneOn_limitX hgraph
  refine ⟨?_, ?_⟩
  · rw [← limitX_a γ₀]
    exact hmono γ₀.toCurve.a_mem_domain ht ht.1
  · rw [← limitX_b γ₀]
    exact hmono ht γ₀.toCurve.b_mem_domain ht.2

/-! ### Corollaries `cor1`/`cor2` and graph length estimates (`length-est`, `impr-length-est`) -/

/-- **Corollary `cor1`**: for `p ≤ q` in `γ₀.domain` and `0 < ε`, eventually
`x_n(q) - x_n(p) < (L(q) - L(p)) + ε`. -/
theorem exists_nat_unitrackIter_x_sub_lt {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {p q : ℝ} (hp : p ∈ γ₀.domain) (hq : q ∈ γ₀.domain) (hpq : p ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n > N,
      (unitrackIter γ₀ n).x q - (unitrackIter γ₀ n).x p < (limitX γ₀ q - limitX γ₀ p) + ε := by
  rcases eq_or_lt_of_le hpq with rfl | _
  · exact ⟨0, fun n _ ↦ by simpa using hε⟩
  have htend_q := tendsto_unitrackIter_x_limitX hgraph hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend_q.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hxq_lt : (unitrackIter γ₀ n).x q < limitX γ₀ q + ε := hN n hn.le
  have hLp_le_xp : limitX γ₀ p ≤ (unitrackIter γ₀ n).x p := limitX_le_unitrackIter_x hgraph hp n
  linarith

/-- **Corollary `cor2`**: for `p ≤ q` in `γ₀.domain` and `0 < ε`, eventually
`s_n(x) < (L(q) - L(p)) + ε` for all `x ∈ [x_n(p), x_n(q)]`. -/
theorem exists_nat_horizontalStep_lt {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {p q : ℝ} (hp : p ∈ γ₀.domain) (hq : q ∈ γ₀.domain) (hpq : p ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n > N, ∀ (f : ℝ → ℝ), IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f →
      ∀ x ∈ Set.Icc ((unitrackIter γ₀ n).x p) ((unitrackIter γ₀ n).x q),
        horizontalStep f x < (limitX γ₀ q - limitX γ₀ p) + ε := by
  have htend_q := tendsto_unitrackIter_x_limitX hgraph hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend_q.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))
  refine ⟨N, fun n hn f hf x hx ↦ ?_⟩
  have hxq_lt : (unitrackIter γ₀ n).x q < limitX γ₀ q + ε := hN n hn.le
  let γn := unitrackIter γ₀ n
  have hdom_n : γn.domain = γ₀.domain := unitrackIter_domain γ₀ n
  have hsub_n : Icc p q ⊆ γn.domain := by
    rw [hdom_n]
    exact fun u hu ↦ ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩
  have hivt : x ∈ γn.toCurve.x '' Icc p q :=
    intermediate_value_Icc hpq (γn.toCurve.continuousOn_x.mono hsub_n) hx
  obtain ⟨t, ht_pq, hxt⟩ := hivt
  have htn : t ∈ γn.domain := hsub_n ht_pq
  have ht0 : t ∈ γ₀.domain := hdom_n ▸ htn
  have hxt' : γn.x t = x := hxt
  have hstep_eq : horizontalStep f x = γn.x t - (unitrackIter γ₀ (n + 1)).x t := by
    rw [← hxt', unitrackIter_succ, unitrackMap_x_eq_sub_horizontalStep hf htn]
    ring
  have hL_le_n1 : limitX γ₀ t ≤ (unitrackIter γ₀ (n + 1)).x t :=
    limitX_le_unitrackIter_x hgraph ht0 (n + 1)
  have hLp_le_Lt : limitX γ₀ p ≤ limitX γ₀ t := monotoneOn_limitX hgraph hp ht0 ht_pq.1
  have hxn_le_q : γn.x t ≤ γn.x q := by
    rw [hxt']
    exact hx.2
  linarith

/-- The graph curve `Γ_h : [p, q] → ℝ²` given by `x ↦ (x, h(x))`. -/
noncomputable def graphCurve (h : ℝ → ℝ) (p q : ℝ) : PlanarCurve :=
  ⟨p, q, fun x ↦ planePt x (h x)⟩

private theorem vel_graphCurve {h : ℝ → ℝ} {p q x : ℝ} (hpq : p < q)
    (hh : ContDiffOn ℝ ∞ h (Icc p q)) (hx : x ∈ Icc p q) :
    (graphCurve h p q).vel x = planePt 1 (derivWithin h (Icc p q) x) := by
  have hh_diff : DifferentiableOn ℝ h (Icc p q) := hh.differentiableOn (by simp)
  have hid : HasDerivWithinAt (fun u : ℝ ↦ u) (1 : ℝ) (Icc p q) x := hasDerivWithinAt_id x (Icc p q)
  have hhx : HasDerivWithinAt h (derivWithin h (Icc p q) x) (Icc p q) x :=
    (hh_diff x hx).hasDerivWithinAt
  have hcomb : HasDerivWithinAt (fun u : ℝ ↦ u • planePt 1 0 + h u • planePt 0 1)
      ((1 : ℝ) • planePt 1 0 + derivWithin h (Icc p q) x • planePt 0 1) (Icc p q) x :=
    (hid.smul_const (planePt 1 0)).add (hhx.smul_const (planePt 0 1))
  have hfun_eq : EqOn (fun u : ℝ ↦ u • planePt 1 0 + h u • planePt 0 1)
      (graphCurve h p q).toFun (Icc p q) := fun u _ ↦ by
    apply planePt_ext <;> simp [graphCurve]
  have hpt_eq : (1 : ℝ) • planePt 1 0 + derivWithin h (Icc p q) x • planePt 0 1 =
      planePt 1 (derivWithin h (Icc p q) x) := by
    apply planePt_ext <;> simp
  have hdw : HasDerivWithinAt (graphCurve h p q).toFun
      (planePt 1 (derivWithin h (Icc p q) x)) (Icc p q) x := by
    rw [← hpt_eq]
    exact hcomb.congr hfun_eq.symm (hfun_eq hx).symm
  exact hdw.derivWithin (uniqueDiffOn_Icc hpq x hx)

private theorem norm_vel_graphCurve {h : ℝ → ℝ} {p q x : ℝ} (hpq : p < q)
    (hh : ContDiffOn ℝ ∞ h (Icc p q)) (hx : x ∈ Icc p q) :
    ‖(graphCurve h p q).vel x‖ = Real.sqrt (1 + derivWithin h (Icc p q) x ^ 2) := by
  rw [vel_graphCurve hpq hh hx]
  have hsq : ‖planePt 1 (derivWithin h (Icc p q) x)‖ ^ 2 =
      Real.sqrt (1 + derivWithin h (Icc p q) x ^ 2) ^ 2 := by
    rw [norm_sq_eq_planeX_sq_add_planeY_sq, planeX_planePt, planeY_planePt, one_pow,
      Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (planePt 1 (derivWithin h (Icc p q) x)),
    Real.sqrt_nonneg (1 + derivWithin h (Icc p q) x ^ 2)]

private theorem curveLength_graphCurve_lt_of_norm_vel_lt {h : ℝ → ℝ} {p q B : ℝ} (hpq : p < q)
    (hh : ContDiffOn ℝ ∞ h (Icc p q))
    (hB : ∀ x ∈ Icc p q, Real.sqrt (1 + derivWithin h (Icc p q) x ^ 2) < B) :
    (graphCurve h p q).curveLength < |q - p| * B := by
  have hd_cont : ContinuousOn (derivWithin h (Icc p q)) (Icc p q) :=
    (hh.derivWithin (m := (0 : ℕ∞ω)) (uniqueDiffOn_Icc hpq) (by simp)).continuousOn
  have hg_cont : ContinuousOn (fun x ↦ Real.sqrt (1 + derivWithin h (Icc p q) x ^ 2)) (Icc p q) :=
    (continuousOn_const.add (hd_cont.pow 2)).sqrt
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpq.le) hg_cont
  have hg_int : IntervalIntegrable
      (fun x ↦ Real.sqrt (1 + derivWithin h (Icc p q) x ^ 2)) volume p q :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hpq.le ▸ hg_cont)
  have hlen_eq : (graphCurve h p q).curveLength =
      ∫ x in p..q, Real.sqrt (1 + derivWithin h (Icc p q) x ^ 2) := by
    change ∫ x in p..q, ‖(graphCurve h p q).vel x‖ = _
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hpq.le] at hx
    exact norm_vel_graphCurve hpq hh hx
  have hmono : ∫ x in p..q, Real.sqrt (1 + derivWithin h (Icc p q) x ^ 2) ≤
      ∫ _ in p..q, Real.sqrt (1 + derivWithin h (Icc p q) x₀ ^ 2) :=
    intervalIntegral.integral_mono_on hpq.le hg_int intervalIntegrable_const
      fun x hx ↦ hx₀_max hx
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlt : (q - p) * Real.sqrt (1 + derivWithin h (Icc p q) x₀ ^ 2) < (q - p) * B :=
    mul_lt_mul_of_pos_left (hB x₀ hx₀_mem) (sub_pos.mpr hpq)
  rw [hlen_eq, abs_of_pos (sub_pos.mpr hpq)]
  exact hmono.trans_lt hlt

/-- **Lemma `length-est`**: if `|h'(x)| < c` on `[p, q]`, then
`Len(Γ_h) < |q - p| * (cos(arctan c))⁻¹ = |q - p| * sqrt(c^2 + 1)`. -/
theorem curveLength_graphCurve_lt_of_abs_deriv_lt {h : ℝ → ℝ} {p q c : ℝ} (hpq : p < q)
    (hh : ContDiffOn ℝ ∞ h (Set.Icc p q))
    (hc : ∀ x ∈ Set.Icc p q, |derivWithin h (Set.Icc p q) x| < c) :
    (graphCurve h p q).curveLength < |q - p| * (Real.cos (Real.arctan c))⁻¹ ∧
      |q - p| * (Real.cos (Real.arctan c))⁻¹ = |q - p| * Real.sqrt (c ^ 2 + 1) := by
  have hc_pos : 0 < c := lt_of_le_of_lt (abs_nonneg _) (hc p (left_mem_Icc.mpr hpq.le))
  have hinv_eq : (Real.cos (Real.arctan c))⁻¹ = Real.sqrt (c ^ 2 + 1) := by
    rw [Real.cos_arctan, one_div, inv_inv, add_comm]
  refine ⟨?_, congrArg (|q - p| * ·) hinv_eq⟩
  rw [hinv_eq]
  refine curveLength_graphCurve_lt_of_norm_vel_lt hpq hh fun x hx ↦ ?_
  have hsq_lt : derivWithin h (Icc p q) x ^ 2 < c ^ 2 := by
    refine sq_lt_sq.mpr ?_
    rw [abs_of_pos hc_pos]
    exact hc x hx
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- **Lemma `impr-length-est`**: if `C < cos(arctan(h'(x)))` on `[p, q]` with `0 < C`, then
`Len(Γ_h) < |q - p| / C`. -/
theorem curveLength_graphCurve_lt_of_cos_arctan_deriv_gt {h : ℝ → ℝ} {p q C : ℝ} (hpq : p < q)
    (hh : ContDiffOn ℝ ∞ h (Set.Icc p q)) (hC_pos : 0 < C)
    (hC : ∀ x ∈ Set.Icc p q, C < Real.cos (Real.arctan (derivWithin h (Set.Icc p q) x))) :
    (graphCurve h p q).curveLength < |q - p| / C := by
  rw [div_eq_mul_inv]
  refine curveLength_graphCurve_lt_of_norm_vel_lt hpq hh fun x hx ↦ ?_
  have hcos := hC x hx
  rw [Real.cos_arctan] at hcos
  have hsqrt_pos : 0 < Real.sqrt (1 + derivWithin h (Icc p q) x ^ 2) := by positivity
  rw [lt_div_iff₀ hsqrt_pos] at hcos
  rw [← one_div, lt_div_iff₀ hC_pos]
  linarith

/-! ### Subinterval arc length estimates (Propositions `est1`, `est2`) -/

/-- Arc length of an immersed planar curve restricted to `[p, q]`. -/
noncomputable def subCurveLength (γ : ImmersedPlanarCurve) (p q : ℝ) : ℝ :=
  ∫ t in p..q, ‖γ.vel t‖

theorem subCurveLength_le_unitrackIter (γ₀ : HorizontalUnitrack) (n : ℕ)
    {p q : ℝ} (hp : p ∈ γ₀.domain) (hq : q ∈ γ₀.domain) (hpq : p ≤ q) :
    subCurveLength γ₀.toCurve p q ≤ subCurveLength (unitrackIter γ₀ n).toCurve p q := by
  induction n with
  | zero => simp [subCurveLength]
  | succ n ih =>
    refine ih.trans ?_
    dsimp [subCurveLength]
    have hdom_n : (unitrackIter γ₀ n).domain = γ₀.domain := unitrackIter_domain γ₀ n
    have hsub : uIcc p q ⊆ (unitrackIter γ₀ n).domain := by
      rw [uIcc_of_le hpq, hdom_n]
      exact fun u hu ↦ ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩
    have hi1 : IntervalIntegrable (fun t ↦ ‖(unitrackIter γ₀ n).toCurve.vel t‖) volume p q :=
      ContinuousOn.intervalIntegrable ((unitrackIter γ₀ n).toCurve.continuousOn_norm_vel.mono hsub)
    have hdom_n1 : (unitrackIter γ₀ (n + 1)).domain = γ₀.domain := unitrackIter_domain γ₀ (n + 1)
    have hsub1 : uIcc p q ⊆ (unitrackIter γ₀ (n + 1)).domain := by
      rw [uIcc_of_le hpq, hdom_n1]
      exact fun u hu ↦ ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩
    have hi2 : IntervalIntegrable (fun t ↦ ‖(unitrackIter γ₀ (n + 1)).toCurve.vel t‖)
        volume p q :=
      ContinuousOn.intervalIntegrable
        ((unitrackIter γ₀ (n + 1)).toCurve.continuousOn_norm_vel.mono hsub1)
    refine intervalIntegral.integral_mono_on hpq hi1 hi2 fun t ht ↦ ?_
    have htn : t ∈ (unitrackIter γ₀ n).domain := hsub (uIcc_of_le hpq ▸ ht)
    rw [unitrackIter_succ]
    change ‖(unitrackIter γ₀ n).toCurve.vel t‖ ≤
      ‖(unitrackMapCurve (unitrackIter γ₀ n).toCurve).vel t‖
    rw [vel_unitrackMapCurve (unitrackIter γ₀ n).toCurve htn]
    exact norm_vel_le_norm_vel_bicycleMap (unitrackIter γ₀ n).toCurve htn

/-- **Propositions `est1` and `est2` (on any subinterval with `L(q) - L(p) < 1`)**:
for any `p ≤ q` in `γ₀.domain` with `δ = L(q) - L(p) < 1`, the length of `γ₀|_{[p, q]}` is at
most `δ / (1 - δ)`. -/
theorem subCurveLength_le_div_one_sub {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {p q : ℝ} (hp : p ∈ γ₀.domain) (hq : q ∈ γ₀.domain) (hpq : p ≤ q)
    (hlt1 : limitX γ₀ q - limitX γ₀ p < 1) :
    subCurveLength γ₀.toCurve p q ≤
      (limitX γ₀ q - limitX γ₀ p) / (1 - (limitX γ₀ q - limitX γ₀ p)) := by
  set δ := limitX γ₀ q - limitX γ₀ p
  have hδ_nonneg : 0 ≤ δ := sub_nonneg.mpr (monotoneOn_limitX hgraph hp hq hpq)
  suffices hε : ∀ ε : ℝ, 0 < ε → δ + ε < 1 →
      subCurveLength γ₀.toCurve p q ≤ (δ + ε) / (1 - (δ + ε)) by
    have htend : Tendsto (fun ε : ℝ ↦ (δ + ε) / (1 - (δ + ε))) (𝓝[>] 0) (𝓝 (δ / (1 - δ))) := by
      have hnum : Tendsto (fun ε : ℝ ↦ δ + ε) (𝓝[>] 0) (𝓝 (δ + 0)) :=
        (continuous_const.add continuous_id).continuousWithinAt
      have hden : Tendsto (fun ε : ℝ ↦ 1 - (δ + ε)) (𝓝[>] 0) (𝓝 (1 - (δ + 0))) :=
        (continuous_const.sub (continuous_const.add continuous_id)).continuousWithinAt
      have hdiv : Tendsto (fun ε : ℝ ↦ (δ + ε) / (1 - (δ + ε))) (𝓝[>] 0)
          (𝓝 ((δ + 0) / (1 - (δ + 0)))) :=
        hnum.div hden (by linarith)
      simpa using hdiv
    refine ge_of_tendsto htend ?_
    have hmem : Ioo (0 : ℝ) (1 - δ) ∈ 𝓝[>] 0 :=
      Ioo_mem_nhdsGT (sub_pos.mpr hlt1)
    exact Eventually.mono hmem fun ε hε_mem ↦ hε ε hε_mem.1 (by linarith [hε_mem.2])
  intro ε hε_pos hδε_lt1
  have htend_q := tendsto_unitrackIter_x_limitX hgraph hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend_q.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε_pos)))
  let n := N
  have hxq_lt : (unitrackIter γ₀ n).x q < limitX γ₀ q + ε := hN n le_rfl
  obtain ⟨fn, hfn⟩ := hgraph n
  let γn := unitrackIter γ₀ n
  have hdom_n : γn.domain = γ₀.domain := unitrackIter_domain γ₀ n
  have hsub_n : Icc p q ⊆ γn.domain := by
    rw [hdom_n]
    exact fun u hu ↦ ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩
  have hstep_bound : ∀ t ∈ Icc p q, horizontalStep fn (γn.x t) < δ + ε := by
    intro t ht
    have htn : t ∈ γn.domain := hsub_n ht
    have ht0 : t ∈ γ₀.domain := hdom_n ▸ htn
    have hstep_eq : horizontalStep fn (γn.x t) = γn.x t - (unitrackIter γ₀ (n + 1)).x t := by
      rw [unitrackIter_succ, unitrackMap_x_eq_sub_horizontalStep hfn htn]
      ring
    have hL_le_n1 : limitX γ₀ t ≤ (unitrackIter γ₀ (n + 1)).x t :=
      limitX_le_unitrackIter_x hgraph ht0 (n + 1)
    have hLp_le_Lt : limitX γ₀ p ≤ limitX γ₀ t :=
      monotoneOn_limitX hgraph hp ht0 ht.1
    have hxn_le_q : γn.x t ≤ γn.x q :=
      (strictMonoOn_x_of_isSmoothGraph hfn).monotoneOn htn (hsub_n (right_mem_Icc.mpr hpq)) ht.2
    linarith
  let C := 1 - (δ + ε)
  have hC_pos : 0 < C := sub_pos.mpr hδε_lt1
  have hlen_le : subCurveLength γn.toCurve p q ≤ (γn.x q - γn.x p) / C := by
    have hvel_bound : ∀ t ∈ Icc p q,
        ‖γn.toCurve.vel t‖ ≤ C⁻¹ * derivWithin γn.toCurve.x γn.domain t := by
      intro t ht
      have htn : t ∈ γn.domain := hsub_n ht
      let vx := derivWithin γn.toCurve.x γn.domain t
      let m := derivWithin fn (Icc 0 1) (γn.x t)
      have hvx_pos : 0 < vx := derivWithin_x_pos_of_isSmoothGraph hfn htn
      have hvy : derivWithin γn.toCurve.y γn.domain t = m * vx :=
        derivWithin_y_eq_of_isSmoothGraph hfn htn
      have hvel_sq : ‖γn.toCurve.vel t‖ ^ 2 = (vx * √(1 + m ^ 2)) ^ 2 := by
        rw [norm_sq_eq_planeX_sq_add_planeY_sq, ← γn.toCurve.derivWithin_x htn,
          ← γn.toCurve.derivWithin_y htn]
        change derivWithin γn.toCurve.x γn.domain t ^ 2 +
          derivWithin γn.toCurve.y γn.domain t ^ 2 = _
        rw [hvy]
        have hsq : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 :=
          Real.sq_sqrt (by linarith [sq_nonneg m])
        calc
          vx ^ 2 + (m * vx) ^ 2 = vx ^ 2 * (1 + m ^ 2) := by ring
          _ = vx ^ 2 * √(1 + m ^ 2) ^ 2 := by rw [hsq]
          _ = (vx * √(1 + m ^ 2)) ^ 2 := by ring
      have hvel_norm : ‖γn.toCurve.vel t‖ = vx * √(1 + m ^ 2) := by
        have hpos2 : 0 < vx * √(1 + m ^ 2) :=
          mul_pos hvx_pos (Real.sqrt_pos.mpr (by linarith [sq_nonneg m]))
        nlinarith [γn.toCurve.norm_vel_pos htn]
      have hcos_gt : C < 1 / √(1 + m ^ 2) := by
        have hs := hstep_bound t ht
        dsimp [horizontalStep] at hs
        rw [Real.cos_arctan] at hs
        dsimp [C]
        linarith
      have hsqrt_le : √(1 + m ^ 2) ≤ C⁻¹ := by
        have hsqrt_pos : 0 < √(1 + m ^ 2) := Real.sqrt_pos.mpr (by linarith [sq_nonneg m])
        have hmul := mul_le_mul_of_nonneg_left hcos_gt.le hsqrt_pos.le
        rw [mul_one_div_cancel hsqrt_pos.ne'] at hmul
        rw [← one_div, le_div_iff₀ hC_pos]
        linarith
      rw [hvel_norm, mul_comm C⁻¹ vx]
      exact mul_le_mul_of_nonneg_left hsqrt_le hvx_pos.le
    have hint_vel : IntervalIntegrable (fun t ↦ ‖γn.toCurve.vel t‖) volume p q :=
      ContinuousOn.intervalIntegrable
        (γn.toCurve.continuousOn_norm_vel.mono (uIcc_of_le hpq ▸ hsub_n))
    have hcont_x' : ContinuousOn (derivWithin γn.toCurve.x γn.domain) (Icc p q) :=
      ((continuous_planeX.comp_continuousOn γn.toCurve.continuousOn_vel).congr fun u hu ↦ by
        have hu' : u ∈ γn.toCurve.domain := hu
        exact γn.toCurve.derivWithin_x hu').mono hsub_n
    have hint_x' : IntervalIntegrable (derivWithin γn.toCurve.x γn.domain) volume p q :=
      ContinuousOn.intervalIntegrable (uIcc_of_le hpq ▸ hcont_x')
    have hftc : ∫ t in p..q, derivWithin γn.toCurve.x γn.domain t = γn.x q - γn.x p := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hpq
        (γn.toCurve.continuousOn_x.mono hsub_n) (fun t ht ↦ ?_) hint_x'
      rcases eq_or_lt_of_le hpq with rfl | hpq_lt
      · simp at ht
      · have htn : t ∈ γn.domain := hsub_n (Ioo_subset_Icc_self ht)
        have hdom : γn.toCurve.domain ∈ 𝓝[>] t :=
          mem_nhdsWithin.mpr ⟨Iio γn.b, isOpen_Iio,
            lt_of_lt_of_le ht.2 (hsub_n (right_mem_Icc.mpr hpq)).2,
            fun u hu ↦ ⟨htn.1.trans hu.2.le, hu.1.le⟩⟩
        exact ((γn.toCurve.differentiableOn_x t htn).hasDerivWithinAt).mono_of_mem_nhdsWithin hdom
    have hmono := intervalIntegral.integral_mono_on hpq hint_vel (hint_x'.const_mul C⁻¹) hvel_bound
    change ∫ u in p..q, ‖γn.toCurve.vel u‖ ≤ (γn.x q - γn.x p) / C
    rw [intervalIntegral.integral_const_mul, hftc, ← div_eq_inv_mul] at hmono
    exact hmono
  have hLp_le_xp : limitX γ₀ p ≤ γn.x p := limitX_le_unitrackIter_x hgraph hp n
  have hdiff_le : γn.x q - γn.x p ≤ δ + ε := by
    dsimp [δ]
    linarith
  exact (subCurveLength_le_unitrackIter γ₀ n hp hq hpq).trans
    (hlen_le.trans (div_le_div_of_nonneg_right hdiff_le hC_pos.le))

/-! ### Final step and Theorem `graphs` (Theorem I) -/

private theorem subCurveLength_le_speed_mul (γ : ImmersedPlanarCurve) {M p q : ℝ}
    (hM : ∀ t ∈ γ.domain, ‖γ.vel t‖ ≤ M) (hp : p ∈ γ.domain) (hq : q ∈ γ.domain) (hpq : p ≤ q) :
    subCurveLength γ p q ≤ M * (q - p) := by
  have hsub : Icc p q ⊆ γ.domain := fun u hu ↦ ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩
  have hint : IntervalIntegrable (fun t ↦ ‖γ.vel t‖) volume p q :=
    ContinuousOn.intervalIntegrable (γ.continuousOn_norm_vel.mono (uIcc_of_le hpq ▸ hsub))
  have hmono := intervalIntegral.integral_mono_on hpq hint intervalIntegrable_const
    (fun t ht ↦ hM t (hsub ht))
  simpa [subCurveLength, mul_comm] using hmono

private theorem subCurveLength_sum_partition (γ : ImmersedPlanarCurve) {p₀ q₀ : ℝ}
    (hp₀ : p₀ ∈ γ.domain) (hq₀ : q₀ ∈ γ.domain) (hp₀q₀ : p₀ < q₀) (N : ℕ) (hN : 0 < N) :
    subCurveLength γ p₀ q₀ = ∑ k ∈ Finset.range N,
      subCurveLength γ (p₀ + (k : ℝ) * ((q₀ - p₀) / N))
        (p₀ + ((k + 1 : ℕ) : ℝ) * ((q₀ - p₀) / N)) := by
  let step := (q₀ - p₀) / N
  let pt : ℕ → ℝ := fun k ↦ p₀ + (k : ℝ) * step
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hp₀q₀) (Nat.cast_pos.mpr hN)
  have hpt_mem : ∀ k ≤ N, pt k ∈ Icc p₀ q₀ := by
    intro k hk
    dsimp [pt]
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    have hmul : (k : ℝ) * step ≤ (N : ℝ) * step := mul_le_mul_of_nonneg_right hk_le hstep_pos.le
    have hNstep : (N : ℝ) * step = q₀ - p₀ :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
    linarith
  have hsum : ∀ m ≤ N, ∑ k ∈ Finset.range m, subCurveLength γ (pt k) (pt (k + 1)) =
      ∫ t in p₀..(pt m), ‖γ.vel t‖ := by
    intro m hm
    induction m with
    | zero => simp [pt]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hm_mem : pt m ∈ Icc p₀ q₀ := hpt_mem m (Nat.le_of_succ_le hm)
      have hm1_mem : pt (m + 1) ∈ Icc p₀ q₀ := hpt_mem (m + 1) hm
      have h1 : IntervalIntegrable (fun t ↦ ‖γ.vel t‖) volume p₀ (pt m) :=
        ContinuousOn.intervalIntegrable
          (γ.continuousOn_norm_vel.mono (uIcc_of_le hm_mem.1 ▸ fun u hu ↦
            ⟨hp₀.1.trans hu.1, (hu.2.trans hm_mem.2).trans hq₀.2⟩))
      have hpt_le : pt m ≤ pt (m + 1) := by
        dsimp [pt]
        push_cast
        linarith
      have h2 : IntervalIntegrable (fun t ↦ ‖γ.vel t‖) volume (pt m) (pt (m + 1)) :=
        ContinuousOn.intervalIntegrable
          (γ.continuousOn_norm_vel.mono (uIcc_of_le hpt_le ▸ fun u hu ↦
            ⟨hp₀.1.trans (hm_mem.1.trans hu.1), (hu.2.trans hm1_mem.2).trans hq₀.2⟩))
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hN_eq : pt N = q₀ := by
    dsimp [pt, step]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    ring
  rw [hsum N le_rfl, hN_eq]
  rfl

private theorem subCurveLength_le_limitX_sub_div_one_sub {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {p₀ q₀ : ℝ} (hp₀ : p₀ ∈ γ₀.domain) (hq₀ : q₀ ∈ γ₀.domain) (hp₀q₀ : p₀ ≤ q₀)
    {η : ℝ} (hη_pos : 0 < η) (hη_half : η < 1 / 2) :
    subCurveLength γ₀.toCurve p₀ q₀ ≤ (limitX γ₀ q₀ - limitX γ₀ p₀) / (1 - η) := by
  rcases eq_or_lt_of_le hp₀q₀ with rfl | hp₀q₀_lt
  · simp [subCurveLength]
  have h1mη_pos : 0 < 1 - η := by linarith
  let L := limitX γ₀
  have hL_mono : MonotoneOn L γ₀.domain := monotoneOn_limitX hgraph
  let M : ℝ := sSup ((fun t ↦ ‖γ₀.toCurve.vel t‖) '' γ₀.domain) + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ sSup ((fun t ↦ ‖γ₀.toCurve.vel t‖) '' γ₀.domain) := by
      have hmem : ‖γ₀.toCurve.vel γ₀.a‖ ∈ (fun t ↦ ‖γ₀.toCurve.vel t‖) '' γ₀.domain :=
        mem_image_of_mem _ γ₀.toCurve.a_mem_domain
      have hbdd : BddAbove ((fun t ↦ ‖γ₀.toCurve.vel t‖) '' γ₀.domain) :=
        (isCompact_Icc.image_of_continuousOn γ₀.toCurve.continuousOn_norm_vel).bddAbove
      exact (norm_nonneg _).trans (le_csSup hbdd hmem)
    linarith
  have hvel_le_M : ∀ t ∈ γ₀.domain, ‖γ₀.toCurve.vel t‖ ≤ M := fun t ht ↦ by
    have hbdd : BddAbove ((fun u ↦ ‖γ₀.toCurve.vel u‖) '' γ₀.domain) :=
      (isCompact_Icc.image_of_continuousOn γ₀.toCurve.continuousOn_norm_vel).bddAbove
    have hle := le_csSup hbdd (mem_image_of_mem _ ht)
    linarith
  have hlocal : ∀ t ∈ γ₀.domain, ∃ r > 0, ∀ p q,
      p ∈ γ₀.domain ∩ Ioo (t - r) (t + r) → q ∈ γ₀.domain ∩ Ioo (t - r) (t + r) → p ≤ q →
      subCurveLength γ₀.toCurve p q ≤ (L q - L p) / (1 - η) := by
    intro t ht
    by_cases hcont : ContinuousWithinAt L γ₀.domain t
    · obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp hcont (η / 2) (half_pos hη_pos)
      refine ⟨r, hr_pos, fun p q hp hq hpq ↦ ?_⟩
      have hp_dist : dist p t < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hq_dist : dist q t < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      have hLp_lt : |L p - L t| < η / 2 := by simpa [Real.dist_eq] using hr hp.1 hp_dist
      have hLq_lt : |L q - L t| < η / 2 := by simpa [Real.dist_eq] using hr hq.1 hq_dist
      have hδ_lt : L q - L p < η := by
        linarith [(abs_lt.mp hLp_lt).1, (abs_lt.mp hLq_lt).2]
      have hδ_nonneg : 0 ≤ L q - L p := sub_nonneg.mpr (hL_mono hp.1 hq.1 hpq)
      have h1 := subCurveLength_le_div_one_sub hgraph hp.1 hq.1 hpq (by linarith)
      exact h1.trans (div_le_div_of_nonneg_left hδ_nonneg (by linarith) (by linarith))
    · let L_left : ℝ := if t = γ₀.a then 0 else sSup (L '' Ico γ₀.a t)
      let L_right : ℝ := if t = γ₀.b then 1 else sInf (L '' Ioc t γ₀.b)
      have hLl_le : L_left ≤ L t := by
        dsimp [L_left, L]
        split_ifs with hta
        · rw [hta, limitX_a]
        · have hat : γ₀.a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
          refine csSup_le ((nonempty_Ico.mpr hat).image _) ?_
          rintro _ ⟨u, hu, rfl⟩
          exact hL_mono ⟨hu.1, hu.2.le.trans ht.2⟩ ht hu.2.le
      have hLr_ge : L t ≤ L_right := by
        dsimp [L_right, L]
        split_ifs with htb
        · rw [htb, limitX_b]
        · have htb' : t < γ₀.b := lt_of_le_of_ne ht.2 htb
          refine le_csInf ((nonempty_Ioc.mpr htb').image _) ?_
          rintro _ ⟨u, hu, rfl⟩
          exact hL_mono ht ⟨ht.1.trans hu.1.le, hu.2⟩ hu.1.le
      have hjump_pos : 0 < L_right - L_left := by
        by_contra hle
        push Not at hle
        have heq : L_left = L_right := le_antisymm (hLl_le.trans hLr_ge) (sub_nonpos.mp hle)
        apply hcont
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hlt_l : ∀ h : γ₀.a < t, ∃ u_l ∈ Ico γ₀.a t, L t - ε < L u_l := by
          intro hat
          have hne : t ≠ γ₀.a := hat.ne'
          have hLl_eq : L_left = sSup (L '' Ico γ₀.a t) := ite_eq_right fun h ↦ absurd h hne
          have hlt_sSup : L t - ε < sSup (L '' Ico γ₀.a t) := by linarith
          obtain ⟨y, ⟨u_l, hu_l, rfl⟩, hy⟩ :=
            exists_lt_of_lt_csSup ((nonempty_Ico.mpr hat).image L) hlt_sSup
          exact ⟨u_l, hu_l, hy⟩
        have hgt_r : ∀ h : t < γ₀.b, ∃ u_r ∈ Ioc t γ₀.b, L u_r < L t + ε := by
          intro htb'
          have hne : t ≠ γ₀.b := htb'.ne
          have hLr_eq : L_right = sInf (L '' Ioc t γ₀.b) := ite_eq_right fun h ↦ absurd h hne
          have hgt_sInf : sInf (L '' Ioc t γ₀.b) < L t + ε := by linarith
          obtain ⟨y, ⟨u_r, hu_r, rfl⟩, hy⟩ :=
            exists_lt_of_csInf_lt ((nonempty_Ioc.mpr htb').image L) hgt_sInf
          exact ⟨u_r, hu_r, hy⟩
        let rl : ℝ := if hat : γ₀.a < t then t - Classical.choose (hlt_l hat) else 1
        let rr : ℝ := if htb' : t < γ₀.b then Classical.choose (hgt_r htb') - t else 1
        have hrl_pos : 0 < rl := by
          dsimp [rl]
          split_ifs with hat
          · exact sub_pos.mpr (Classical.choose_spec (hlt_l hat)).1.2
          · exact zero_lt_one
        have hrr_pos : 0 < rr := by
          dsimp [rr]
          split_ifs with htb'
          · exact sub_pos.mpr (Classical.choose_spec (hgt_r htb')).1.1
          · exact zero_lt_one
        refine ⟨min rl rr, lt_min hrl_pos hrr_pos, fun u hu hdist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist ⊢
        rcases lt_trichotomy u t with hut | rfl | htu
        · have hat : γ₀.a < t := lt_of_le_of_lt hu.1 hut
          have hspec := Classical.choose_spec (hlt_l hat)
          have hrl_eq : rl = t - Classical.choose (hlt_l hat) := by
            dsimp [rl]; split_ifs; rfl
          have hu_gt : Classical.choose (hlt_l hat) < u := by
            linarith [hdist.1, min_le_left rl rr]
          have hLu : L (Classical.choose (hlt_l hat)) ≤ L u :=
            hL_mono ⟨hspec.1.1, hspec.1.2.le.trans ht.2⟩ hu hu_gt.le
          have hLu_le : L u ≤ L t := hL_mono hu ht hut.le
          exact ⟨by linarith [hspec.2], by linarith⟩
        · exact ⟨by linarith, by linarith⟩
        · have htb' : t < γ₀.b := lt_of_lt_of_le htu hu.2
          have hspec := Classical.choose_spec (hgt_r htb')
          have hrr_eq : rr = Classical.choose (hgt_r htb') - t := by
            dsimp [rr]; split_ifs; rfl
          have hu_lt : u < Classical.choose (hgt_r htb') := by
            linarith [hdist.2, min_le_right rl rr]
          have hLu : L u ≤ L (Classical.choose (hgt_r htb')) :=
            hL_mono hu ⟨ht.1.trans hspec.1.1.le, hspec.1.2⟩ hu_lt.le
          have hLu_ge : L t ≤ L u := hL_mono ht hu htu.le
          exact ⟨by linarith, by linarith [hspec.2]⟩
      have hlt_l : ∀ h : γ₀.a < t, ∃ u_l ∈ Ico γ₀.a t, L_left - η / 2 < L u_l := by
        intro hat
        have hLl_eq : L_left = sSup (L '' Ico γ₀.a t) := ite_eq_right fun h ↦ absurd h hat.ne'
        obtain ⟨y, ⟨u_l, hu_l, rfl⟩, hy⟩ :=
          exists_lt_of_lt_csSup ((nonempty_Ico.mpr hat).image L)
            (by linarith : L_left - η / 2 < sSup (L '' Ico γ₀.a t))
        exact ⟨u_l, hu_l, hy⟩
      have hgt_r : ∀ h : t < γ₀.b, ∃ u_r ∈ Ioc t γ₀.b, L u_r < L_right + η / 2 := by
        intro htb'
        have hLr_eq : L_right = sInf (L '' Ioc t γ₀.b) := ite_eq_right fun h ↦ absurd h htb'.ne
        obtain ⟨y, ⟨u_r, hu_r, rfl⟩, hy⟩ :=
          exists_lt_of_csInf_lt ((nonempty_Ioc.mpr htb').image L)
            (by linarith : sInf (L '' Ioc t γ₀.b) < L_right + η / 2)
        exact ⟨u_r, hu_r, hy⟩
      let rl : ℝ := if hat : γ₀.a < t then t - Classical.choose (hlt_l hat) else 1
      let rr : ℝ := if htb' : t < γ₀.b then Classical.choose (hgt_r htb') - t else 1
      have hrl_pos : 0 < rl := by
        dsimp [rl]
        split_ifs with hat
        · exact sub_pos.mpr (Classical.choose_spec (hlt_l hat)).1.2
        · exact zero_lt_one
      have hrr_pos : 0 < rr := by
        dsimp [rr]
        split_ifs with htb'
        · exact sub_pos.mpr (Classical.choose_spec (hgt_r htb')).1.1
        · exact zero_lt_one
      let d_l : ℝ := if L_left < L t then L t - L_left else L_right - L_left
      let d_r : ℝ := if L t < L_right then L_right - L t else L_right - L_left
      let d_min : ℝ := min d_l d_r
      have hd_min_pos : 0 < d_min := by
        refine lt_min ?_ ?_
        · dsimp [d_l]; split_ifs with h <;> linarith
        · dsimp [d_r]; split_ifs with h <;> linarith
      let r : ℝ := min (d_min / (3 * M)) (min rl rr)
      have hr_pos : 0 < r :=
        lt_min (div_pos hd_min_pos (by positivity)) (lt_min hrl_pos hrr_pos)
      refine ⟨r, hr_pos, fun p q hp hq hpq ↦ ?_⟩
      by_cases hqt : q < t
      · have hat : γ₀.a < t := lt_of_le_of_lt hq.1.1 hqt
        have hspec := Classical.choose_spec (hlt_l hat)
        have hrl_eq : rl = t - Classical.choose (hlt_l hat) := by
          dsimp [rl]; split_ifs; rfl
        have hp_gt : Classical.choose (hlt_l hat) < p := by
          linarith [hp.2.1, min_le_right (d_min / (3 * M)) (min rl rr), min_le_left rl rr]
        have hLp : L (Classical.choose (hlt_l hat)) ≤ L p :=
          hL_mono ⟨hspec.1.1, hspec.1.2.le.trans ht.2⟩ hp.1 hp_gt.le
        have hLq : L q ≤ L_left := by
          have hLl_eq : L_left = sSup (L '' Ico γ₀.a t) := ite_eq_right fun h ↦ absurd h hat.ne'
          rw [hLl_eq]
          exact le_csSup ⟨1, by
            rintro _ ⟨u, hu, rfl⟩; exact (limitX_mem_Icc hgraph ⟨hu.1, hu.2.le.trans ht.2⟩).2⟩
            ⟨q, ⟨hq.1.1, hqt⟩, rfl⟩
        have hδ_lt : L q - L p < η := by linarith [hspec.2]
        have hδ_nonneg : 0 ≤ L q - L p := sub_nonneg.mpr (hL_mono hp.1 hq.1 hpq)
        exact (subCurveLength_le_div_one_sub hgraph hp.1 hq.1 hpq (by linarith)).trans
          (div_le_div_of_nonneg_left hδ_nonneg (by linarith) (by linarith))
      · push Not at hqt
        by_cases htp : t < p
        · have htb' : t < γ₀.b := lt_of_lt_of_le htp hp.1.2
          have hspec := Classical.choose_spec (hgt_r htb')
          have hrr_eq : rr = Classical.choose (hgt_r htb') - t := by
            dsimp [rr]; split_ifs; rfl
          have hq_lt : q < Classical.choose (hgt_r htb') := by
            linarith [hq.2.2, min_le_right (d_min / (3 * M)) (min rl rr),
              min_le_right rl rr]
          have hLq : L q ≤ L (Classical.choose (hgt_r htb')) :=
            hL_mono hq.1 ⟨ht.1.trans hspec.1.1.le, hspec.1.2⟩ hq_lt.le
          have hLp : L_right ≤ L p := by
            have hLr_eq : L_right = sInf (L '' Ioc t γ₀.b) := ite_eq_right fun h ↦ absurd h htb'.ne
            rw [hLr_eq]
            exact csInf_le ⟨0, by
              rintro _ ⟨u, hu, rfl⟩; exact (limitX_mem_Icc hgraph ⟨ht.1.trans hu.1.le, hu.2⟩).1⟩
              ⟨p, ⟨htp, hp.1.2⟩, rfl⟩
          have hδ_lt : L q - L p < η := by linarith [hspec.2]
          have hδ_nonneg : 0 ≤ L q - L p := sub_nonneg.mpr (hL_mono hp.1 hq.1 hpq)
          exact (subCurveLength_le_div_one_sub hgraph hp.1 hq.1 hpq (by linarith)).trans
            (div_le_div_of_nonneg_left hδ_nonneg (by linarith) (by linarith))
        · push Not at htp
          rcases eq_or_lt_of_le hpq with rfl | hpq_lt
          · simp [subCurveLength]
          · have hlen_M : subCurveLength γ₀.toCurve p q ≤ M * (q - p) :=
              subCurveLength_le_speed_mul γ₀.toCurve hvel_le_M hp.1 hq.1 hpq
            have hqp_le : q - p ≤ 2 * r := by linarith [hp.2.1, hq.2.2]
            have hr_le : r ≤ d_min / (3 * M) := min_le_left _ _
            have hM2r : M * (2 * r) ≤ d_min := by
              rw [le_div_iff₀ (by positivity)] at hr_le
              linarith
            have hδ_nonneg : 0 ≤ L q - L p := sub_nonneg.mpr (hL_mono hp.1 hq.1 hpq)
            have hδ_le_div : L q - L p ≤ (L q - L p) / (1 - η) := by
              rw [le_div_iff₀ h1mη_pos]
              nlinarith
            rcases eq_or_lt_of_le htp with hpt_eq | hpt
            · have htq : t < q := lt_of_eq_of_lt hpt_eq.symm hpq_lt
              have htb' : t < γ₀.b := lt_of_lt_of_le htq hq.1.2
              have hLr_eq : L_right = sInf (L '' Ioc t γ₀.b) :=
                ite_eq_right fun h ↦ absurd h htb'.ne
              have hLq_ge : L_right ≤ L q := by
                rw [hLr_eq]
                exact csInf_le ⟨0, by
                  rintro _ ⟨u, hu, rfl⟩
                  exact (limitX_mem_Icc hgraph ⟨ht.1.trans hu.1.le, hu.2⟩).1⟩
                  ⟨q, ⟨htq, hq.1.2⟩, rfl⟩
              by_cases hLt_lt : L t < L_right
              · have hd_le : d_min ≤ L q - L p := by
                  have h1 : d_min ≤ d_r := min_le_right _ _
                  have h2 : d_r = L_right - L t := by
                    dsimp [d_r]; split_ifs; rfl
                  rw [hpt_eq]; linarith
                exact hlen_M.trans ((mul_le_mul_of_nonneg_left hqp_le hM_pos.le).trans
                  (hM2r.trans (hd_le.trans hδ_le_div)))
              · have hLt_le : L t ≤ L_right := by
                  rw [hLr_eq]
                  exact le_csInf ((nonempty_Ioc.mpr htb').image L) (by
                    rintro _ ⟨u, hu, rfl⟩
                    exact hL_mono ht ⟨ht.1.trans hu.1.le, hu.2⟩ hu.1.le)
                have hLt_eq : L t = L_right := le_antisymm hLt_le (not_lt.mp hLt_lt)
                have hspec := Classical.choose_spec (hgt_r htb')
                have hrr_eq : rr = Classical.choose (hgt_r htb') - t := by
                  dsimp [rr]; split_ifs; rfl
                have hq_lt : q < Classical.choose (hgt_r htb') := by
                  linarith [hq.2.2, min_le_right (d_min / (3 * M)) (min rl rr),
                    min_le_right rl rr]
                have hLq : L q ≤ L (Classical.choose (hgt_r htb')) :=
                  hL_mono hq.1 ⟨ht.1.trans hspec.1.1.le, hspec.1.2⟩ hq_lt.le
                have hδ_lt : L q - L p < η := by rw [hpt_eq, hLt_eq]; linarith [hspec.2]
                exact (subCurveLength_le_div_one_sub hgraph hp.1 hq.1 hpq (by linarith)).trans
                  (div_le_div_of_nonneg_left hδ_nonneg (by linarith) (by linarith))
            · have hat : γ₀.a < t := lt_of_le_of_lt hp.1.1 hpt
              have hLl_eq : L_left = sSup (L '' Ico γ₀.a t) :=
                ite_eq_right fun h ↦ absurd h hat.ne'
              have hLp_le : L p ≤ L_left := by
                rw [hLl_eq]
                exact le_csSup ⟨1, by
                  rintro _ ⟨u, hu, rfl⟩
                  exact (limitX_mem_Icc hgraph ⟨hu.1, hu.2.le.trans ht.2⟩).2⟩
                  ⟨p, ⟨hp.1.1, hpt⟩, rfl⟩
              rcases eq_or_lt_of_le hqt with htq_eq | htq
              · by_cases hLt_gt : L_left < L t
                · have hd_le : d_min ≤ L q - L p := by
                    have h1 : d_min ≤ d_l := min_le_left _ _
                    have h2 : d_l = L t - L_left := by
                      dsimp [d_l]; split_ifs; rfl
                    rw [← htq_eq]; linarith
                  exact hlen_M.trans ((mul_le_mul_of_nonneg_left hqp_le hM_pos.le).trans
                    (hM2r.trans (hd_le.trans hδ_le_div)))
                · have hLt_ge : L_left ≤ L t := by
                    rw [hLl_eq]
                    exact csSup_le ((nonempty_Ico.mpr hat).image L) (by
                      rintro _ ⟨u, hu, rfl⟩
                      exact hL_mono ⟨hu.1, hu.2.le.trans ht.2⟩ ht hu.2.le)
                  have hLt_eq : L t = L_left := le_antisymm (not_lt.mp hLt_gt) hLt_ge
                  have hspec := Classical.choose_spec (hlt_l hat)
                  have hrl_eq : rl = t - Classical.choose (hlt_l hat) := by
                    dsimp [rl]; split_ifs; rfl
                  have hp_gt : Classical.choose (hlt_l hat) < p := by
                    linarith [hp.2.1, min_le_right (d_min / (3 * M)) (min rl rr),
                      min_le_left rl rr]
                  have hLp : L (Classical.choose (hlt_l hat)) ≤ L p :=
                    hL_mono ⟨hspec.1.1, hspec.1.2.le.trans ht.2⟩ hp.1 hp_gt.le
                  have hδ_lt : L q - L p < η := by rw [← htq_eq, hLt_eq]; linarith [hspec.2]
                  exact (subCurveLength_le_div_one_sub hgraph hp.1 hq.1 hpq (by linarith)).trans
                    (div_le_div_of_nonneg_left hδ_nonneg (by linarith) (by linarith))
              · have htb' : t < γ₀.b := lt_of_lt_of_le htq hq.1.2
                have hLr_eq : L_right = sInf (L '' Ioc t γ₀.b) :=
                  ite_eq_right fun h ↦ absurd h htb'.ne
                have hLq_ge : L_right ≤ L q := by
                  rw [hLr_eq]
                  exact csInf_le ⟨0, by
                    rintro _ ⟨u, hu, rfl⟩
                    exact (limitX_mem_Icc hgraph ⟨ht.1.trans hu.1.le, hu.2⟩).1⟩
                    ⟨q, ⟨htq, hq.1.2⟩, rfl⟩
                have hd_le : d_min ≤ L q - L p := by
                  have h1 : d_min ≤ d_l := min_le_left _ _
                  have h2 : d_l ≤ L_right - L_left := by
                    dsimp [d_l]; split_ifs with h <;> linarith
                  linarith
                exact hlen_M.trans ((mul_le_mul_of_nonneg_left hqp_le hM_pos.le).trans
                  (hM2r.trans (hd_le.trans hδ_le_div)))
  let rad : γ₀.domain → ℝ := fun t ↦ Classical.choose (hlocal t.1 t.2)
  have hrad_pos : ∀ t : γ₀.domain, 0 < rad t := fun t ↦ (Classical.choose_spec (hlocal t.1 t.2)).1
  have hcover : Icc p₀ q₀ ⊆ ⋃ t : γ₀.domain, Ioo (t.1 - rad t / 2) (t.1 + rad t / 2) := by
    intro u hu
    have hu_dom : u ∈ γ₀.domain := ⟨hp₀.1.trans hu.1, hu.2.trans hq₀.2⟩
    refine mem_iUnion.mpr ⟨⟨u, hu_dom⟩, ?_⟩
    have hr := hrad_pos ⟨u, hu_dom⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : γ₀.domain ↦ Ioo (t.1 - rad t / 2) (t.1 + rad t / 2))
    (fun _ ↦ isOpen_Ioo) hcover
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hp₀_mem := hF (left_mem_Icc.mpr hp₀q₀)
    simp [hemp] at hp₀_mem
  let ρ : ℝ := F.inf' hF_ne (fun t ↦ rad t / 2)
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ half_pos (hrad_pos t)
  obtain ⟨N, hN⟩ := exists_nat_gt ((q₀ - p₀) / ρ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (sub_pos.mpr hp₀q₀_lt) hρ_pos]
  let step := (q₀ - p₀) / N
  let pt : ℕ → ℝ := fun k ↦ p₀ + (k : ℝ) * step
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hp₀q₀_lt) (Nat.cast_pos.mpr hN_pos)
  have hstep_lt_ρ : step < ρ := by
    dsimp [step]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    rw [div_lt_iff₀ hρ_pos] at hN
    linarith
  have hpt_mem : ∀ k ≤ N, pt k ∈ Icc p₀ q₀ := by
    intro k hk
    dsimp [pt]
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    have hmul : (k : ℝ) * step ≤ (N : ℝ) * step := mul_le_mul_of_nonneg_right hk_le hstep_pos.le
    have hNstep : (N : ℝ) * step = q₀ - p₀ :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')
    linarith
  have hsub_bound : ∀ k ∈ Finset.range N,
      subCurveLength γ₀.toCurve (pt k) (pt (k + 1)) ≤ (L (pt (k + 1)) - L (pt k)) / (1 - η) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hpk_pq : pt k ∈ Icc p₀ q₀ := hpt_mem k (Nat.le_of_lt hk)
    have hpk1_pq : pt (k + 1) ∈ Icc p₀ q₀ := hpt_mem (k + 1) hk
    have hpk : pt k ∈ γ₀.domain := ⟨hp₀.1.trans hpk_pq.1, hpk_pq.2.trans hq₀.2⟩
    have hpk1 : pt (k + 1) ∈ γ₀.domain := ⟨hp₀.1.trans hpk1_pq.1, hpk1_pq.2.trans hq₀.2⟩
    have hpk_le : pt k ≤ pt (k + 1) := by
      dsimp [pt]
      push_cast
      linarith
    let mid := (pt k + pt (k + 1)) / 2
    have hmid_mem : mid ∈ Icc p₀ q₀ := by
      dsimp [mid]
      exact ⟨by linarith [hpk_pq.1, hpk1_pq.1], by linarith [hpk_pq.2, hpk1_pq.2]⟩
    obtain ⟨t, htF, hmid_ball⟩ := mem_iUnion₂.mp (hF hmid_mem)
    dsimp [mid] at hmid_ball
    have hρ_le : ρ ≤ rad t / 2 := Finset.inf'_le _ htF
    have hdiff : pt (k + 1) - pt k = step := by
      dsimp [pt]
      push_cast
      ring
    have hpk_in : pt k ∈ γ₀.domain ∩ Ioo (t.1 - rad t) (t.1 + rad t) := by
      refine ⟨hpk, ?_, ?_⟩
      · linarith [hmid_ball.1]
      · linarith [hmid_ball.2, hrad_pos t]
    have hpk1_in : pt (k + 1) ∈ γ₀.domain ∩ Ioo (t.1 - rad t) (t.1 + rad t) := by
      refine ⟨hpk1, ?_, ?_⟩
      · linarith [hmid_ball.1, hrad_pos t]
      · linarith [hmid_ball.2]
    exact (Classical.choose_spec (hlocal t.1 t.2)).2 (pt k) (pt (k + 1)) hpk_in hpk1_in hpk_le
  rw [subCurveLength_sum_partition γ₀.toCurve hp₀ hq₀ hp₀q₀_lt N hN_pos]
  calc
    ∑ k ∈ Finset.range N, subCurveLength γ₀.toCurve (pt k) (pt (k + 1))
      ≤ ∑ k ∈ Finset.range N, (L (pt (k + 1)) - L (pt k)) / (1 - η) :=
        Finset.sum_le_sum hsub_bound
    _ = (∑ k ∈ Finset.range N, (L (pt (k + 1)) - L (pt k))) / (1 - η) := by
        rw [Finset.sum_div]
    _ = (L (pt N) - L (pt 0)) / (1 - η) := by
        rw [Finset.sum_range_sub (fun k ↦ L (pt k)) N]
    _ = (L q₀ - L p₀) / (1 - η) := by
        have hpt0 : pt 0 = p₀ := by simp [pt]
        have hptN : pt N = q₀ := by
          dsimp [pt, step]
          rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
          ring
        rw [hpt0, hptN]

/-- **Proposition `est2`**: for any `p ≤ q` in `γ₀.domain`,
`Len(γ_0|_{[p, q]}) ≤ L(q) - L(p)`. -/
theorem subCurveLength_le_limitX_sub {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f)
    {p q : ℝ} (hp : p ∈ γ₀.domain) (hq : q ∈ γ₀.domain) (hpq : p ≤ q) :
    subCurveLength γ₀.toCurve p q ≤ limitX γ₀ q - limitX γ₀ p := by
  have htend : Tendsto (fun η : ℝ ↦ (limitX γ₀ q - limitX γ₀ p) / (1 - η))
      (𝓝[>] 0) (𝓝 ((limitX γ₀ q - limitX γ₀ p) / (1 - 0))) := by
    have hden : Tendsto (fun η : ℝ ↦ 1 - η) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      (continuous_const.sub continuous_id).continuousWithinAt
    exact tendsto_const_nhds.div hden (by norm_num)
  rw [sub_zero, div_one] at htend
  refine ge_of_tendsto htend ?_
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  exact Eventually.mono hmem fun η hη_mem ↦
    subCurveLength_le_limitX_sub_div_one_sub hgraph hp hq hpq hη_mem.1 hη_mem.2

/-- **Final step of Section 5**: if every iterate `γ_n = φ^n(γ_0)` is a smooth graph on `[0, 1]`,
then `Len(γ_0) ≤ 1`. -/
theorem curveLength_le_one_of_forall_isSmoothGraph {γ₀ : HorizontalUnitrack}
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f) :
    γ₀.curveLength ≤ 1 := by
  have h := subCurveLength_le_limitX_sub hgraph (p := γ₀.a) (q := γ₀.b)
    γ₀.toCurve.a_mem_domain γ₀.toCurve.b_mem_domain γ₀.hab.le
  change subCurveLength γ₀.toCurve γ₀.a γ₀.b ≤ _ at h
  rw [limitX_b, limitX_a, sub_zero] at h
  exact h

/-- **Theorem `graphs` (Theorem I)**: If every iterate `γ_n = φ^n(γ_0)` is the graph of a smooth
function `f_n : [0, 1] → ℝ`, then `γ_0` is trivial (`y_0 ≡ 0`). -/
theorem isTrivial_of_forall_isSmoothGraph (γ₀ : HorizontalUnitrack)
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f) :
    γ₀.IsTrivial := by
  have hle := curveLength_le_one_of_forall_isSmoothGraph hgraph
  have hge := one_le_curveLength γ₀
  exact (isTrivial_iff_curveLength_eq_one γ₀).mpr (le_antisymm hle hge)

/-- **Theorem `graphs` (Theorem I, function-vanishing form)**: If `y_n(t) = f_n(x_n(t))` for
smooth functions `f_n : [0, 1] → ℝ` for all `n ≥ 0`, then `f_n(x) = 0` for all `n ∈ ℕ` and all
`x ∈ [0, 1]`. -/
theorem forall_eq_zero_of_forall_isSmoothGraph (γ₀ : HorizontalUnitrack)
    (f : ℕ → ℝ → ℝ) (hgraph : ∀ n : ℕ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) (f n)) :
    ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, f n x = 0 := by
  have htriv0 : γ₀.IsTrivial :=
    isTrivial_of_forall_isSmoothGraph γ₀ (fun n ↦ ⟨f n, hgraph n⟩)
  intro n x hx
  have htriv_n : (unitrackIter γ₀ n).IsTrivial := by
    induction n with
    | zero => exact htriv0
    | succ k ih =>
      rw [unitrackIter_succ, isTrivial_unitrackMap_iff]
      exact ih
  let γn := unitrackIter γ₀ n
  have himg : γn.toCurve.x '' γn.domain = Icc 0 1 := by
    have h1 := γn.toCurve.continuousOn_x.image_Icc_of_monotoneOn γn.hab.le
      (strictMonoOn_x_of_isSmoothGraph (hgraph n)).monotoneOn
    change γn.toCurve.x '' Icc γn.a γn.b = Icc 0 1
    have hxa : γn.toCurve.x γn.a = 0 := γn.x_a
    have hxb : γn.toCurve.x γn.b = 1 := γn.x_b
    simpa [hxa, hxb] using h1
  rw [← himg] at hx
  rcases hx with ⟨t, ht, rfl⟩
  have heq_y : f n (γn.toCurve.x t) = γn.y t := ((hgraph n).2 t ht).2.symm
  rw [heq_y]
  exact htriv_n t ht

/-- **Theorem `graphs` (Theorem I, contrapositive form)**: if `γ_0` is not trivial, then some
iterate `γ_n` fails to be a smooth graph on `[0, 1]`. -/
theorem exists_not_isSmoothGraph_of_not_isTrivial (γ₀ : HorizontalUnitrack)
    (hnt : ¬ γ₀.IsTrivial) :
    ∃ n : ℕ, ¬ ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f := by
  by_contra h
  push Not at h
  exact hnt (isTrivial_of_forall_isSmoothGraph γ₀ h)

/-- **Theorem `graphs` (Theorem I, unconstrained-domain form)**: if every iterate `γ_n` satisfies
`y_n(t) = f_n(x_n(t))` on `γ_0.domain` for some `C^∞` function `f_n : ℝ → ℝ`, then `γ_0` is
trivial. -/
theorem isTrivial_of_forall_isSmoothGraph_univ (γ₀ : HorizontalUnitrack)
    (hgraph : ∀ n : ℕ, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      ∀ t ∈ γ₀.domain, (unitrackIter γ₀ n).y t = f ((unitrackIter γ₀ n).x t)) :
    γ₀.IsTrivial := by
  refine isTrivial_of_forall_isSmoothGraph γ₀ fun n ↦ ?_
  obtain ⟨f, hf_cd, hf_eq⟩ := hgraph n
  let γn := unitrackIter γ₀ n
  have hdom : γn.domain = γ₀.domain := unitrackIter_domain γ₀ n
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by simp)
  have hne : ∀ t ∈ γn.domain, derivWithin γn.toCurve.x γn.domain t ≠ 0 := by
    intro t ht hx0
    have hcomp : HasDerivWithinAt (f ∘ γn.toCurve.x)
        (deriv f (γn.x t) * derivWithin γn.toCurve.x γn.domain t) γn.domain t :=
      (hf_diff (γn.x t)).hasDerivAt.comp_hasDerivWithinAt t
        (γn.toCurve.differentiableOn_x t ht).hasDerivWithinAt
    have hcongr : EqOn γn.toCurve.y (f ∘ γn.toCurve.x) γn.domain :=
      fun u hu ↦ hf_eq u (hdom ▸ hu)
    have hy0 : derivWithin γn.toCurve.y γn.domain t = 0 := by
      rw [(hcomp.congr hcongr (hcongr ht)).derivWithin (γn.toCurve.uniqueDiffOn_domain t ht),
        hx0, mul_zero]
    have hvel0 : γn.toCurve.vel t = 0 := by
      have ht' : t ∈ γn.toCurve.domain := ht
      apply planePt_ext
      · rw [← γn.toCurve.derivWithin_x ht']
        exact hx0
      · rw [← γn.toCurve.derivWithin_y ht']
        exact hy0
    exact γn.toCurve.immersed t ht hvel0
  have hmono := (strictMonoOn_x_of_derivWithin_x_ne_zero γn hne).monotoneOn
  refine ⟨f, hf_cd.contDiffOn, fun t ht ↦ ⟨⟨?_, ?_⟩, hf_eq t (hdom ▸ ht)⟩⟩
  · have hxa : γn.x γn.a = 0 := γn.x_a
    rw [← hxa]
    exact hmono γn.toCurve.a_mem_domain ht ht.1
  · have hxb : γn.x γn.b = 1 := γn.x_b
    rw [← hxb]
    exact hmono ht γn.toCurve.b_mem_domain ht.2

end Papers.arxiv_2510_10388
