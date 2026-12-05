module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Papers.arxiv_2501_05804.Errata

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Counterexamples to General `(9)`–`(10)` Claims (`huberLag`, `arXiv:2501.05804v1`)

This module formalizes genuine-carrier counterexamples showing why `Proposition 2.6(2)`,
`Lemma 2.4`, and `Theorem 3.2` of `arXiv:2501.05804v1` fail under the printed hypotheses
`(9)`–`(10)` alone (`huberLag`, which satisfies `(9)` and `(10)` via `huberLag_fiber_sub_le` and
`huberLag_antitone_time`), even when `1 ≤ E_t` holds everywhere (`shiftedInverseSubordinator`)
and `1 ≤ K`:

1. **`Proposition 2.6(2)` without coercivity (`main.tex` lines 305–310)**: on the compact set
   `huberProp26Dom ⊆ EuclideanSpace ℝ (Fin 2)` (`[0, 1] × {0}`) with open quotient map
   `huberProp26Quotient` and intrinsically `√5`-Lipschitz section
   `huberProp26Section (y₀, 0) = (y₀, 2 y₀)`, `u_β((1, 0), t) ≤ 1 < 2 = g((1, 0))` for all
   `0 < β < 1` and `t > 0`, refuting both `u_β(x, t) → g(x)` (`t → 0⁺`) and `|u_β - g| ≤ c t^β`.
2. **`Lemma 2.4` for `(9)`–`(10)` Lagrangians even with `1 ≤ E_t` and `1 ≤ K` (`main.tex`
   lines 413–419, 430)**: on `euclideanCube 1 0 1` (`K = 1 ≥ 1`), both pathwise (`1 ≤ r₁ = 1 <
   r₂ = 101 / 100`) and expectation (`shiftedInverseSubordinator`, `1 ≤ 1 + E_t`) dynamic
   programming fail for `huberLag`.
3. **`Theorem 3.2` for `(9)`–`(10)` Lagrangians even with `1 ≤ E_t` and `1 ≤ K` (`main.tex`
   lines 401–409, 430, 453–455)**: on `euclideanCube 1 1000 1001` (`K = 1 ≥ 1`) with
   `shiftedInverseSubordinator` (`1 ≤ 1 + E_t` everywhere), at the interior point
   `x = q = 1000 + 1 / 2`, `u_β^shift` is genuinely spatially Fréchet differentiable, time
   differentiable everywhere on `(0, ∞)`, antitone in time, and `RiemannLiouvilleIntegrable`, yet
   `∂^β_{(0,t]} u_β^shift(x, t) + (⟪D, q⟫ - (√2 * K) * √(huberLag (f q))) > 0` for small `t > 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `huberLag_le_norm`, `fiberHopfLax_huberLag_tentCube_eq_quadraticLag`.
* `huberProp26Dom`, `huberProp26Homeo`, `compactSpace_huberProp26Dom`, `huberProp26Quotient`,
  `isOpenQuotientMap_huberProp26Quotient`, `huberProp26Section`,
  `isIntrinsicallyLipschitzSection_huberProp26Section`, `sectionMaxCoord_huberProp26Section`,
  `erratum_prop2_6_two_huberLag`.
* `erratum_lemma2_4_pathwise_huberLag`, `erratum_lemma2_4_expectation_huberLag`.
* `erratum_theorem3_2_huberLag_shifted`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Shared `huberLag` comparison and interval quadratic coincidence -/

section HuberHelpers

/-- Sublinear upper bound `huberLag v ≤ ‖v‖` for all `v : EuclideanSpace ℝ (Fin κ)`. -/
theorem huberLag_le_norm {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) : huberLag v ≤ ‖v‖ := by
  rw [huberLag_def]
  split_ifs with h
  · have hnn := norm_nonneg v
    nlinarith
  · linarith

/-- When `a ≤ b`, `0 < r`, and `b - a ≤ r`, `fiberHopfLax` for `huberLag` on `euclideanCube 1 a b`
coincides identically with `fiberHopfLax` for `quadraticLag` because every normalized displacement
has norm at most `1`. -/
theorem fiberHopfLax_huberLag_tentCube_eq_quadraticLag {a b : ℝ} (hab : a ≤ b) {r : ℝ}
    (hr : 0 < r) (hbar : b - a ≤ r) (x : euclideanCube 1 a b) :
    fiberHopfLax (isSectionOf_val_tentCube 1 a b hab) (continuous_tentCube 1 a b hab)
        huberLag r x =
      fiberHopfLax (isSectionOf_val_tentCube 1 a b hab) (continuous_tentCube 1 a b hab)
        quadraticLag r x := by
  have hsec := isSectionOf_val_tentCube 1 a b hab
  have hπ := continuous_tentCube 1 a b hab
  rw [fiberHopfLax_def, fiberHopfLax_def]
  congr 1
  funext z
  have hnorm_xz : ‖(x : EuclideanSpace ℝ (Fin 1)) - (z : EuclideanSpace ℝ (Fin 1))‖ ≤ b - a := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
      PiLp.sub_apply]
    exact abs_le.mpr ⟨by linarith [(x.2 0).1, (z.2 0).2], by linarith [(x.2 0).2, (z.2 0).1]⟩
  have hle1 : ‖r⁻¹ • (x.1 - closestFiberPoint hsec hπ x.1 z)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      norm_sub_closestFiberPoint hsec hπ x.1 z, infDist_preimage_tentCube 1 a b hab x z,
      inv_mul_eq_div, div_le_one hr]
    exact hnorm_xz.trans hbar
  rw [huberLag_def, ite_eq_left hle1, quadraticLag_def]

end HuberHelpers

/-! ### Part 2: `Proposition 2.6(2)` counterexample for `huberLag` (`ℓ = √5`) -/

section Prop2_6TwoErratum

/-- Compact base segment `[0, 1] × {0} ⊆ EuclideanSpace ℝ (Fin 2)` for the `Proposition 2.6(2)`
counterexample. -/
def huberProp26Dom : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v : EuclideanSpace ℝ (Fin 2) | v.ofLp 0 ∈ Icc (0 : ℝ) 1 ∧ v.ofLp 1 = 0}

/-- Membership characterization for `huberProp26Dom`. -/
theorem huberProp26Dom_def (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ huberProp26Dom ↔ v.ofLp 0 ∈ Icc (0 : ℝ) 1 ∧ v.ofLp 1 = 0 := Iff.rfl

/-- Homeomorphism `[0, 1] ≃ₜ huberProp26Dom` embedding `[0, 1]` onto `[0, 1] × {0}`. -/
noncomputable def huberProp26Homeo : Set.Icc (0 : ℝ) 1 ≃ₜ huberProp26Dom where
  toFun t :=
    ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then t.1 else 0),
      by simp [huberProp26Dom_def, t.2]⟩
  invFun y := ⟨y.1.ofLp 0, y.2.1⟩
  left_inv t := by ext; simp
  right_inv y := by
    ext i
    fin_cases i
    · simp
    · simp [y.2.2]
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · simpa using continuous_subtype_val
    · simpa using continuous_const
  continuous_invFun := Continuous.subtype_mk
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val) _

/-- Coordinate evaluation of `huberProp26Homeo`. -/
theorem huberProp26Homeo_val_ofLp (t : Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    (huberProp26Homeo t : EuclideanSpace ℝ (Fin 2)).ofLp i = if i = 0 then t.1 else 0 := by
  rw [huberProp26Homeo]
  rfl

/-- Compactness of `huberProp26Dom`. -/
theorem isCompact_huberProp26Dom : IsCompact huberProp26Dom := by
  have hrange : Set.range (fun t : Set.Icc (0 : ℝ) 1 ↦ (huberProp26Homeo t :
      EuclideanSpace ℝ (Fin 2))) = huberProp26Dom := by
    ext v
    simp only [Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact (huberProp26Homeo ⟨t, ht⟩).2
    · intro hv
      refine ⟨v.ofLp 0, hv.1, ?_⟩
      ext i
      fin_cases i
      · simp [huberProp26Homeo_val_ofLp]
      · simpa [huberProp26Homeo_val_ofLp] using hv.2.symm
  rw [← hrange]
  exact isCompact_range (continuous_subtype_val.comp huberProp26Homeo.continuous)

/-- Compact-space instance for the subtype `huberProp26Dom`. -/
instance compactSpace_huberProp26Dom : CompactSpace huberProp26Dom :=
  isCompact_iff_compactSpace.mp isCompact_huberProp26Dom

/-- Open quotient map `π : EuclideanSpace ℝ (Fin 2) → huberProp26Dom` sending
`(v₀, v₁) ↦ (tentInterval 0 1 zero_le_one v₀, 0)`. -/
noncomputable def huberProp26Quotient (v : EuclideanSpace ℝ (Fin 2)) : huberProp26Dom :=
  huberProp26Homeo (tentInterval 0 1 zero_le_one (v.ofLp 0))

/-- Unfolding identity for `huberProp26Quotient`. -/
theorem huberProp26Quotient_def (v : EuclideanSpace ℝ (Fin 2)) :
    huberProp26Quotient v = huberProp26Homeo (tentInterval 0 1 zero_le_one (v.ofLp 0)) := by
  rw [huberProp26Quotient]

/-- `huberProp26Quotient` is an open quotient map `EuclideanSpace ℝ (Fin 2) → huberProp26Dom`. -/
theorem isOpenQuotientMap_huberProp26Quotient :
    _root_.IsOpenQuotientMap huberProp26Quotient := by
  have hproj0 : _root_.IsOpenQuotientMap (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) := by
    refine ⟨fun y ↦ ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y else 0), by simp⟩,
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0, fun U hU ↦ ?_⟩
    rw [Metric.isOpen_iff] at hU ⊢
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨ε, hε, hball⟩ := hU v hv
    refine ⟨ε, hε, fun y hy ↦ ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y else v.ofLp 1),
      hball ?_, by simp⟩⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, ↓reduceIte, one_ne_zero, sub_self, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs]
    exact hy
  have hcomp : huberProp26Quotient =
      (huberProp26Homeo ∘ tentInterval 0 1 zero_le_one) ∘
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) :=
    funext huberProp26Quotient_def
  rw [hcomp]
  exact ((⟨huberProp26Homeo.surjective, huberProp26Homeo.continuous,
    huberProp26Homeo.isOpenMap⟩ : _root_.IsOpenQuotientMap huberProp26Homeo).comp
    (isOpenQuotientMap_tentInterval 0 1 zero_le_one)).comp hproj0

/-- Continuity of `huberProp26Quotient`. -/
@[continuity, fun_prop]
theorem continuous_huberProp26Quotient : Continuous huberProp26Quotient :=
  isOpenQuotientMap_huberProp26Quotient.continuous

/-- Smooth sloped section `f : huberProp26Dom → EuclideanSpace ℝ (Fin 2)` given by
`f(y₀, 0) = (y₀, 2 y₀)`. -/
noncomputable def huberProp26Section (y : huberProp26Dom) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then y.1.ofLp 0 else 2 * y.1.ofLp 0

/-- Unfolding identity for `huberProp26Section`. -/
theorem huberProp26Section_def (y : huberProp26Dom) :
    huberProp26Section y =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then y.1.ofLp 0 else 2 * y.1.ofLp 0 := by
  rw [huberProp26Section]

/-- Continuity of `huberProp26Section`. -/
@[continuity, fun_prop]
theorem continuous_huberProp26Section : Continuous huberProp26Section := by
  have heq : huberProp26Section = fun y : huberProp26Dom ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then y.1.ofLp 0 else 2 * y.1.ofLp 0 :=
    funext huberProp26Section_def
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hp0 : Continuous (fun y : huberProp26Dom ↦ y.1.ofLp 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
  fin_cases i
  · simpa using hp0
  · exact Continuous.mul continuous_const hp0

/-- `huberProp26Section` is a section of `huberProp26Quotient`. -/
theorem isSectionOf_huberProp26Section :
    IsSectionOf huberProp26Quotient huberProp26Section := by
  intro y
  rw [huberProp26Quotient_def]
  have h0 : (huberProp26Section y).ofLp 0 = y.1.ofLp 0 := by simp [huberProp26Section_def]
  rw [h0, tentInterval_of_mem_Icc 0 1 zero_le_one y.2.1]
  ext i
  fin_cases i
  · simp [huberProp26Homeo_val_ofLp]
  · simpa [huberProp26Homeo_val_ofLp] using y.2.2.symm

/-- `huberProp26Section` is an intrinsically `√5`-Lipschitz section of `huberProp26Quotient`. -/
theorem isIntrinsicallyLipschitzSection_huberProp26Section :
    IsIntrinsicallyLipschitzSection huberProp26Quotient (Real.sqrt 5) huberProp26Section := by
  have h1_le : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt' zero_lt_one]; norm_num
  refine ⟨h1_le, isSectionOf_huberProp26Section, fun y z ↦ ?_⟩
  have hdist_yz : dist (huberProp26Section y) (huberProp26Section z) =
      Real.sqrt 5 * |y.1.ofLp 0 - z.1.ofLp 0| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, huberProp26Section_def, ↓reduceIte, one_ne_zero,
      Real.norm_eq_abs, sq_abs]
    have hsum : (y.1.ofLp 0 - z.1.ofLp 0) ^ 2 + (2 * y.1.ofLp 0 - 2 * z.1.ofLp 0) ^ 2 =
        5 * (y.1.ofLp 0 - z.1.ofLp 0) ^ 2 := by ring
    rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  have hinf_ge : |y.1.ofLp 0 - z.1.ofLp 0| ≤
      Metric.infDist (huberProp26Section y) (huberProp26Quotient ⁻¹' {z}) := by
    rw [Metric.le_infDist (isSectionOf_huberProp26Section.preimage_singleton_nonempty z)]
    intro w hw
    rw [mem_preimage, mem_singleton_iff, huberProp26Quotient_def] at hw
    have ht_w : tentInterval 0 1 zero_le_one (w.ofLp 0) = ⟨z.1.ofLp 0, z.2.1⟩ := by
      have hinj := huberProp26Homeo.injective
      have h1 : huberProp26Homeo (tentInterval 0 1 zero_le_one (w.ofLp 0)) =
          huberProp26Homeo ⟨z.1.ofLp 0, z.2.1⟩ := by
        rw [hw]
        ext i
        fin_cases i
        · simp [huberProp26Homeo_val_ofLp]
        · simpa [huberProp26Homeo_val_ofLp] using z.2.2
      exact hinj h1
    have htent_y : tentInterval 0 1 zero_le_one ((huberProp26Section y).ofLp 0) =
        ⟨y.1.ofLp 0, y.2.1⟩ := by
      have h0 : (huberProp26Section y).ofLp 0 = y.1.ofLp 0 := by simp [huberProp26Section_def]
      rw [h0, tentInterval_of_mem_Icc 0 1 zero_le_one y.2.1]
    have hlip := (lipschitzWith_tentInterval 0 1 zero_le_one).dist_le_mul
      ((huberProp26Section y).ofLp 0) (w.ofLp 0)
    rw [htent_y, ht_w, NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hlip
    have hcoord : |(huberProp26Section y).ofLp 0 - w.ofLp 0| ≤ dist (huberProp26Section y) w := by
      rw [dist_eq_norm]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (huberProp26Section y - w) 0)
    exact hlip.trans hcoord
  rw [hdist_yz]
  exact mul_le_mul_of_nonneg_left hinf_ge (Real.sqrt_nonneg _)

/-- Exact coordinate-maximum profile `sectionMaxCoord huberProp26Section z = 2 * z₀` on
`huberProp26Dom`. -/
theorem sectionMaxCoord_huberProp26Section (z : huberProp26Dom) :
    sectionMaxCoord huberProp26Section z = 2 * z.1.ofLp 0 := by
  rw [sectionMaxCoord_apply]
  refine le_antisymm ?_ ?_
  · rw [maxCoord_le_iff]
    intro i
    fin_cases i
    · change z.1.ofLp 0 ≤ 2 * z.1.ofLp 0
      linarith [z.2.1.1]
    · exact le_rfl
  · simpa [huberProp26Section_def] using ofLp_le_maxCoord (huberProp26Section z) 1

/-- Counterexample to `Proposition 2.6(2)` (`\label{equation29.3giugno}`, `main.tex` lines
305–310) when Legendre coercivity is omitted (`(9)` and `(10)` alone): for `L = huberLag`,
`huberProp26Section` is intrinsically `√5`-Lipschitz on the compact set `huberProp26Dom`, yet
at `x₁ = (1, 0)` we have `u_β(x₁, t) ≤ 1 < 2 = g(x₁)` for every `0 < β < 1` and `t > 0`, refuting
both `u_β(x₁, t) → g(x₁)` as `t → 0⁺` and `|u_β(x₁, t) - g(x₁)| ≤ c * t ^ β`. -/
theorem erratum_prop2_6_two_huberLag {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let x₁ : huberProp26Dom := huberProp26Homeo ⟨1, by norm_num⟩
    (∀ t > 0, intrinsicHopfLax isSectionOf_huberProp26Section continuous_huberProp26Quotient
        huberLag β t x₁ ≤ 1) ∧
      sectionMaxCoord huberProp26Section x₁ = 2 ∧
      ¬ Tendsto (fun t : ℝ ↦ intrinsicHopfLax isSectionOf_huberProp26Section
          continuous_huberProp26Quotient huberLag β t x₁)
        (𝓝[>] (0 : ℝ)) (𝓝 (sectionMaxCoord huberProp26Section x₁)) ∧
      ¬ ∃ c : ℝ, ∀ t > 0, |intrinsicHopfLax isSectionOf_huberProp26Section
          continuous_huberProp26Quotient huberLag β t x₁ -
          sectionMaxCoord huberProp26Section x₁| ≤ c * t ^ β := by
  intro x₁
  let z₀ : huberProp26Dom := huberProp26Homeo ⟨0, by norm_num⟩
  have hx₁_g : sectionMaxCoord huberProp26Section x₁ = 2 := by
    rw [sectionMaxCoord_huberProp26Section]
    simp [x₁, huberProp26Homeo_val_ofLp]
  have hz₀_g : sectionMaxCoord huberProp26Section z₀ = 0 := by
    rw [sectionMaxCoord_huberProp26Section]
    simp [z₀, huberProp26Homeo_val_ofLp]
  let w0 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 2)
  have hw0_mem : w0 ∈ huberProp26Quotient ⁻¹' {z₀} := by
    rw [mem_preimage, mem_singleton_iff, huberProp26Quotient_def]
    have h0 : w0.ofLp 0 = 0 := by simp [w0]
    rw [h0, tentInterval_of_mem_Icc 0 1 zero_le_one (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
  have hinf_le : Metric.infDist (huberProp26Section x₁) (huberProp26Quotient ⁻¹' {z₀}) ≤ 1 := by
    refine (Metric.infDist_le_dist_of_mem hw0_mem).trans_eq ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x₁, huberProp26Homeo_val_ofLp, huberProp26Section_def, w0]
  have hfib_le : ∀ {r : ℝ}, 0 < r →
      fiberHopfLax isSectionOf_huberProp26Section continuous_huberProp26Quotient
        huberLag r x₁ ≤ 1 := by
    intro r hr
    have h1 := fiberHopfLax_le isSectionOf_huberProp26Section continuous_huberProp26Quotient
      continuous_huberProp26Section bddBelow_range_huberLag hr.le x₁ z₀
    have h2 : r * huberLag (r⁻¹ • (huberProp26Section x₁ - closestFiberPoint
        isSectionOf_huberProp26Section continuous_huberProp26Quotient
        (huberProp26Section x₁) z₀)) ≤ 1 := by
      have hsub := mul_le_mul_of_nonneg_left (huberLag_le_norm (r⁻¹ • (huberProp26Section x₁ -
        closestFiberPoint isSectionOf_huberProp26Section continuous_huberProp26Quotient
          (huberProp26Section x₁) z₀))) hr.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        norm_sub_closestFiberPoint, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hsub
      exact hsub.trans hinf_le
    linarith
  have hu_le : ∀ t > 0, intrinsicHopfLax isSectionOf_huberProp26Section
      continuous_huberProp26Quotient huberLag β t x₁ ≤ 1 := by
    intro t ht
    have hint_u := integrable_fiberHopfLax_comp_inverseStableSubordinator
      isSectionOf_huberProp26Section continuous_huberProp26Quotient continuous_huberProp26Section
      continuous_huberLag bddBelow_range_huberLag hβ0 hβ1 ht x₁
    have h1 : (∫ _, (1 : ℝ) ∂(stableSubPathLaw (2 * β))) = 1 := by
      simp [measureReal_def]
    rw [intrinsicHopfLax_def, ← h1]
    refine integral_mono_ae hint_u (integrable_const _) ?_
    filter_upwards [ae_pos_inverseStableSubordinator hβ0 hβ1 ht] with ω hω
    exact hfib_le hω
  refine ⟨hu_le, hx₁_g, ?_, ?_⟩
  · intro htend
    have hle := le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ hu_le t ht)
    linarith
  · rintro ⟨c, hc⟩
    have htend0 : Tendsto (fun t : ℝ ↦ c * t ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ β) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ β)) :=
        ((continuous_id.rpow_const fun _ ↦ Or.inr hβ0.le).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow hβ0.ne'] at h0
      simpa using tendsto_const_nhds.mul h0
    obtain ⟨t, ht_lt, ht_pos⟩ := ((htend0.eventually (Iio_mem_nhds one_pos)).and
      self_mem_nhdsWithin).exists
    have hc_t := hc t (mem_Ioi.mp ht_pos)
    have hu_t := hu_le t (mem_Ioi.mp ht_pos)
    have hlow : 1 ≤ |intrinsicHopfLax isSectionOf_huberProp26Section
        continuous_huberProp26Quotient huberLag β t x₁ -
        sectionMaxCoord huberProp26Section x₁| := by
      rw [hx₁_g]
      linarith [neg_abs_le (intrinsicHopfLax isSectionOf_huberProp26Section
        continuous_huberProp26Quotient huberLag β t x₁ - 2)]
    linarith

end Prop2_6TwoErratum

/-! ### Part 3: `Lemma 2.4` counterexamples for `huberLag` with `1 ≤ E_t` and `1 ≤ K` -/

section Lemma2_4GeneralErratum

private theorem errata_inverseStableSubordinator_mono_ae {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hst : s ≤ t) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      inverseStableSubordinator s ω ≤ inverseStableSubordinator t ω := by
  filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1] with ω hω_top
  have hne : {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hω_top.eventually_gt_atTop t)
    refine ⟨max M 1, by positivity, ?_⟩
    have hmono : (subordinatorEval (M : ℝ≥0) ω : ℝ) ≤
        (subordinatorEval (Real.toNNReal (max (M : ℝ) 1)) ω : ℝ) := by
      refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
      rw [Real.le_toNNReal_iff_coe_le (by positivity)]
      exact le_max_left _ _
    exact lt_of_lt_of_le (hM M le_rfl) hmono
  exact inverseStableSubordinator_mono_of_nonempty hst hne

/-- Pathwise counterexample to `Lemma 2.4` (`\label{Lemma2.4}`, `main.tex` lines 413–419) for
`(9)`–`(10)` Lagrangians when `2`-homogeneity is missing, even under `1 ≤ r₁ < r₂` and `1 ≤ K`:
on `euclideanCube 1 0 1` (`K = 1`) with `L = huberLag`, `x = 1`, `y = 0`, `r₁ = 1`, and
`r₂ = 101 / 100`, the dynamic programming inequality fails (`√199 / 100 < 50 / 101`). -/
theorem erratum_lemma2_4_pathwise_huberLag :
    let hab : (0 : ℝ) ≤ 1 := zero_le_one
    let hsec := isSectionOf_val_tentCube 1 0 1 hab
    let hπ := continuous_tentCube 1 0 1 hab
    let x := cube1Pt 1 ⟨zero_le_one, le_rfl⟩
    let y := cube1Pt 0 ⟨le_rfl, zero_le_one⟩
    let K := intrinsicSectionBound (tentCube 1 0 1 hab) Subtype.val
    (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < 101 / 100 ∧ 1 ≤ K ∧
      (Real.sqrt 2 * K) * (((101 / 100 : ℝ) - 1) *
          Real.sqrt (huberLag (((101 / 100 : ℝ) - 1)⁻¹ • (x.1 - y.1)))) +
        fiberHopfLax hsec hπ huberLag 1 y <
      fiberHopfLax hsec hπ huberLag (101 / 100) x := by
  intro hab hsec hπ x y K
  have hK : K = 1 := by simp [K]
  have hy_eq : fiberHopfLax hsec hπ huberLag 1 y = 0 := by
    rw [fiberHopfLax_huberLag_tentCube_eq_quadraticLag hab one_pos (by norm_num)]
    rw [fiberHopfLax_tentCube_one_zero_one_eq one_pos ⟨le_rfl, zero_le_one⟩]
    norm_num
  have hx_eq : fiberHopfLax hsec hπ huberLag (101 / 100) x = 50 / 101 := by
    rw [fiberHopfLax_huberLag_tentCube_eq_quadraticLag hab (by norm_num) (by norm_num)]
    rw [fiberHopfLax_tentCube_one_zero_one_eq (by norm_num) ⟨zero_le_one, le_rfl⟩]
    norm_num
  have hx0 : (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 :=
    cube1Pt_val_ofLp 1 ⟨zero_le_one, le_rfl⟩ 0
  have hy0 : (y : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 :=
    cube1Pt_val_ofLp 0 ⟨le_rfl, zero_le_one⟩ 0
  have hnorm_xy : ‖(x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    have hsub :
        |(x : EuclideanSpace ℝ (Fin 1)).ofLp 0 - (y : EuclideanSpace ℝ (Fin 1)).ofLp 0| = 1 := by
      rw [hx0, hy0]; norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact hsub
  have hnorm_sc : ‖((101 / 100 : ℝ) - 1)⁻¹ • (x.1 - y.1)‖ = 100 := by
    rw [norm_smul, Real.norm_eq_abs, hnorm_xy, mul_one]
    norm_num
  have hhub : huberLag (((101 / 100 : ℝ) - 1)⁻¹ • (x.1 - y.1)) = 199 / 2 := by
    rw [huberLag_def, hnorm_sc, ite_eq_right (by norm_num)]
    norm_num
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrhs_lt : (Real.sqrt 2 * K) * (((101 / 100 : ℝ) - 1) *
      Real.sqrt (huberLag (((101 / 100 : ℝ) - 1)⁻¹ • (x.1 - y.1)))) < 50 / 101 := by
    rw [hK, hhub]
    have heq : (Real.sqrt 2 * 1) * (((101 / 100 : ℝ) - 1) * Real.sqrt (199 / 2)) =
        Real.sqrt 199 / 100 := by
      have hsq : Real.sqrt 2 * Real.sqrt (199 / 2) = Real.sqrt 199 := by
        rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * (199 / 2) = 199 by norm_num]
      calc
        (Real.sqrt 2 * 1) * (((101 / 100 : ℝ) - 1) * Real.sqrt (199 / 2)) =
            (1 / 100 : ℝ) * (Real.sqrt 2 * Real.sqrt (199 / 2)) := by ring
        _ = Real.sqrt 199 / 100 := by rw [hsq]; ring
    have hlt15 : Real.sqrt 199 < 15 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [heq]
    linarith
  refine ⟨le_rfl, by norm_num, by rw [hK], ?_⟩
  rw [hy_eq, hx_eq, add_zero]
  exact hrhs_lt

/-- Expectation counterexample to `Lemma 2.4` (`\label{Lemma2.4}`, `main.tex` line 416) for
`(9)`–`(10)` Lagrangians even under `1 ≤ shiftedInverseSubordinator` everywhere and `1 ≤ K`:
on `euclideanCube 1 0 1` (`K = 1`) with `L = huberLag`, `x = 1`, `y = 0`, for every `0 < β < 1`
there exists `t > 0` such that for all `s ∈ Ioo 0 t`,
`E[(√2 * K) * (E_t^shift - E_s^shift) * √(huberLag ((E_t^shift - E_s^shift)⁻¹ • (f x - f y)))] +
  u_β^shift(y, s) < u_β^shift(x, t)`. -/
theorem erratum_lemma2_4_expectation_huberLag {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let hab : (0 : ℝ) ≤ 1 := zero_le_one
    let hsec := isSectionOf_val_tentCube 1 0 1 hab
    let hπ := continuous_tentCube 1 0 1 hab
    let x := cube1Pt 1 ⟨zero_le_one, le_rfl⟩
    let y := cube1Pt 0 ⟨le_rfl, zero_le_one⟩
    let K := intrinsicSectionBound (tentCube 1 0 1 hab) Subtype.val
    1 ≤ K ∧ ∃ t > 0, ∀ s ∈ Ioo (0 : ℝ) t,
      ∫ ω, (Real.sqrt 2 * K) * ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) *
          Real.sqrt (huberLag ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ •
            (x.1 - y.1)))) ∂(stableSubPathLaw (2 * β)) +
        shiftedIntrinsicHopfLax hsec hπ huberLag β s y <
      shiftedIntrinsicHopfLax hsec hπ huberLag β t x := by
  intro hab hsec hπ x y K
  have hK : K = 1 := by simp [K]
  have hf : Continuous (Subtype.val : euclideanCube 1 0 1 → EuclideanSpace ℝ (Fin 1)) :=
    continuous_subtype_val
  have hC1_pos : 0 < inverseStableMomentConst 1 β :=
    inverseStableMomentConst_pos zero_le_one hβ0.le
  have hC12_pos : 0 < inverseStableMomentConst (1 / 2) β :=
    inverseStableMomentConst_pos (by norm_num) (by linarith)
  let t₁ : ℝ := (1 / (4 * inverseStableMomentConst 1 β)) ^ (1 / β)
  let t₂ : ℝ := (1 / (16 * Real.sqrt 2 * inverseStableMomentConst (1 / 2) β)) ^ (2 / β)
  let t : ℝ := min t₁ t₂
  have ht₁_pos : 0 < t₁ := Real.rpow_pos_of_pos (by positivity) _
  have ht₂_pos : 0 < t₂ := Real.rpow_pos_of_pos (by positivity) _
  have ht_pos : 0 < t := lt_min ht₁_pos ht₂_pos
  have ht_pow1 : 2 * inverseStableMomentConst 1 β * t ^ β ≤ 1 := by
    have hle : t ^ β ≤ t₁ ^ β := Real.rpow_le_rpow ht_pos.le (min_le_left _ _) hβ0.le
    have hpow : t₁ ^ β = 1 / (4 * inverseStableMomentConst 1 β) := by
      dsimp only [t₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
    have h1 : 2 * inverseStableMomentConst 1 β * t ^ β ≤
        2 * inverseStableMomentConst 1 β * (1 / (4 * inverseStableMomentConst 1 β)) := by
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : 2 * inverseStableMomentConst 1 β * (1 / (4 * inverseStableMomentConst 1 β)) =
        1 / 2 := by field_simp [hC1_pos.ne']; norm_num
    linarith
  have ht_pow12 :
      Real.sqrt 2 * (inverseStableMomentConst (1 / 2) β * t ^ ((1 / 2 : ℝ) * β)) ≤ 1 / 16 := by
    have hle : t ^ ((1 / 2 : ℝ) * β) ≤ t₂ ^ ((1 / 2 : ℝ) * β) :=
      Real.rpow_le_rpow ht_pos.le (min_le_right _ _) (by positivity)
    have hpow : t₂ ^ ((1 / 2 : ℝ) * β) =
        1 / (16 * Real.sqrt 2 * inverseStableMomentConst (1 / 2) β) := by
      dsimp only [t₂]
      rw [← Real.rpow_mul (by positivity), show (2 / β) * ((1 / 2 : ℝ) * β) = 1 by
        field_simp [hβ0.ne'], Real.rpow_one]
    have h1 : Real.sqrt 2 * (inverseStableMomentConst (1 / 2) β * t ^ ((1 / 2 : ℝ) * β)) ≤
        Real.sqrt 2 * (inverseStableMomentConst (1 / 2) β *
          (1 / (16 * Real.sqrt 2 * inverseStableMomentConst (1 / 2) β))) := by
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hC12_pos.le)
        (Real.sqrt_nonneg _)
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 : Real.sqrt 2 * (inverseStableMomentConst (1 / 2) β *
        (1 / (16 * Real.sqrt 2 * inverseStableMomentConst (1 / 2) β))) = 1 / 16 := by
      field_simp [hsq2, hC12_pos.ne']
    exact h1.trans_eq h2
  refine ⟨by rw [hK], t, ht_pos, fun s hs ↦ ?_⟩
  have hus : shiftedIntrinsicHopfLax hsec hπ huberLag β s y = 0 := by
    rw [shiftedIntrinsicHopfLax_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
    change fiberHopfLax hsec hπ huberLag (shiftedInverseSubordinator s ω) y = 0
    have h1 : 1 ≤ shiftedInverseSubordinator s ω := one_le_shiftedInverseSubordinator s ω
    have hpos : 0 < shiftedInverseSubordinator s ω := lt_of_lt_of_le zero_lt_one h1
    rw [fiberHopfLax_huberLag_tentCube_eq_quadraticLag hab hpos (by linarith)]
    rw [fiberHopfLax_tentCube_one_zero_one_eq hpos ⟨le_rfl, zero_le_one⟩]
    simp [hpos.not_ge]
  have hut : (1 / 8 : ℝ) ≤ shiftedIntrinsicHopfLax hsec hπ huberLag β t x := by
    rw [shiftedIntrinsicHopfLax_eq_integral_density hsec hπ hf continuous_huberLag
      bddBelow_range_huberLag hβ0 hβ1 ht_pos]
    have hint_oi := integrableOn_fiberHopfLax_one_add_mul_inverseStableDensity hsec hπ hf
      continuous_huberLag bddBelow_range_huberLag hβ0 hβ1 ht_pos x
    have hint_ioc : IntegrableOn (fun r : ℝ ↦
        fiberHopfLax hsec hπ huberLag (1 + r) x * inverseStableDensity β r t)
        (Ioc 0 1) volume :=
      hint_oi.mono_set Ioc_subset_Ioi_self
    have hhalf := half_le_setIntegral_Ioc_inverseStableDensity hβ0 hβ1 ht_pos one_pos ht_pow1
    have hker_nn : ∀ {r : ℝ}, 0 < r → 0 ≤ fiberHopfLax hsec hπ huberLag (1 + r) x := by
      intro r hr
      rw [fiberHopfLax_huberLag_tentCube_eq_quadraticLag hab (by linarith) (by linarith),
        fiberHopfLax_tentCube_one_zero_one_eq (by linarith) ⟨zero_le_one, le_rfl⟩,
        ite_eq_right (by linarith)]
      positivity
    have hker_ge : ∀ {r : ℝ}, r ∈ Ioc (0 : ℝ) 1 →
        (1 / 4 : ℝ) ≤ fiberHopfLax hsec hπ huberLag (1 + r) x := by
      intro r hr
      rw [fiberHopfLax_huberLag_tentCube_eq_quadraticLag hab (by linarith [hr.1])
        (by linarith [hr.1]), fiberHopfLax_tentCube_one_zero_one_eq (by linarith [hr.1])
        ⟨zero_le_one, le_rfl⟩, ite_eq_right (by linarith [hr.1]), one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity [hr.1]) (by linarith [hr.2])
    calc
      (1 / 8 : ℝ) = (1 / 4 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (1 / 4 : ℝ) * ∫ r in Ioc (0 : ℝ) 1, inverseStableDensity β r t :=
          mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = ∫ r in Ioc (0 : ℝ) 1, (1 / 4 : ℝ) * inverseStableDensity β r t :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ r in Ioc (0 : ℝ) 1,
            fiberHopfLax hsec hπ huberLag (1 + r) x * inverseStableDensity β r t := by
          refine setIntegral_mono_on
            ((integrableOn_inverseStableDensity hβ0 hβ1 ht_pos).mono_set Ioc_subset_Ioi_self
              |>.const_mul _)
            hint_ioc measurableSet_Ioc fun r hr ↦ ?_
          exact mul_le_mul_of_nonneg_right (hker_ge hr) (inverseStableDensity_nonneg hβ0 r t)
      _ ≤ ∫ r in Ioi (0 : ℝ),
            fiberHopfLax hsec hπ huberLag (1 + r) x * inverseStableDensity β r t := by
          refine setIntegral_mono_set hint_oi ?_ Ioc_subset_Ioi_self.eventuallySubset
          exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
            mul_nonneg (hker_nn (mem_Ioi.mp hr)) (inverseStableDensity_nonneg hβ0 r t)
  have hx0 : (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 :=
    cube1Pt_val_ofLp 1 ⟨zero_le_one, le_rfl⟩ 0
  have hy0 : (y : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 :=
    cube1Pt_val_ofLp 0 ⟨le_rfl, zero_le_one⟩ 0
  have hnorm_xy : ‖(x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    have hsub :
        |(x : EuclideanSpace ℝ (Fin 1)).ofLp 0 - (y : EuclideanSpace ℝ (Fin 1)).ofLp 0| = 1 := by
      rw [hx0, hy0]; norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact hsub
  have hint_sqrt_E : Integrable (fun ω : ℚ → ℝ ↦
      (inverseStableSubordinator t ω) ^ (1 / 2 : ℝ)) (stableSubPathLaw (2 * β)) := by
    have hm : Measurable (fun ω : ℚ → ℝ ↦ (inverseStableSubordinator t ω) ^ (1 / 2 : ℝ)) :=
      (measurable_inverseStableSubordinator t).pow_const (1 / 2 : ℝ)
    have hdom : Integrable (fun ω : ℚ → ℝ ↦ 1 + inverseStableSubordinator t ω)
        (stableSubPathLaw (2 * β)) :=
      (integrable_const _).add (integrable_inverseStableSubordinator hβ0 hβ1 ht_pos)
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hnn := inverseStableSubordinator_nonneg t ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), ← Real.sqrt_eq_rpow]
    rcases le_total (inverseStableSubordinator t ω) 1 with h1 | h1
    · exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩).trans (by linarith)
    · have hsq : Real.sqrt (inverseStableSubordinator t ω) ≤ inverseStableSubordinator t ω :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      linarith
  have hmeas_rhs : Measurable (fun ω : ℚ → ℝ ↦ (Real.sqrt 2 * K) *
      ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) *
        Real.sqrt (huberLag ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ •
          (x.1 - y.1))))) := by
    have hm_diff : Measurable (fun ω : ℚ → ℝ ↦
        shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) := by
      simp only [shiftedInverseSubordinator_def]
      exact (measurable_const.add (measurable_inverseStableSubordinator t)).sub
        (measurable_const.add (measurable_inverseStableSubordinator s))
    have hm_smul : Measurable (fun ω : ℚ → ℝ ↦
        (shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ • (x.1 - y.1)) :=
      (continuous_smul.measurable.comp ((hm_diff.inv).prodMk measurable_const))
    exact measurable_const.mul (hm_diff.mul
      (Real.continuous_sqrt.measurable.comp (continuous_huberLag.measurable.comp hm_smul)))
  have hbd_ae : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      0 ≤ (Real.sqrt 2 * K) * ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) *
        Real.sqrt (huberLag ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ •
          (x.1 - y.1)))) ∧
      (Real.sqrt 2 * K) * ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) *
        Real.sqrt (huberLag ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ •
          (x.1 - y.1)))) ≤
        Real.sqrt 2 * (inverseStableSubordinator t ω) ^ (1 / 2 : ℝ) := by
    filter_upwards [errata_inverseStableSubordinator_mono_ae hβ0 hβ1 hs.2.le] with ω hEst
    have hdiff_eq : shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω =
        inverseStableSubordinator t ω - inverseStableSubordinator s ω := by
      rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]; ring
    have hΔ_nn : 0 ≤ shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω := by
      linarith
    have hΔ_le : shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω ≤
        inverseStableSubordinator t ω := by
      rw [hdiff_eq]
      linarith [inverseStableSubordinator_nonneg s ω]
    have hK_nn : 0 ≤ Real.sqrt 2 * K := by rw [hK]; positivity
    refine ⟨mul_nonneg hK_nn (mul_nonneg hΔ_nn (Real.sqrt_nonneg _)), ?_⟩
    rw [hK, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rcases eq_or_lt_of_le hΔ_nn with h0 | hpos
    · rw [← h0, zero_mul]
      exact Real.rpow_nonneg (inverseStableSubordinator_nonneg t ω) _
    · have hsqrt_le : Real.sqrt (huberLag
          ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ • (x.1 - y.1))) ≤
          Real.sqrt (shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ := by
        refine Real.sqrt_le_sqrt ?_
        refine (huberLag_le_norm _).trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hnorm_xy, mul_one]
      calc
        (shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) *
            Real.sqrt (huberLag
              ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ •
                (x.1 - y.1))) ≤
            (shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) *
              Real.sqrt (shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ :=
          mul_le_mul_of_nonneg_left hsqrt_le hpos.le
        _ = Real.sqrt (shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) := by
          rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
        _ ≤ Real.sqrt (inverseStableSubordinator t ω) := Real.sqrt_le_sqrt hΔ_le
        _ = (inverseStableSubordinator t ω) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hint_rhs : Integrable (fun ω : ℚ → ℝ ↦ (Real.sqrt 2 * K) *
      ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) *
        Real.sqrt (huberLag ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ •
          (x.1 - y.1))))) (stableSubPathLaw (2 * β)) := by
    refine (hint_sqrt_E.const_mul (Real.sqrt 2)).mono' hmeas_rhs.aestronglyMeasurable ?_
    filter_upwards [hbd_ae] with ω ⟨hnn, hup⟩
    rw [Real.norm_of_nonneg hnn]
    exact hup
  have hrhs_le : ∫ ω, (Real.sqrt 2 * K) *
      ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω) *
        Real.sqrt (huberLag ((shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω)⁻¹ •
          (x.1 - y.1)))) ∂(stableSubPathLaw (2 * β)) ≤ 1 / 16 := by
    calc
      _ ≤ ∫ ω, Real.sqrt 2 * (inverseStableSubordinator t ω) ^ (1 / 2 : ℝ)
          ∂(stableSubPathLaw (2 * β)) :=
        integral_mono_ae hint_rhs (hint_sqrt_E.const_mul _) (hbd_ae.mono fun _ h ↦ h.2)
      _ = Real.sqrt 2 * ∫ ω, (inverseStableSubordinator t ω) ^ (1 / 2 : ℝ)
          ∂(stableSubPathLaw (2 * β)) := integral_const_mul _ _
      _ = Real.sqrt 2 * (inverseStableMomentConst (1 / 2) β * t ^ ((1 / 2 : ℝ) * β)) := by
          rw [expectation_rpow_inverseStableSubordinator hβ0 hβ1 ht_pos (by norm_num)]
      _ ≤ 1 / 16 := ht_pow12
  rw [hus, add_zero]
  linarith

end Lemma2_4GeneralErratum

/-! ### Part 4: `Theorem 3.2` counterexample for `huberLag` with `1 ≤ E_t^shift` and `1 ≤ K` -/

section Theorem3_2GeneralErratum

private theorem hasDerivAt_shifted_inv_stableSubDensity {β τ₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hτ₀ : 0 < τ₀) :
    DifferentiableAt ℝ (fun s : ℝ ↦
      ∫ u in Ioi (0 : ℝ), (1 + s ^ β * u ^ (-β))⁻¹ * stableSubDensity (2 * β) 1 u) τ₀ := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  let F : ℝ → ℝ → ℝ := fun s u ↦ (1 + s ^ β * u ^ (-β))⁻¹ * stableSubDensity (2 * β) 1 u
  let F' : ℝ → ℝ → ℝ := fun s u ↦
    -((1 + s ^ β * u ^ (-β)) ^ (-2 : ℝ)) * (β * s ^ (β - 1) * u ^ (-β)) *
      stableSubDensity (2 * β) 1 u
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hT : Ioo (τ₀ / 2) (2 * τ₀) ∈ 𝓝 τ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ s : ℝ, Measurable (F s) := fun s ↦
    ((measurable_const.add (measurable_const.mul (measurable_id.pow_const (-β)))).inv).mul
      (measurable_stableSubDensity (2 * β) 1)
  have hF'_meas : Measurable (F' τ₀) :=
    (((measurable_const.add (measurable_const.mul
      (measurable_id.pow_const (-β)))).pow_const (-2 : ℝ)).neg.mul
      (measurable_const.mul (measurable_id.pow_const (-β)))).mul
      (measurable_stableSubDensity (2 * β) 1)
  have hF_int : Integrable (F τ₀) μ := by
    refine (integrableOn_stableSubDensity (2 * β) 1).mono' (hF_meas τ₀).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hpos : 0 < 1 + τ₀ ^ β * u ^ (-β) := by
      have hu_pos : 0 < u := mem_Ioi.mp hu
      positivity [Real.rpow_pos_of_pos hτ₀ β, Real.rpow_pos_of_pos hu_pos (-β)]
    have hinv_le : |(1 + τ₀ ^ β * u ^ (-β))⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hpos), inv_le_one_iff₀]
      right
      linarith [mul_nonneg (Real.rpow_nonneg hτ₀.le β)
        (Real.rpow_nonneg (mem_Ioi.mp hu).le (-β))]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stableSubDensity_nonneg (2 * β) 1 u)]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg (2 * β) 1 u) hinv_le
  let B : ℝ → ℝ := fun u ↦ (β * (τ₀ / 2) ^ (β - 1)) * (u ^ (-β) * stableSubDensity (2 * β) 1 u)
  have hB_int : Integrable B μ :=
    (integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hβ0).const_mul _
  have hbound : ∀ᵐ u ∂μ, ∀ s ∈ Ioo (τ₀ / 2) (2 * τ₀), ‖F' s u‖ ≤ B u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hs_pos : 0 < s := lt_trans (by positivity) hs.1
    have hden_ge : 1 ≤ 1 + s ^ β * u ^ (-β) := by
      linarith [mul_nonneg (Real.rpow_nonneg hs_pos.le β) (Real.rpow_nonneg hu_pos.le (-β))]
    have hinv2_le : |(1 + s ^ β * u ^ (-β)) ^ (-2 : ℝ)| ≤ 1 := by
      have hpos : 0 < (1 + s ^ β * u ^ (-β)) ^ (-2 : ℝ) :=
        Real.rpow_pos_of_pos (by linarith) (-2)
      rw [abs_of_pos hpos, Real.rpow_neg (by linarith), inv_le_one_iff₀]
      right
      exact Real.one_le_rpow hden_ge (by norm_num)
    have hpow_le : s ^ (β - 1) ≤ (τ₀ / 2) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hs.1.le (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (stableSubDensity_nonneg (2 * β) 1 u),
      abs_of_nonneg (mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg hs_pos.le _))
        (Real.rpow_nonneg hu_pos.le _))]
    calc
      |(1 + s ^ β * u ^ (-β)) ^ (-2 : ℝ)| * (β * s ^ (β - 1) * u ^ (-β)) *
          stableSubDensity (2 * β) 1 u ≤
          1 * (β * (τ₀ / 2) ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hinv2_le ?_ (by positivity) zero_le_one)
          (stableSubDensity_nonneg (2 * β) 1 u)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hβ0.le)
          (Real.rpow_nonneg hu_pos.le _)
      _ = B u := by dsimp [B]; ring
  have hdiff : ∀ᵐ u ∂μ, ∀ s ∈ Ioo (τ₀ / 2) (2 * τ₀), HasDerivAt (F · u) (F' s u) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hs_pos : 0 < s := lt_trans (by positivity) hs.1
    have hden_pos : 0 < 1 + s ^ β * u ^ (-β) := by
      positivity [Real.rpow_pos_of_pos hs_pos β, Real.rpow_pos_of_pos (mem_Ioi.mp hu) (-β)]
    have hd_den : HasDerivAt (fun w : ℝ ↦ 1 + w ^ β * u ^ (-β))
        (β * s ^ (β - 1) * u ^ (-β)) s :=
      (((Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).mul_const
        (u ^ (-β))).const_add 1).congr_deriv (by ring)
    have hd_inv : HasDerivAt (fun w : ℝ ↦ (1 + w ^ β * u ^ (-β))⁻¹)
        (-(β * s ^ (β - 1) * u ^ (-β)) / (1 + s ^ β * u ^ (-β)) ^ 2) s :=
      hd_den.inv hden_pos.ne'
    have hderiv_eq : -(β * s ^ (β - 1) * u ^ (-β)) / (1 + s ^ β * u ^ (-β)) ^ 2 =
        -((1 + s ^ β * u ^ (-β)) ^ (-2 : ℝ)) * (β * s ^ (β - 1) * u ^ (-β)) := by
      have heq2 : (1 + s ^ β * u ^ (-β)) ^ (-2 : ℝ) =
          ((1 + s ^ β * u ^ (-β)) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hden_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [heq2, div_eq_mul_inv]; ring
    exact (hd_inv.congr_deriv hderiv_eq).mul_const (stableSubDensity (2 * β) 1 u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hT
    (Eventually.of_forall fun s ↦ (hF_meas s).aestronglyMeasurable) hF_int
    hF'_meas.aestronglyMeasurable hbound hB_int hdiff).2.differentiableAt

/-- Counterexample to `Theorem 3.2` (`\label{Teorema3.2}`, `main.tex` lines 401–409) for general
`(9)`–`(10)` Lagrangians when `2`-homogeneity is missing, even with `1 ≤ shiftedInverseSubordinator`
everywhere and `1 ≤ K`: on `euclideanCube 1 1000 1001` (`K = 1 ≥ 1`) with `L = huberLag`, at the
interior point `x = q = 1000 + 1 / 2`, for every `0 < β < 1` there exist `t > 0` and
`D : EuclideanSpace ℝ (Fin 1)` such that `u_β^shift` has genuine spatial Fréchet gradient `D`,
is differentiable in time everywhere on `(0, ∞)`, is antitone on `(0, ∞)`, has
`RiemannLiouvilleIntegrable` time derivative, and yet
`∂^β_{(0,t]} u_β^shift(x, t) + (⟪D, q⟫ - (√2 * K) * √(huberLag (f q))) > 0`. -/
theorem erratum_theorem3_2_huberLag_shifted {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let a : ℝ := 1000
    let b : ℝ := 1001
    let hab : a ≤ b := by norm_num
    let hsec := isSectionOf_val_tentCube 1 a b hab
    let hπ := continuous_tentCube 1 a b hab
    let x := cube1IntervalPt a b (1000 + 1 / 2) (by norm_num)
    let K := intrinsicSectionBound (tentCube 1 a b hab) Subtype.val
    1 ≤ K ∧ ∃ t > 0, ∃ D : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
        shiftedIntrinsicHopfLax hsec hπ huberLag β t (cubeClamp 1 a b hab v))
        (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 1)) ∧
      AntitoneOn (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ huberLag β s x) (Ioi 0) ∧
      (∀ τ > 0, DifferentiableAt ℝ (fun s : ℝ ↦
        shiftedIntrinsicHopfLax hsec hπ huberLag β s x) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun s : ℝ ↦
        shiftedIntrinsicHopfLax hsec hπ huberLag β s x) t ∧
      0 < caputoDeriv β 0 (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ huberLag β s x) t +
        (⟪D, (x : EuclideanSpace ℝ (Fin 1))⟫ -
          (Real.sqrt 2 * K) * Real.sqrt (huberLag (x : EuclideanSpace ℝ (Fin 1)))) := by
  intro a b hab hsec hπ x K
  have hf : Continuous (Subtype.val : euclideanCube 1 a b → EuclideanSpace ℝ (Fin 1)) :=
    continuous_subtype_val
  have hK : K = 1 := by
    dsimp only [K]; rw [intrinsicSectionBound_tentCube_one]; norm_num [a, b]
  have hC_pos : 0 < inverseStableMomentConst 1 β :=
    inverseStableMomentConst_pos zero_le_one hβ0.le
  let t : ℝ := (1 / (4 * inverseStableMomentConst 1 β)) ^ (1 / β)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht_pow : 2 * inverseStableMomentConst 1 β * t ^ β ≤ 1 := by
    have hpow : t ^ β = 1 / (4 * inverseStableMomentConst 1 β) := by
      dsimp only [t]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
    rw [mul_assoc, hpow]
    have hval : inverseStableMomentConst 1 β * (1 / (4 * inverseStableMomentConst 1 β)) =
        1 / 4 := by field_simp [hC_pos.ne']
    rw [hval]; norm_num
  have hhalf := half_le_setIntegral_Ioc_inverseStableDensity hβ0 hβ1 ht_pos one_pos ht_pow
  have hident_fun :
      (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ huberLag β s x) =
        fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x := by
    ext s
    rw [shiftedIntrinsicHopfLax_def, shiftedIntrinsicHopfLax_def]
    congr 1
    ext ω
    have h1 := one_le_shiftedInverseSubordinator s ω
    exact fiberHopfLax_huberLag_tentCube_eq_quadraticLag hab
      (lt_of_lt_of_le zero_lt_one h1) (by linarith [a, b]) x
  let I₀ : ℝ := ∫ r in Ioi (0 : ℝ), (1 + r)⁻¹ * inverseStableDensity β r t
  have hint_I0 : IntegrableOn (fun r : ℝ ↦ (1 + r)⁻¹ * inverseStableDensity β r t)
      (Ioi 0) volume := by
    refine (integrableOn_inverseStableDensity hβ0 hβ1 ht_pos).mono' ?_ ?_
    · exact (((measurable_const.add measurable_id).inv).mul
        (measurable_inverseStableDensity β t)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : 1 ≤ 1 + r := by linarith [mem_Ioi.mp hr]
      have hdn := inverseStableDensity_nonneg hβ0 r t
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) hdn)]
      exact mul_le_of_le_one_left hdn (inv_le_one_of_one_le₀ hr1)
  have hI0_ge : (1 / 4 : ℝ) ≤ I₀ := by
    have hnn : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ (1 + r)⁻¹ * inverseStableDensity β r t :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (inv_nonneg.mpr (by linarith [mem_Ioi.mp hr]))
          (inverseStableDensity_nonneg hβ0 r t)
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) 1, inverseStableDensity β r t :=
          mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = ∫ r in Ioc (0 : ℝ) 1, (1 / 2 : ℝ) * inverseStableDensity β r t :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ r in Ioc (0 : ℝ) 1, (1 + r)⁻¹ * inverseStableDensity β r t := by
          refine setIntegral_mono_on
            ((integrableOn_inverseStableDensity hβ0 hβ1 ht_pos).mono_set Ioc_subset_Ioi_self
              |>.const_mul _)
            (hint_I0.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr ↦ ?_
          have hinv : (1 / 2 : ℝ) ≤ (1 + r)⁻¹ := by
            rw [one_div, inv_le_inv₀ zero_lt_two (by linarith [hr.1])]; linarith [hr.2]
          exact mul_le_mul_of_nonneg_right hinv (inverseStableDensity_nonneg hβ0 r t)
      _ ≤ I₀ := setIntegral_mono_set hint_I0 hnn Ioc_subset_Ioi_self.eventuallySubset
  have hformula_pt : ∀ (y : ℝ) (hy : y ∈ Icc a b),
      shiftedIntrinsicHopfLax hsec hπ huberLag β t (cube1IntervalPt a b y hy) =
        1000 + ((y - 1000) ^ 2 / 2) * I₀ := by
    intro y hy
    rw [shiftedIntrinsicHopfLax_eq_integral_density hsec hπ hf continuous_huberLag
      bddBelow_range_huberLag hβ0 hβ1 ht_pos]
    have hcongr : ∫ r in Ioi (0 : ℝ),
        fiberHopfLax hsec hπ huberLag (1 + r) (cube1IntervalPt a b y hy) *
          inverseStableDensity β r t =
        ∫ r in Ioi (0 : ℝ),
          (1000 * inverseStableDensity β r t +
            ((y - 1000) ^ 2 / 2) * ((1 + r)⁻¹ * inverseStableDensity β r t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_pos : 0 < r := mem_Ioi.mp hr
      rw [fiberHopfLax_huberLag_tentCube_eq_quadraticLag hab (by linarith) (by linarith [a, b]),
        fiberHopfLax_tentCube_interval_eq hab (by linarith) hy,
        ite_eq_right (not_le.mpr (by linarith [hy.2] : y - a < 1 + r))]
      dsimp only [a]
      field_simp [show (1 + r) ≠ 0 by linarith]
    rw [hcongr, integral_add ((integrableOn_inverseStableDensity hβ0 hβ1 ht_pos).const_mul _)
      (hint_I0.const_mul _), integral_const_mul, integral_const_mul,
      setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht_pos]
    dsimp only [I₀]; ring
  let d0 : ℝ := (1 / 2 : ℝ) * I₀
  let D : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ d0
  have hFDeriv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
      shiftedIntrinsicHopfLax hsec hπ huberLag β t (cubeClamp 1 a b hab v))
      (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 1)) := by
    let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      { toFun := fun v ↦ v.ofLp 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
    have heval0 : ∀ v : EuclideanSpace ℝ (Fin 1), eval0 v = v.ofLp 0 := fun _ ↦ rfl
    have hx0 : eval0 (x : EuclideanSpace ℝ (Fin 1)) = 1000 + 1 / 2 := by
      rw [heval0, cube1IntervalPt_val_ofLp]
    have hd_y : HasDerivAt (fun y : ℝ ↦ 1000 + ((y - 1000) ^ 2 / 2) * I₀) d0
        (1000 + 1 / 2) := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - 1000) 1 (1000 + 1 / 2) :=
        (hasDerivAt_id' _).sub_const 1000
      have h2 := ((h1.pow 2).div_const 2).mul_const I₀ |>.const_add 1000
      refine h2.congr_deriv ?_
      dsimp only [d0]; ring
    have hcomp := (hx0 ▸ hd_y).comp_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1)) eval0.hasFDerivAt
    have hlin : d0 • eval0 = (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
      ext v
      rw [smul_apply, smul_eq_mul, heval0, innerSL_apply_apply, PiLp.inner_apply]
      simp [D, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hlin] at hcomp
    have hmem_int : (x : EuclideanSpace ℝ (Fin 1)) ∈ interior (euclideanCube 1 a b) :=
      mem_interior_euclideanCube_one (by norm_num [a, b])
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hmem_int] with v hv
    have hv_icc : v.ofLp 0 ∈ Icc a b := hv 0
    have hpt : cubeClamp 1 a b hab v = cube1IntervalPt a b (v.ofLp 0) hv_icc := by
      apply Subtype.ext
      rw [cubeClamp_of_mem hab hv]
      ext j
      rw [Fin.eq_zero j, cube1IntervalPt_val_ofLp]
    dsimp only [Function.comp_def]
    rw [hpt, hformula_pt (v.ofLp 0) hv_icc, heval0]
  have hanti : AntitoneOn (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ huberLag β s x) (Ioi 0) := by
    rw [hident_fun]
    exact shiftedIntrinsicHopfLax_antitoneOn hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag (quadraticLag_antitone_time hsec hπ) hβ0 hβ1 x
  have htime_diff : ∀ τ > 0, DifferentiableAt ℝ (fun s : ℝ ↦
      shiftedIntrinsicHopfLax hsec hπ huberLag β s x) τ := by
    intro τ hτ
    have heq_s : (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ huberLag β s x) =ᶠ[𝓝 τ]
        fun s : ℝ ↦ 1000 + (1 / 8 : ℝ) *
          ∫ u in Ioi (0 : ℝ), (1 + s ^ β * u ^ (-β))⁻¹ * stableSubDensity (2 * β) 1 u := by
      filter_upwards [Ioi_mem_nhds hτ] with s hs
      have hs_pos : 0 < s := mem_Ioi.mp hs
      rw [congrFun hident_fun s, shiftedIntrinsicHopfLax_eq_integral_stableSubDensity hsec hπ hf
        continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 hs_pos]
      have hcongr : ∫ u in Ioi (0 : ℝ),
          fiberHopfLax hsec hπ quadraticLag (1 + s ^ β * u ^ (-β)) x *
            stableSubDensity (2 * β) 1 u =
          ∫ u in Ioi (0 : ℝ),
            (1000 * stableSubDensity (2 * β) 1 u +
              (1 / 8 : ℝ) * ((1 + s ^ β * u ^ (-β))⁻¹ * stableSubDensity (2 * β) 1 u)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hr_pos : 0 < s ^ β * u ^ (-β) :=
          mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _)
        rw [fiberHopfLax_tentCube_interval_eq hab (by linarith) (by norm_num [a, b]),
          ite_eq_right (not_le.mpr (by dsimp only [a]; linarith))]
        dsimp only [a]
        field_simp [show (1 + s ^ β * u ^ (-β)) ≠ 0 by linarith]
        ring
      have hint_u : IntegrableOn (fun u : ℝ ↦
          (1 + s ^ β * u ^ (-β))⁻¹ * stableSubDensity (2 * β) 1 u) (Ioi 0) volume := by
        refine (integrableOn_stableSubDensity (2 * β) 1).mono' ?_ ?_
        · exact (((measurable_const.add (measurable_const.mul
            (measurable_id.pow_const (-β)))).inv).mul
            (measurable_stableSubDensity (2 * β) 1)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hpos : 0 < 1 + s ^ β * u ^ (-β) := by
            positivity [Real.rpow_pos_of_pos hs_pos β,
              Real.rpow_pos_of_pos (mem_Ioi.mp hu) (-β)]
          have hden1 : 1 ≤ 1 + s ^ β * u ^ (-β) := by
            linarith [mul_nonneg (Real.rpow_nonneg hs_pos.le β)
              (Real.rpow_nonneg (mem_Ioi.mp hu).le (-β))]
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le)
            (stableSubDensity_nonneg (2 * β) 1 u))]
          exact mul_le_of_le_one_left (stableSubDensity_nonneg (2 * β) 1 u)
            (inv_le_one_of_one_le₀ hden1)
      rw [hcongr, integral_add ((integrableOn_stableSubDensity (2 * β) 1).const_mul _)
        (hint_u.const_mul _), integral_const_mul, integral_const_mul,
        setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) one_pos, mul_one]
    exact (((hasDerivAt_shifted_inv_stableSubDensity hβ0 hβ1 hτ).const_mul (1 / 8 : ℝ)).const_add
      1000).congr_of_eventuallyEq heq_s
  have hrl : RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun s : ℝ ↦
      shiftedIntrinsicHopfLax hsec hπ huberLag β s x) t := by
    rw [hident_fun]
    exact riemannLiouvilleIntegrable_deriv_shiftedIntrinsicHopfLax_quadraticLag
      hsec hπ hf hβ0 hβ1 ht_pos x
  have hosc_le : sectionOsc (Subtype.val : euclideanCube 1 a b → EuclideanSpace ℝ (Fin 1)) ≤ 1 := by
    have : Nonempty (euclideanCube 1 a b × euclideanCube 1 a b) := ⟨(x, x)⟩
    rw [sectionOsc_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    dsimp only
    rw [sectionMaxCoord_apply, sectionMaxCoord_apply, maxCoord_fin_one, maxCoord_fin_one]
    linarith [(p.2 0).2, (q.2 0).1, a, b]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hGβ1 : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ0.ne'
  have hCβ_eq : inverseStableMomentConst 1 β * β * Real.Gamma β = 1 := by
    rw [inverseStableMomentConst_def, one_mul, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
      hGβ1]
    field_simp [hβ0.ne', hGβ.ne']
  have hcap_ge : -(1 : ℝ) ≤
      caputoDeriv β 0 (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ huberLag β s x) t := by
    have hint_rpow : RiemannLiouvilleIntegrable (1 - β) 0 (fun τ : ℝ ↦ τ ^ (β - 1)) t := by
      rw [riemannLiouvilleIntegrable_iff]
      have hval : (∫ τ in Ioo (0 : ℝ) t,
          ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) = Real.Gamma β := by
        have hrl_val := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β
          (by linarith : -1 < β - 1) ht_pos
        rw [riemannLiouvilleIntegral_def] at hrl_val
        simpa [show 1 - β + (β - 1) + 1 = 1 by ring, show 1 - β + (β - 1) = 0 by ring] using
          hrl_val
      have hne : (∫ τ in Ioo (0 : ℝ) t,
          ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) ≠ 0 := by
        rw [hval]; exact hGβ.ne'
      by_contra hnot
      exact hne (integral_undef hnot)
    have hneg_lo :
        riemannLiouvilleIntegral (1 - β) 0 (-(1 / Real.Gamma β) • fun τ : ℝ ↦ τ ^ (β - 1)) t =
          -1 := by
      rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul]
      have hrl_val := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β
        (by linarith : -1 < β - 1) ht_pos
      simp only [sub_zero, show 1 - β + (β - 1) = 0 by ring, show β - 1 + 1 = β by ring,
        zero_add, Real.rpow_zero, Real.Gamma_one, div_one, mul_one] at hrl_val
      rw [hrl_val]
      field_simp [hGβ.ne']
    rw [caputoDeriv_def, ← hneg_lo]
    rw [hident_fun] at hrl ⊢
    refine riemannLiouvilleIntegral_mono_on h1β (hint_rpow.smul _) hrl fun τ hτ ↦ ?_
    have hle := abs_deriv_shiftedIntrinsicHopfLax_quadraticLag_le hsec hπ hf hβ0 hβ1 hτ.1 x
    have hcoef_le : sectionOsc (Subtype.val : euclideanCube 1 a b → EuclideanSpace ℝ (Fin 1)) *
        inverseStableMomentConst 1 β * β ≤ 1 / Real.Gamma β := by
      have h1 : sectionOsc (Subtype.val : euclideanCube 1 a b → EuclideanSpace ℝ (Fin 1)) *
          (inverseStableMomentConst 1 β * β) ≤ 1 * (inverseStableMomentConst 1 β * β) :=
        mul_le_mul_of_nonneg_right hosc_le (mul_nonneg hC_pos.le hβ0.le)
      have h2 : inverseStableMomentConst 1 β * β = 1 / Real.Gamma β := by
        rw [eq_div_iff hGβ.ne']; exact hCβ_eq
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hτ.1.le (β - 1))
    have hlo_b := (abs_le.mp hle).1
    dsimp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linarith
  have hinner : ⟪D, (x : EuclideanSpace ℝ (Fin 1))⟫ = d0 * (1000 + 1 / 2) := by
    rw [PiLp.inner_apply]
    simp [D, x, cube1IntervalPt_val_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
  have hd0_ge : 1 / 8 ≤ d0 := by dsimp [d0]; linarith
  have hinner_ge : 125 ≤ ⟪D, (x : EuclideanSpace ℝ (Fin 1))⟫ := by
    rw [hinner]; nlinarith
  have hhub_x : huberLag (x : EuclideanSpace ℝ (Fin 1)) = 1000 := by
    have hnorm_x : ‖(x : EuclideanSpace ℝ (Fin 1))‖ = 1000 + 1 / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, cube1IntervalPt_val_ofLp,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by norm_num)]
    rw [huberLag_def, hnorm_x, ite_eq_right (by norm_num)]
    norm_num
  have hham_lt : (Real.sqrt 2 * K) * Real.sqrt (huberLag (x : EuclideanSpace ℝ (Fin 1))) < 45 := by
    rw [hK, hhub_x, mul_one, ← Real.sqrt_mul zero_le_two, Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by rw [hK], t, ht_pos, D, hFDeriv, hanti, htime_diff, hrl, ?_⟩
  linarith

end Theorem3_2GeneralErratum

end Papers.arxiv_2501_05804
