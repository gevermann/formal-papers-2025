module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.EssentialNumericalRange.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Holomorphic Rigidity of Scalar Compressions

Formalization of the holomorphic-compression discussion (`\label{analy}`, Section 5) of Vladimir
Müller and Yuri Tomilov, *On regularity of compressions and diagonals of operator functions*
(`arXiv:2512.15467`, `continuous_parameter22.tex`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».remark_analy_l2_counterexample`: on the infinite-dimensional separable
  Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`, constructs a bounded operator `A` with `0` in the interior
  of `A.essentialNumericalRange` together with holomorphic maps `u : ℂ → lp (fun _ : ℕ ↦ ℂ) 2` and
  `d : ℂ → ℂ` mapping the open unit disk `Metric.ball 0 1` into `interior A.essentialNumericalRange`
  and satisfying `⟪u z, A (u z)⟫_ℂ = d z`, while `d z = z ^ 2 / 2` is non-affine on
  `Metric.ball 0 1` and `2 * (⟪u z, A (deriv u z)⟫_ℂ).re ≠ deriv d z` at `z = Complex.I / 2`.
- `Papers.«arxiv-2512.15467».holomorphic_unit_inner_const`: repaired rigidity theorem showing that
  if `u : ℂ → H` is complex-differentiable on a preconnected open set `Ω ⊆ ℂ` and satisfies the
  unit-norm condition `‖u z‖ = 1` on `Ω`, then both `u` and `d z = ⟪u z, A (u z)⟫_ℂ` are constant
  on `Ω`.
- `Papers.«arxiv-2512.15467».holomorphic_unit_inner_const_ball`: specialization of
  `holomorphic_unit_inner_const` to the open unit disk `Metric.ball (0 : ℂ) 1`.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 5 (`\label{analy}`, `lines 1491–1501`): `remark_analy_l2_counterexample`,
    `holomorphic_unit_inner_const`, `holomorphic_unit_inner_const_ball`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace Papers.arxiv_2512_15467

section AnalyticRemark

private lemma ball_half_subset_essentialNumericalRange_quadCycleL2 :
    Metric.ball (0 : ℂ) (1 / 2) ⊆ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
  have hconv := ContinuousLinearMap.convex_essentialNumericalRange ContinuousLinearMap.quadCycleL2
  have hmem : ∀ r : ℕ, ContinuousLinearMap.quadWeight r ∈
      ContinuousLinearMap.quadCycleL2.essentialNumericalRange := fun r ↦ by
    let u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 (4 * k + r) (1 : ℂ)
    have horth : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]
      intro i j
      split_ifs with hij
      · subst hij
        simp [u, inner_self_eq_norm_sq_to_K, lp.norm_single]
      · have hne : 4 * i + r ≠ 4 * j + r := by omega
        simp [u, lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne]
    refine ContinuousLinearMap.mem_essentialNumericalRange_iff.mpr ⟨u, horth, ?_⟩
    have hval : ∀ k, ⟪u k, ContinuousLinearMap.quadCycleL2 (u k)⟫_ℂ =
        ContinuousLinearMap.quadWeight r := fun k ↦ by
      simp only [u, lp.inner_single_left, ContinuousLinearMap.quadCycleL2_apply_coord,
        lp.single_apply_self, mul_one]
      rw [RCLike.inner_apply, map_one, mul_one, ContinuousLinearMap.quadWeight_def,
        ContinuousLinearMap.quadWeight_def, show (4 * k + r) % 4 = r % 4 by omega]
    simp_rw [hval]
    exact tendsto_const_nhds
  have h1 : (1 : ℂ) ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    simpa [ContinuousLinearMap.quadWeight_def] using hmem 0
  have hm1 : (-1 : ℂ) ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    simpa [ContinuousLinearMap.quadWeight_def] using hmem 1
  have hI : Complex.I ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    simpa [ContinuousLinearMap.quadWeight_def] using hmem 2
  have hmI : -Complex.I ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    simpa [ContinuousLinearMap.quadWeight_def] using hmem 3
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hre : |z.re| < 1 / 2 := (Complex.abs_re_le_norm z).trans_lt hz
  have him : |z.im| < 1 / 2 := (Complex.abs_im_le_norm z).trans_lt hz
  have hpt1 : (2 * z.re : ℂ) ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    convert hconv h1 hm1 (show 0 ≤ (1 + 2 * z.re) / 2 by linarith [(abs_lt.mp hre).1])
      (show 0 ≤ (1 - 2 * z.re) / 2 by linarith [(abs_lt.mp hre).2]) (by ring) using 1
    simp only [Complex.real_smul]; push_cast; ring
  have hpt2 : ((2 * z.im : ℝ) : ℂ) * Complex.I ∈
      ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    convert hconv hI hmI (show 0 ≤ (1 + 2 * z.im) / 2 by linarith [(abs_lt.mp him).1])
      (show 0 ≤ (1 - 2 * z.im) / 2 by linarith [(abs_lt.mp him).2]) (by ring) using 1
    simp only [Complex.real_smul]; push_cast; ring
  convert hconv hpt1 hpt2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) using 1
  apply Complex.ext <;> simp [Complex.real_smul]

/-- Counterexample on the infinite-dimensional separable Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`:
without the unit-norm hypothesis `‖u z‖ = 1`, there exist a bounded operator `A` and holomorphic
functions `u : ℂ → lp (fun _ : ℕ ↦ ℂ) 2` and `d : ℂ → ℂ` such that `d` maps the open unit disk
`Metric.ball 0 1` into `interior A.essentialNumericalRange` and `⟪u z, A (u z)⟫_ℂ = d z` for all
`z`, while `d(z) = z^2 / 2` is not affine on `Metric.ball 0 1` and
`2 * (⟪u z, A (deriv u z)⟫_ℂ).re ≠ deriv d z` at `z = Complex.I / 2 ∈ Metric.ball 0 1`. -/
theorem remark_analy_l2_counterexample :
    ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (u : ℂ → lp (fun _ : ℕ ↦ ℂ) 2) (d : ℂ → ℂ),
      Differentiable ℂ u ∧ Differentiable ℂ d ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, d z ∈ interior A.essentialNumericalRange) ∧
      (∀ z, ⟪u z, A (u z)⟫_ℂ = d z) ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1,
        ((2 * (⟪u z, A (deriv u z)⟫_ℂ).re : ℝ) : ℂ) ≠ deriv d z) ∧
      ¬ ∃ a b : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, d z = a * z + b := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  let K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    -InnerProductSpace.rankOne ℂ e₀ e₀ + InnerProductSpace.rankOne ℂ e₁ e₁ +
      InnerProductSpace.rankOne ℂ e₀ e₁
  let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    ContinuousLinearMap.quadCycleL2 + K
  have hrankOne_comp : ∀ x y : lp (fun _ : ℕ ↦ ℂ) 2,
      IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := fun x y ↦ by
    let L : ℂ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) x
    have hL : IsCompactOperator L := isCompactOperator_of_locallyCompactSpace_rng L
    have heq : InnerProductSpace.rankOne ℂ x y = L.comp (innerSL ℂ y) := by
      ext z; simp [L, InnerProductSpace.rankOne_apply]
    rw [heq]
    exact hL.comp_clm (innerSL ℂ y)
  have hK_comp : IsCompactOperator K :=
    ((hrankOne_comp e₀ e₀).neg.add (hrankOne_comp e₁ e₁)).add (hrankOne_comp e₀ e₁)
  have hWe : A.essentialNumericalRange = ContinuousLinearMap.quadCycleL2.essentialNumericalRange :=
    ContinuousLinearMap.essentialNumericalRange_add_of_isCompactOperator _ hK_comp
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single]
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := by
    simp [e₀, e₁, lp.inner_single_left, lp.single_apply]
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := by
    simp [e₀, e₁, lp.inner_single_left, lp.single_apply]
  have hqe0 : ContinuousLinearMap.quadCycleL2 e₀ = e₀ := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [e₀, ContinuousLinearMap.quadWeight_def]
    · simp [e₀, lp.single_apply, hn]
  have hqe1 : ContinuousLinearMap.quadCycleL2 e₁ = -e₁ := by
    ext n
    by_cases hn : n = 1
    · subst hn; simp [e₁, ContinuousLinearMap.quadWeight_def]
    · simp [e₁, lp.single_apply, hn]
  have hAe0 : A e₀ = 0 := by
    simp [A, K, hqe0, InnerProductSpace.rankOne_apply, he0_norm, he10]
  have hAe1 : A e₁ = e₀ := by
    simp [A, K, hqe1, InnerProductSpace.rankOne_apply, he1_norm, he01]
  let d : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z ^ 2
  let u : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 := fun z ↦ e₀ + d z • e₁
  have hd_diff : Differentiable ℂ d := (differentiable_id.pow 2).const_mul (1 / 2 : ℂ)
  have hu_diff : Differentiable ℂ u := (differentiable_const e₀).add (hd_diff.smul_const e₁)
  have hd_int : ∀ z ∈ Metric.ball (0 : ℂ) 1, d z ∈ interior A.essentialNumericalRange := by
    intro z hz
    rw [hWe]
    refine interior_maximal ball_half_subset_essentialNumericalRange_quadCycleL2
      Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hdn : ‖d z‖ = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by simp [d]
    linarith
  have hquad : ∀ z, ⟪u z, A (u z)⟫_ℂ = d z := by
    intro z
    simp [u, map_add, map_smul, hAe0, hAe1, inner_add_left, inner_smul_left, inner_smul_right,
      he0_norm, he10]
  have hd_has : ∀ z, HasDerivAt d z z := fun z ↦ by
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * w ^ 2)
        ((1 / 2 : ℂ) * ((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ)
    convert hpow using 1
    ring
  have hderiv_d : ∀ z, deriv d z = z := fun z ↦ (hd_has z).deriv
  have hderiv_u : ∀ z, deriv u z = z • e₁ := fun z ↦ by
    have hu_has : HasDerivAt u (0 + z • e₁) z :=
      (hasDerivAt_const z e₀).add ((hd_has z).smul_const e₁)
    simpa using hu_has.deriv
  have hderiv_fail : ∃ z ∈ Metric.ball (0 : ℂ) 1,
      ((2 * (⟪u z, A (deriv u z)⟫_ℂ).re : ℝ) : ℂ) ≠ deriv d z := by
    refine ⟨Complex.I / 2, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      simp [Complex.norm_I]
      norm_num
    · rw [hderiv_u (Complex.I / 2), hderiv_d (Complex.I / 2), map_smul, hAe1]
      have hin : ⟪u (Complex.I / 2), (Complex.I / 2) • e₀⟫_ℂ = Complex.I / 2 := by
        simp [u, inner_add_left, inner_smul_left, inner_smul_right, he0_norm, he10]
      rw [hin]
      intro hEq
      have him := congrArg Complex.im hEq
      simp at him
  have hnot_aff : ¬ ∃ a b : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, d z = a * z + b := by
    rintro ⟨a, b, hab⟩
    have h0 : d 0 = a * 0 + b := hab 0 (by simp)
    have hp : d (1 / 2) = a * (1 / 2) + b := hab (1 / 2) (by norm_num [Metric.mem_ball])
    have hm : d (-1 / 2) = a * (-1 / 2) + b := hab (-1 / 2) (by norm_num [Metric.mem_ball])
    have hb : b = 0 := by
      dsimp [d] at h0
      linear_combination -h0
    have hsum : d (1 / 2) + d (-1 / 2) = 2 * b := by linear_combination hp + hm
    rw [hb, mul_zero] at hsum
    dsimp [d] at hsum
    norm_num at hsum
  exact ⟨A, u, d, hu_diff, hd_diff, hd_int, hquad, hderiv_fail, hnot_aff⟩

/-- Holomorphic rigidity for unit-norm maps: if `u : ℂ → H` is complex-differentiable on an open
preconnected set `Ω ⊆ ℂ` and satisfies `‖u z‖ = 1` on `Ω`, then both `u` and
`d z = ⟪u z, A (u z)⟫_ℂ` are constant on `Ω`. -/
theorem holomorphic_unit_inner_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (A : H →L[ℂ] H)
    {u : ℂ → H} {d : ℂ → ℂ} (hu : DifferentiableOn ℂ u Ω) (hunit : ∀ z ∈ Ω, ‖u z‖ = 1)
    (hd : ∀ z ∈ Ω, ⟪u z, A (u z)⟫_ℂ = d z) :
    (∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) ∧ (∀ z ∈ Ω, ∀ w ∈ Ω, d z = d w) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  let f : ℂ → ℂ := fun z ↦ ⟪u z₀, u z⟫_ℂ
  have hf_diff : DifferentiableOn ℂ f Ω :=
    (innerSL ℂ (u z₀)).differentiable.comp_differentiableOn hu
  have hf_max : IsMaxOn (norm ∘ f) Ω z₀ := by
    intro z hz
    simp only [Function.comp_apply, f]
    calc ‖⟪u z₀, u z⟫_ℂ‖ ≤ ‖u z₀‖ * ‖u z‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hunit z₀ hz₀, hunit z hz, mul_one]
      _ = ‖⟪u z₀, u z₀⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, hunit z₀ hz₀, RCLike.ofReal_one, one_pow, norm_one]
  have hf_eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hΩ hf_diff hz₀ hf_max
  have hu_const : ∀ z ∈ Ω, u z = u z₀ := by
    intro z hz
    have hinner1 : ⟪u z₀, u z⟫_ℂ = 1 := by
      have heq := hf_eq hz
      simp only [Function.const_apply, f] at heq
      rw [heq, inner_self_eq_norm_sq_to_K, hunit z₀ hz₀]
      norm_num
    have hdiff_inner : ⟪u z - u z₀, u z - u z₀⟫_ℂ = 0 := by
      have hconj : ⟪u z, u z₀⟫_ℂ = 1 := by
        rw [← inner_conj_symm, hinner1, map_one]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hunit z hz, hunit z₀ hz₀, hinner1, hconj]
      norm_num
    rw [inner_self_eq_norm_sq_to_K, sq_eq_zero_iff, RCLike.ofReal_eq_zero, norm_eq_zero,
      sub_eq_zero] at hdiff_inner
    exact hdiff_inner
  refine ⟨fun z hz w hw ↦ (hu_const z hz).trans (hu_const w hw).symm,
    fun z hz w hw ↦ ?_⟩
  rw [← hd z hz, ← hd w hw, hu_const z hz, hu_const w hw]

/-- Unit-disk specialization of `holomorphic_unit_inner_const`: if `u : ℂ → H` is holomorphic on
the open unit disk `Metric.ball (0 : ℂ) 1` and takes unit-norm values there, then `u` and
`d z = ⟪u z, A (u z)⟫_ℂ` are constant on `Metric.ball (0 : ℂ) 1`. -/
theorem holomorphic_unit_inner_const_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {u : ℂ → H} {d : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) 1))
    (hunit : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖u z‖ = 1)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ⟪u z, A (u z)⟫_ℂ = d z) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, u z = u w) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, d z = d w) :=
  holomorphic_unit_inner_const Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected A hu
    hunit hd

end AnalyticRemark

end Papers.arxiv_2512_15467
