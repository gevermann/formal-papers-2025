module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Papers.arxiv_2501_15315.SchwarzInterior
public import TauCeti.Analysis.PDE.GreenFunction.HalfSpace

import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# Vertical Hölder Regularity, Modulus Lifting, and Shifted Poisson Witness on the Upper Half-Space

This module formalizes the vertical-to-global Hölder regularity theory for bounded harmonic
functions on the Euclidean upper half-space `upperHalfSpace n`, the modulus-to-signed Hölder
lifting lemmas via the intermediate value theorem, the implication from vertical modulus Hölder
continuity to global interior Hölder continuity, and an explicit non-constant shifted Poisson
kernel witness inhabiting all hypotheses simultaneously:

1. **One-sided vertical Hölder regularity**: if a bounded harmonic function `U` on `ℝⁿ₊` (`n ≥ 1`)
   satisfies `|U(x', xₙ) - U(x', yₙ)| ≤ C yₙ^α` for all `x' ∈ ℝⁿ⁻¹` and `0 < xₙ < yₙ` with
   `α ∈ (0, 1)`, then:
   * `|∂_{xₙ} U(x', xₙ)| ≤ 13 Kₙ C xₙ^(α - 1) ≤ 13 (n + 2)^(1/2) C xₙ^(α - 1)`,
   * `‖∇U(x', xₙ)‖ ≤ (52 (n + 2) / (1 - α)) C xₙ^(α - 1)`,
   * `U ∈ Λ^α(ℝⁿ₊)` with `|U(x) - U(y)| ≤ (208 (n + 2) / (α (1 - α))) C ‖x - y‖^α` on `ℝⁿ₊` (and
     on `closure(ℝⁿ₊)` whenever `U` is continuous on `closure(ℝⁿ₊)`).
2. **Modulus-to-signed Hölder lifting and vertical modulus regularity**:
   * On the boundary hyperplane `ℝⁿ⁻¹`, `||U(x', 0)| - |U(y', 0)|| ≤ C₂ ‖x' - y'‖^α` together with
     continuity lifts to `|U(x', 0) - U(y', 0)| ≤ 2 C₂ ‖x' - y'‖^α`.
   * Along vertical half-lines, `||U(x', xₙ)| - |U(x', 0)|| ≤ C₃ xₙ^α` together with continuity on
     `closure(ℝⁿ₊)` lifts to `|U(x', xₙ) - U(x', yₙ)| ≤ 4 C₃ yₙ^α` for `0 < xₙ < yₙ`, implying
     global `α`-Hölder continuity of `U` on `ℝⁿ₊`.
3. **Shifted half-space Poisson kernel witness**: `shiftedPoissonWitness n` (`x ↦ P(x + eₙ, 0)`)
   is a non-constant bounded harmonic function on `ℝⁿ₊` (`n ≥ 2`), smooth across `closure(ℝⁿ₊)`,
   with strictly positive finite `α`-Hölder seminorm and satisfying all interior, boundary, and
   vertical signed and modulus Hölder hypotheses simultaneously.

## Main declarations

* `Papers.arxiv_2501_15315.abs_vertical_deriv_le_harmonicSchwarzConst_of_vertical_holder`,
  `Papers.arxiv_2501_15315.abs_vertical_deriv_le_of_vertical_holder`: vertical partial
  derivative bounds
  from a one-sided vertical Hölder condition.
* `Papers.arxiv_2501_15315.norm_gradient_le_of_vertical_holder`,
  `Papers.arxiv_2501_15315.memHolderClass_of_vertical_holder`,
  `Papers.arxiv_2501_15315.abs_sub_le_of_vertical_holder`,
  `Papers.arxiv_2501_15315.abs_sub_le_closure_of_vertical_holder`,
  `Papers.arxiv_2501_15315.holder_estimates_of_vertical_holder`: full gradient, Hölder class
  membership,
  interior and closure Hölder bounds, and combined four-part regularity statement.
* `Papers.arxiv_2501_15315.abs_boundary_sub_le_two_mul_of_abs_sub`,
  `Papers.arxiv_2501_15315.abs_vertical_sub_le_four_mul_of_abs_sub`: boundary and vertical
  modulus-to-signed Hölder lifting lemmas.
* `Papers.arxiv_2501_15315.abs_sub_le_of_vertical_modulus_holder`,
  `Papers.arxiv_2501_15315.holder_upperHalfSpace_of_vertical_modulus_holder`: quantitative and
  existential
  global `α`-Hölder bounds from vertical modulus Hölder continuity.
* `Papers.arxiv_2501_15315.shiftedPoissonWitness`,
  `Papers.arxiv_2501_15315.shiftedPoissonWitness_ne_on_upperHalfSpace`,
  `Papers.arxiv_2501_15315.harmonicOnNhd_shiftedPoissonWitness`,
  `Papers.arxiv_2501_15315.continuousOn_shiftedPoissonWitness_closure`,
  `Papers.arxiv_2501_15315.isBounded_shiftedPoissonWitness_upperHalfSpace`,
  `Papers.arxiv_2501_15315.exists_holder_bounds_shiftedPoissonWitness`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm1_shiftedPoissonWitness_pos`,
  `Papers.arxiv_2501_15315.joint_nonvacuity_shiftedPoissonWitness`: non-degenerate intended-domain
  harmonic witness and joint non-vacuity verification.

## Source correspondence

* Abstract of `arXiv:2501.15315v1`: global `α`-Hölder regularity on `ℝⁿ₊` from vertical modulus
  Hölder growth `||U|(x', xₙ) - |U|(x', 0)| ≤ C xₙ^α`.
* Section 1 & Section 2 of `arXiv:2501.15315v1`: `\label{TH.MAIN.2}` (vertical derivative, full
  gradient, and global Hölder estimates from a one-sided vertical Hölder condition) and the
  modulus-lifting steps in the proof of `\label{TH.MAIN.4}`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_15315

/-! ### One-sided vertical Hölder condition implies derivative, gradient, and Hölder bounds -/

private theorem nonneg_of_vertical_holder {n : ℕ} {α C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α) :
    0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hvert 0 1 2 zero_lt_one one_lt_two))
    (Real.rpow_pos_of_pos two_pos α)

private theorem bddAbove_regularized_vertical_deriv {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n)) :
    BddAbove ((fun z : EuclideanSpace ℝ (Fin n) ↦
      lastCoord z / (lastCoord z + δ) ^ α *
        |fderiv ℝ U z (lastBasisVec n)|) '' upperHalfSpace n) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  set M : ℝ := max R 0
  have hM0 : 0 ≤ M := le_max_right R 0
  have hM_bdd : ∀ y ∈ upperHalfSpace n, |U y| ≤ M := fun y hy ↦
    (by simpa [mem_closedBall_zero_iff] using hR ⟨y, hy, rfl⟩ : |U y| ≤ R).trans (le_max_left R 0)
  have hK0 : 0 ≤ harmonicSchwarzConst n := zero_le_one.trans (one_le_harmonicSchwarzConst hn)
  refine ⟨harmonicSchwarzConst n * M / δ ^ α, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  set t : ℝ := lastCoord z
  have ht : 0 < t := mem_upperHalfSpace_iff.mp hz
  have hball_sub : ball z t ⊆ upperHalfSpace n := fun y hy ↦ by
    have hle := abs_lastCoord_le_norm (y - z)
    rw [lastCoord_sub] at hle
    have hcoord := hle.trans_lt (by simpa [dist_eq_norm] using hy)
    exact mem_upperHalfSpace_iff.mpr (by linarith [(abs_lt.mp hcoord).1])
  have hgrad := norm_gradient_le_of_harmonicOnNhd_ball hn ht (hU.mono hball_sub)
    fun y hy ↦ hM_bdd y (hball_sub hy)
  have hw_le : |fderiv ℝ U z (lastBasisVec n)| ≤ harmonicSchwarzConst n / t * M := by
    rw [← inner_gradient_left]
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa [norm_lastBasisVec hn] using hgrad)
  have htδ_pos : 0 < (t + δ) ^ α := Real.rpow_pos_of_pos (by linarith) α
  calc
    t / (t + δ) ^ α * |fderiv ℝ U z (lastBasisVec n)|
      ≤ t / (t + δ) ^ α * (harmonicSchwarzConst n / t * M) :=
        mul_le_mul_of_nonneg_left hw_le (div_nonneg ht.le htδ_pos.le)
    _ = harmonicSchwarzConst n * M / (t + δ) ^ α := by field_simp [ht.ne']
    _ ≤ harmonicSchwarzConst n * M / δ ^ α :=
        div_le_div_of_nonneg_left (mul_nonneg hK0 hM0) (Real.rpow_pos_of_pos hδ α)
          (Real.rpow_le_rpow hδ.le (by linarith) hα.1.le)

private theorem rpow_add_div_le_of_le {r₁ u xn δ α : ℝ}
    (hr₁ : 0 < r₁) (hru : r₁ ≤ u) (hrxn : r₁ ≤ xn) (hδ : 0 < δ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (u + δ) ^ α / u ≤ (xn + δ) ^ α / r₁ := by
  have hu : 0 < u := hr₁.trans_le hru
  set q : ℝ := r₁ / u
  have hq_pos : 0 < q := div_pos hr₁ hu
  have hq_rpow : q ≤ q ^ α := by
    conv_lhs => rw [← Real.rpow_one q]
    exact Real.rpow_le_rpow_of_exponent_ge hq_pos ((div_le_one hu).mpr hru) hα1
  have hlin : q * (u + δ) ≤ xn + δ := by
    nlinarith [div_mul_cancel₀ r₁ hu.ne', (div_le_one hu).mpr hru]
  have hprod : q * (u + δ) ^ α ≤ (xn + δ) ^ α :=
    (mul_le_mul_of_nonneg_right hq_rpow (Real.rpow_nonneg (by positivity) α)).trans
      ((Real.mul_rpow hq_pos.le (by positivity)).symm.le.trans
        (Real.rpow_le_rpow (by positivity) hlin hα0.le))
  rw [div_le_div_iff₀ hu hr₁, show (u + δ) ^ α * r₁ = u * (q * (u + δ) ^ α) by
    dsimp [q]; field_simp [hu.ne'], mul_comm ((xn + δ) ^ α) u]
  exact mul_le_mul_of_nonneg_left hprod hu.le

private theorem second_order_vertical_taylor_bound {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U (upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {a xn B₂ : ℝ}
    (ha : 0 < a) (hax : a < xn)
    (hsec : ∀ t ∈ Icc a xn,
      |fderiv ℝ (fun z ↦ fderiv ℝ U z (lastBasisVec n))
        (halfSpacePoint x' t) (lastBasisVec n)| ≤ B₂) :
    (xn - a) * |fderiv ℝ U (halfSpacePoint x' xn) (lastBasisVec n)| ≤
      |U (halfSpacePoint x' a) - U (halfSpacePoint x' xn)| +
        B₂ * ((xn - a) ^ 2 / 2) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ U z (lastBasisVec n)
  have hw : HarmonicOnNhd w (upperHalfSpace n) := hU.fderiv_apply (lastBasisVec n)
  let g : ℝ → ℝ := fun s ↦ U (halfSpacePoint x' s)
  let g₁ : ℝ → ℝ := fun s ↦ w (halfSpacePoint x' s)
  let g₂ : ℝ → ℝ := fun s ↦ fderiv ℝ w (halfSpacePoint x' s) (lastBasisVec n)
  let H : ℝ → ℝ := fun t ↦ g t + (t - a) * (g₁ xn - g₁ t)
  have hderiv_H : ∀ t ∈ uIcc a xn, HasDerivAt H (g₁ xn - (t - a) * g₂ t) t := by
    intro t ht
    rw [uIcc_of_le hax.le] at ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hz_mem : halfSpacePoint x' t ∈ upperHalfSpace n :=
      (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr ht_pos
    have hdU : DifferentiableAt ℝ U (halfSpacePoint x' t) :=
      (hU _ hz_mem).1.differentiableAt (by norm_num)
    have hdw : DifferentiableAt ℝ w (halfSpacePoint x' t) :=
      (hw _ hz_mem).1.differentiableAt (by norm_num)
    have hdg : HasDerivAt g (g₁ t) t :=
      hdU.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_halfSpacePoint_right hn x' t)
    have hdg₁ : HasDerivAt g₁ (g₂ t) t :=
      hdw.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_halfSpacePoint_right hn x' t)
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
    have hd2 : HasDerivAt (fun s : ℝ ↦ g₁ xn - g₁ s) (0 - g₂ t) t :=
      (hasDerivAt_const t (g₁ xn)).sub hdg₁
    have hdH := hdg.add (hd1.mul hd2)
    convert hdH using 1
    ring
  have hcont_g₂ : ContinuousOn g₂ (Icc a xn) := by
    have hcont_w' := (hw.fderiv_apply (lastBasisVec n)).contDiffOn.continuousOn
    refine hcont_w'.comp
      ((continuous_halfSpacePoint.comp (continuous_const.prodMk continuous_id)).continuousOn)
      fun t ht ↦ (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr (ha.trans_le ht.1)
  have hint_prod : IntervalIntegrable (fun t ↦ (t - a) * g₂ t) volume a xn :=
    ((continuousOn_id.sub continuousOn_const).mul hcont_g₂).intervalIntegrable_of_Icc hax.le
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ g₁ xn) volume a xn :=
    intervalIntegrable_const
  have hftc : ∫ t in a..xn, (g₁ xn - (t - a) * g₂ t) = H xn - H a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_H (hint_const.sub hint_prod)
  rw [intervalIntegral.integral_sub hint_const hint_prod,
    intervalIntegral.integral_const, smul_eq_mul,
    show H a = g a by simp [H], show H xn = g xn by simp [H]] at hftc
  have hid : (xn - a) * g₁ xn = (g xn - g a) + ∫ t in a..xn, (t - a) * g₂ t := by linarith
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ B₂ * (t - a)) volume a xn :=
    Continuous.intervalIntegrable (by fun_prop) a xn
  have hrem_int : ∫ t in a..xn, B₂ * (t - a) = B₂ * ((xn - a) ^ 2 / 2) := by
    have hd_quad : ∀ t ∈ uIcc a xn,
        HasDerivAt (fun s : ℝ ↦ B₂ * ((s - a) ^ 2 / 2)) (B₂ * (t - a)) t := fun t _ ↦ by
      have hd_sub : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
      convert ((hd_sub.pow 2).div_const 2).const_mul B₂ using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_quad hint_rhs]; ring
  have hrem_le : |∫ t in a..xn, (t - a) * g₂ t| ≤ B₂ * ((xn - a) ^ 2 / 2) := by
    have hpt : ∀ t ∈ Ioc a xn, ‖(t - a) * g₂ t‖ ≤ B₂ * (t - a) := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1.le), mul_comm]
      exact mul_le_mul_of_nonneg_right (hsec t (Ioc_subset_Icc_self ht)) (sub_nonneg.mpr ht.1.le)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hax.le
      (Filter.Eventually.of_forall hpt) hint_rhs
    rwa [Real.norm_eq_abs, hrem_int] at h1
  have habs_lhs : (xn - a) * |g₁ xn| = |(xn - a) * g₁ xn| := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hax)]
  have htri : |(g xn - g a) + ∫ t in a..xn, (t - a) * g₂ t| ≤
      |g a - g xn| + |∫ t in a..xn, (t - a) * g₂ t| := by
    simpa only [abs_sub_comm (g xn) (g a)] using abs_add_le (g xn - g a) _
  linarith [habs_lhs, congrArg abs hid, htri, hrem_le]

/-- Sharp `Kₙ`-form **vertical partial derivative estimate** from a one-sided vertical Hölder
condition: if `U` is a bounded harmonic function on `upperHalfSpace n` (`1 ≤ n`) satisfying
`|U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α` for all `x'` and
`0 < xn < yn` with `α ∈ (0, 1)`, then
`|deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤ 13 * harmonicSchwarzConst n * C * xn ^ (α - 1)`
for every `x'` and `0 < xn`. -/
theorem abs_vertical_deriv_le_harmonicSchwarzConst_of_vertical_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    |deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤
      13 * harmonicSchwarzConst n * C * xn ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder hvert
  set K : ℝ := harmonicSchwarzConst n
  have hK1 : 1 ≤ K := one_le_harmonicSchwarzConst hn
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  set γ : ℝ := K * ((1 + K⁻¹) ^ ((1 : ℝ) / 2) - 1) ^ 2
  have hγ_prop : γ ∈ Ioo 0 1 ∧ 2 * γ * K / (1 - γ) ^ 2 = 1 / 2 :=
    mul_sqrt_add_inv_sub_one_sq_mem_Ioo_and_eq hK0
  obtain ⟨⟨hγ0, hγ1⟩, hγ_eq⟩ := hγ_prop
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ U z (lastBasisVec n)
  have hw : HarmonicOnNhd w (upperHalfSpace n) := hU.fderiv_apply (lastBasisVec n)
  have hδ_bound : ∀ δ > (0 : ℝ),
      xn * |w (halfSpacePoint x' xn)| ≤ 13 * K * C * (xn + δ) ^ α := by
    intro δ hδ
    let Φ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ lastCoord z / (lastCoord z + δ) ^ α * |w z|
    have hS_bdd : BddAbove (Φ '' upperHalfSpace n) :=
      bddAbove_regularized_vertical_deriv hn hα hδ hU hbdd
    have hbase_mem : halfSpacePoint 0 1 ∈ upperHalfSpace n :=
      (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr one_pos
    set Rδ : ℝ := sSup (Φ '' upperHalfSpace n)
    have hRδ_nonneg : 0 ≤ Rδ :=
      (by dsimp [Φ]; rw [lastCoord_halfSpacePoint hn]; positivity :
        0 ≤ Φ (halfSpacePoint 0 1)).trans (le_csSup hS_bdd ⟨halfSpacePoint 0 1, hbase_mem, rfl⟩)
    have hΦ_le : ∀ z ∈ upperHalfSpace n, Φ z ≤ C / γ + (1 / 2) * Rδ := fun z hz ↦ by
      set z' := initCoords z
      set zn := lastCoord z
      have hzn : 0 < zn := mem_upperHalfSpace_iff.mp hz
      have hz_eq : halfSpacePoint z' zn = z := halfSpacePoint_initCoords_lastCoord hn z
      set a : ℝ := (1 - γ) * zn
      have ha_pos : 0 < a := mul_pos h1γ hzn
      have ha_lt : a < zn := by nlinarith
      set r₁ : ℝ := (1 - γ) / 2 * zn
      set r₂ : ℝ := (1 + γ) / 2 * zn
      have hr₁_pos : 0 < r₁ := by positivity
      have hball_r₂ : ∀ q ∈ ball (halfSpacePoint z' zn) r₂,
          r₁ < lastCoord q ∧ q ∈ upperHalfSpace n := fun q hq ↦ by
        have hle := abs_lastCoord_le_norm (q - halfSpacePoint z' zn)
        rw [lastCoord_sub, lastCoord_halfSpacePoint hn] at hle
        have hcoord := hle.trans_lt (by simpa [dist_eq_norm] using hq)
        have hgt : r₁ < lastCoord q := by
          dsimp [r₁, r₂] at hcoord ⊢; linarith [(abs_lt.mp hcoord).1]
        exact ⟨hgt, mem_upperHalfSpace_iff.mpr (hr₁_pos.trans hgt)⟩
      have hw_r₂ : ∀ q ∈ ball (halfSpacePoint z' zn) r₂,
          |w q| ≤ Rδ * ((zn + δ) ^ α / r₁) := fun q hq ↦ by
        obtain ⟨hgt, hq_mem⟩ := hball_r₂ q hq
        set u := lastCoord q
        have hu_pos : 0 < u := hr₁_pos.trans hgt
        have huδ_pos : 0 < (u + δ) ^ α := Real.rpow_pos_of_pos (by positivity) α
        have hΦq : u / (u + δ) ^ α * |w q| ≤ Rδ := le_csSup hS_bdd ⟨q, hq_mem, rfl⟩
        have hw_u : |w q| ≤ Rδ * ((u + δ) ^ α / u) := by
          rw [mul_div_assoc', le_div_iff₀ hu_pos,
            show |w q| * u = (u + δ) ^ α * (u / (u + δ) ^ α * |w q|) by field_simp [huδ_pos.ne']]
          exact (mul_le_mul_of_nonneg_left hΦq huδ_pos.le).trans_eq (mul_comm _ _)
        exact hw_u.trans (mul_le_mul_of_nonneg_left
          (rpow_add_div_le_of_le hr₁_pos hgt.le (by dsimp [r₁]; nlinarith) hδ hα.1 hα.2.le)
          hRδ_nonneg)
      set B₂ : ℝ := K / r₁ * (Rδ * ((zn + δ) ^ α / r₁))
      have hsec : ∀ t ∈ Icc a zn,
          |fderiv ℝ w (halfSpacePoint z' t) (lastBasisVec n)| ≤ B₂ := fun t ht ↦ by
        have hball_sub : ball (halfSpacePoint z' t) r₁ ⊆ ball (halfSpacePoint z' zn) r₂ :=
          fun q hq ↦ by
            rw [mem_ball] at hq ⊢
            have hdist_tz : dist (halfSpacePoint z' t) (halfSpacePoint z' zn) ≤ γ * zn := by
              rw [dist_halfSpacePoint_same_fst hn, abs_of_nonpos (by linarith [ht.2])]
              dsimp [a] at ht; linarith [ht.1]
            exact (dist_triangle _ _ _).trans_lt
              ((add_lt_add_of_lt_of_le hq hdist_tz).trans_eq (by dsimp [r₁, r₂]; ring))
        have hgrad_w := norm_gradient_le_of_harmonicOnNhd_ball hn hr₁_pos
          (hw.mono fun q hq ↦ (hball_r₂ q (hball_sub hq)).2)
          fun q hq ↦ hw_r₂ q (hball_sub hq)
        rw [← inner_gradient_left]
        exact (abs_real_inner_le_norm _ _).trans
          (by simpa [norm_lastBasisVec hn] using hgrad_w)
      have htaylor := second_order_vertical_taylor_bound hn hU z' ha_pos ha_lt hsec
      have hv_azn := hvert z' a zn ha_pos ha_lt
      rw [show zn - a = γ * zn by dsimp [a]; ring, hz_eq] at htaylor
      rw [hz_eq] at hv_azn
      have htaylor2 : γ * zn * |w z| ≤
          C * zn ^ α + γ * (1 / 2) * Rδ * (zn + δ) ^ α := by
        have hB₂_simp : B₂ * ((γ * zn) ^ 2 / 2) =
            γ * (2 * γ * K / (1 - γ) ^ 2) * Rδ * (zn + δ) ^ α := by
          dsimp [B₂, r₁]; field_simp [h1γ.ne', hzn.ne']
        rw [hγ_eq] at hB₂_simp
        linarith
      have hznδ_pos : 0 < (zn + δ) ^ α := Real.rpow_pos_of_pos (by positivity) α
      have hdiv := div_le_div_of_nonneg_right htaylor2 (mul_pos hγ0 hznδ_pos).le
      have hlhs : γ * zn * |w z| / (γ * (zn + δ) ^ α) = Φ z := by
        dsimp [Φ, zn]; field_simp [hγ0.ne', hznδ_pos.ne']
      have hrhs_eq : (C * zn ^ α + γ * (1 / 2) * Rδ * (zn + δ) ^ α) / (γ * (zn + δ) ^ α) =
          C / γ * (zn ^ α / (zn + δ) ^ α) + (1 / 2) * Rδ := by
        field_simp [hγ0.ne', hznδ_pos.ne']
      have h1le : C / γ * (zn ^ α / (zn + δ) ^ α) ≤ C / γ :=
        (mul_le_mul_of_nonneg_left
          ((div_le_one hznδ_pos).mpr (Real.rpow_le_rpow hzn.le (by linarith) hα.1.le))
          (div_nonneg hC hγ0.le)).trans_eq (mul_one _)
      linarith [hdiv, hlhs, hrhs_eq, h1le]
    have hRδ_self : Rδ ≤ C / γ + (1 / 2) * Rδ :=
      csSup_le ⟨_, _, hbase_mem, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hΦ_le z hz)
    have hRδ_2Cγ : Rδ ≤ 2 / γ * C := by
      have h2 : Rδ ≤ 2 * (C / γ) := by linarith
      exact h2.trans_eq (by ring)
    have hRδ_le : Rδ ≤ 13 * K * C :=
      hRδ_2Cγ.trans (mul_le_mul_of_nonneg_right (two_div_mul_sqrt_add_inv_sub_one_sq_le hK1) hC)
    have hΦx : Φ (halfSpacePoint x' xn) ≤ 13 * K * C :=
      (le_csSup hS_bdd ⟨_, (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr hxn, rfl⟩).trans hRδ_le
    dsimp [Φ] at hΦx
    rw [lastCoord_halfSpacePoint hn] at hΦx
    have hxnδ_pos : 0 < (xn + δ) ^ α := Real.rpow_pos_of_pos (by positivity) α
    rw [show xn * |w (halfSpacePoint x' xn)| =
      xn / (xn + δ) ^ α * |w (halfSpacePoint x' xn)| * (xn + δ) ^ α by field_simp [hxnδ_pos.ne']]
    exact mul_le_mul_of_nonneg_right hΦx hxnδ_pos.le
  have htend : Tendsto (fun δ : ℝ ↦ 13 * K * C * (xn + δ) ^ α)
      (𝓝[>] 0) (𝓝 (13 * K * C * (xn + 0) ^ α)) :=
    (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inr hα.1.le))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : xn * |w (halfSpacePoint x' xn)| ≤ 13 * K * C * xn ^ α := by
    simpa [add_zero] using ge_of_tendsto htend
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hδ_bound δ hδ)
  have hdU : DifferentiableAt ℝ U (halfSpacePoint x' xn) :=
    (hU _ ((halfSpacePoint_mem_upperHalfSpace_iff hn).mpr hxn)).1.differentiableAt (by norm_num)
  rw [deriv_halfSpacePoint_eq_lineDeriv hn hdU, hdU.lineDeriv_eq_fderiv]
  exact ((le_div_iff₀' hxn).mpr hlim).trans_eq
    (by rw [mul_div_assoc, ← Real.rpow_sub_one hxn.ne' α])

/-- **Vertical partial derivative estimate from a one-sided vertical Hölder condition**:
if `U` is a bounded harmonic function on `upperHalfSpace n` (`1 ≤ n`) satisfying
`|U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α` for all `x'` and
`0 < xn < yn` with `α ∈ (0, 1)`, then
`|deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤ 13 * (n + 2) ^ (1 / 2) * C * xn ^ (α - 1)`
for every `x'` and `0 < xn`. -/
theorem abs_vertical_deriv_le_of_vertical_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    |deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤
      13 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) * C * xn ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder hvert
  have hK := harmonicSchwarzConst_le_sqrt hn
  have hxn_nonneg : 0 ≤ xn ^ (α - 1) := Real.rpow_nonneg hxn.le _
  refine (abs_vertical_deriv_le_harmonicSchwarzConst_of_vertical_holder
    hn hα hU hbdd hvert x' hxn).trans ?_
  gcongr

/-- **Full gradient estimate from a one-sided vertical Hölder condition**:
if `U` is a bounded harmonic function on `upperHalfSpace n` (`1 ≤ n`) satisfying
`|U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α` for all `x'` and
`0 < xn < yn` with `α ∈ (0, 1)`, then
`‖gradient U (halfSpacePoint x' xn)‖ ≤ 52 * (n + 2) / (1 - α) * C * xn ^ (α - 1)`
for every `x'` and `0 < xn`. -/
theorem norm_gradient_le_of_vertical_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    ‖gradient U (halfSpacePoint x' xn)‖ ≤
      52 * ((n : ℝ) + 2) / (1 - α) * C * xn ^ (α - 1) := by
  have hgrad := norm_gradient_le_of_abs_vertical_deriv_le hn hα hU hbdd
    (fun y' t ht ↦ abs_vertical_deriv_le_of_vertical_holder hn hα hU hbdd hvert y' ht) x' hxn
  refine hgrad.trans_eq ?_
  have hsq : ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) = (n : ℝ) + 2 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    norm_num
  calc
    4 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) / (1 - α) *
        (13 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) * C) * xn ^ (α - 1)
      = 52 * (((n : ℝ) + 2) ^ ((1 : ℝ) / 2) * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2)) /
          (1 - α) * C * xn ^ (α - 1) := by ring
    _ = 52 * ((n : ℝ) + 2) / (1 - α) * C * xn ^ (α - 1) := by rw [hsq]

/-- **Global interior Hölder bound from a one-sided vertical Hölder condition**:
if `U` is a bounded harmonic function on `upperHalfSpace n` (`1 ≤ n`) satisfying
`|U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α` for all `x'` and
`0 < xn < yn` with `α ∈ (0, 1)`, then
`|U x - U y| ≤ 208 * (n + 2) / (α * (1 - α)) * C * ‖x - y‖ ^ α` for all `x, y ∈ upperHalfSpace n`.
-/
theorem abs_sub_le_of_vertical_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n)
    (hy : y ∈ upperHalfSpace n) :
    |U x - U y| ≤ 208 * ((n : ℝ) + 2) / (α * (1 - α)) * C * ‖x - y‖ ^ α := by
  have hcd : ContDiffOn ℝ 1 U (upperHalfSpace n) := hU.contDiffOn.of_le (by simp)
  have hgm := abs_sub_le_of_norm_gradient_le_upperHalfSpace hn hα hcd
    (fun z' zn hzn ↦ norm_gradient_le_of_vertical_holder hn hα hU hbdd hvert z' hzn) hx hy
  refine hgm.trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Hölder class membership from a one-sided vertical Hölder condition**:
every bounded harmonic function `U` on `upperHalfSpace n` (`1 ≤ n`) satisfying
`|U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α` for all `x'` and
`0 < xn < yn` with `α ∈ (0, 1)` belongs to `MemHolderClass α U (upperHalfSpace n)`. -/
theorem memHolderClass_of_vertical_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α) :
    MemHolderClass α U (upperHalfSpace n) := by
  rw [memHolderClass_iff]
  refine ⟨208 * ((n : ℝ) + 2) / (α * (1 - α)) * C, fun x hx y hy ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    abs_sub_le_of_vertical_holder hn hα hU hbdd hvert hx hy

/-- **Global closure Hölder bound from a one-sided vertical Hölder condition**:
if `U` is bounded and harmonic on `upperHalfSpace n` (`1 ≤ n`), continuous on
`closure (upperHalfSpace n)`, and satisfies
`|U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α` for all `x'` and
`0 < xn < yn` with `α ∈ (0, 1)`, then
`|U x - U y| ≤ 208 * (n + 2) / (α * (1 - α)) * C * ‖x - y‖ ^ α` for all
`x, y ∈ closure (upperHalfSpace n)`. -/
theorem abs_sub_le_closure_of_vertical_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (upperHalfSpace n))
    (hy : y ∈ closure (upperHalfSpace n)) :
    |U x - U y| ≤ 208 * ((n : ℝ) + 2) / (α * (1 - α)) * C * ‖x - y‖ ^ α := by
  have hshift_uhs : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ closure (upperHalfSpace n) →
      ∀ {t : ℝ}, 0 < t → z + t • lastBasisVec n ∈ upperHalfSpace n := by
    intro z hz t ht
    rw [closure_upperHalfSpace hn, mem_closedUpperHalfSpace_iff] at hz
    rw [mem_upperHalfSpace_iff, lastCoord_add, lastCoord_smul, lastBasisVec_def,
      lastCoord_halfSpacePoint hn, mul_one]
    linarith
  have htend_pt : ∀ {z : EuclideanSpace ℝ (Fin n)}, (hz : z ∈ closure (upperHalfSpace n)) →
      Tendsto (fun t : ℝ ↦ U (z + t • lastBasisVec n)) (𝓝[>] 0) (𝓝 (U z)) := by
    intro z hz
    have hcont_aff : Continuous (fun t : ℝ ↦ z + t • lastBasisVec n) := by fun_prop
    have ht_nhds : Tendsto (fun t : ℝ ↦ z + t • lastBasisVec n) (𝓝[>] 0) (𝓝 z) := by
      simpa using (hcont_aff.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ subset_closure (hshift_uhs hz ht)⟩)
  refine le_of_tendsto (((htend_pt hx).sub (htend_pt hy)).abs)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  have hbound := abs_sub_le_of_vertical_holder hn hα hU hbdd hvert
    (hshift_uhs hx ht) (hshift_uhs hy ht)
  rwa [add_sub_add_right_eq_sub x y (t • lastBasisVec n)] at hbound

/-- **Vertical Hölder regularity on the upper half-space**: for `1 ≤ n` and `α ∈ (0, 1)`, if `U`
is a bounded real-valued harmonic function on `upperHalfSpace n`, continuous on
`closure (upperHalfSpace n)`, and satisfies the one-sided vertical condition
`|U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α` for all `x'` and
`0 < xn < yn`, then `U` satisfies the vertical derivative bound with factor `13 * (n + 2) ^ (1/2)`,
the full gradient bound with factor `52 * (n + 2) / (1 - α)`, belongs to
`MemHolderClass α U (upperHalfSpace n)`, and satisfies the global interior `α`-Hölder bound with
factor `208 * (n + 2) / (α * (1 - α))`. -/
theorem holder_estimates_of_vertical_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ C * yn ^ α) :
    (∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ}, 0 < xn →
      |deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤
        13 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) * C * xn ^ (α - 1)) ∧
    (∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ}, 0 < xn →
      ‖gradient U (halfSpacePoint x' xn)‖ ≤
        52 * ((n : ℝ) + 2) / (1 - α) * C * xn ^ (α - 1)) ∧
    MemHolderClass α U (upperHalfSpace n) ∧
    (∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
      |U x - U y| ≤ 208 * ((n : ℝ) + 2) / (α * (1 - α)) * C * ‖x - y‖ ^ α) :=
  ⟨fun x' _ hxn ↦ abs_vertical_deriv_le_of_vertical_holder hn hα hU hbdd hvert x' hxn,
    fun x' _ hxn ↦ norm_gradient_le_of_vertical_holder hn hα hU hbdd hvert x' hxn,
    memHolderClass_of_vertical_holder hn hα hU hbdd hvert,
    fun _ hx _ hy ↦ abs_sub_le_closure_of_vertical_holder hn hα hU hcont hbdd hvert
      (subset_closure hx) (subset_closure hy)⟩

/-! ### Modulus-to-signed Hölder lifting lemmas and vertical modulus regularity -/

private theorem abs_sub_eq_abs_abs_sub_abs_of_mul_nonneg {a b : ℝ} (hab : 0 ≤ a * b) :
    |a - b| = |(|a| - |b|)| := by
  rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, sub_sq, sub_sq,
    sq_abs, sq_abs, mul_assoc 2 |a| |b|, ← abs_mul, abs_of_nonneg hab, ← mul_assoc]

private theorem exists_zero_on_Icc_of_mul_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmul : f a * f b < 0) :
    ∃ c ∈ Icc a b, f c = 0 := by
  rcases le_total (f a) (f b) with hle | hge
  · exact intermediate_value_Icc hab hf ⟨by nlinarith, by nlinarith⟩
  · exact intermediate_value_Icc' hab hf ⟨by nlinarith, by nlinarith⟩

/-- **Boundary modulus-to-signed Hölder lifting**: if `x' ↦ U (halfSpacePoint x' 0)` is continuous
on `ℝⁿ⁻¹` and its absolute value satisfies
`|(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α` with `0 < α`, then
`|U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ 2 * C₂ * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹`. -/
theorem abs_boundary_sub_le_two_mul_of_abs_sub {n : ℕ} {α : ℝ} (hα : 0 < α) {C₂ : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous (fun x' : EuclideanSpace ℝ (Fin (n - 1)) ↦ U (halfSpacePoint x' 0)))
    (hmod : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α)
    (x' y' : EuclideanSpace ℝ (Fin (n - 1))) :
    |U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ 2 * C₂ * ‖x' - y'‖ ^ α := by
  rcases eq_or_ne x' y' with rfl | hne
  · simp [Real.zero_rpow hα.ne']
  have hd_pos : 0 < ‖x' - y'‖ ^ α := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) α
  have hC₂ : 0 ≤ C₂ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hmod x' y')) hd_pos
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun z' ↦ U (halfSpacePoint z' 0)
  rcases le_or_gt 0 (φ x' * φ y') with hsame | hopp
  · calc
      |φ x' - φ y'| = |(|φ x'| - |φ y'|)| := abs_sub_eq_abs_abs_sub_abs_of_mul_nonneg hsame
      _ ≤ C₂ * ‖x' - y'‖ ^ α := hmod x' y'
      _ ≤ 2 * C₂ * ‖x' - y'‖ ^ α := by nlinarith [hd_pos.le]
  · let seg : ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t ↦ (1 - t) • x' + t • y'
    have hcont_seg : ContinuousOn (fun t ↦ φ (seg t)) (Icc 0 1) :=
      (hcont.comp (by fun_prop)).continuousOn
    have hmul01 : φ (seg 0) * φ (seg 1) < 0 := by simpa [seg] using hopp
    obtain ⟨t, ht, hzero⟩ := exists_zero_on_Icc_of_mul_neg zero_le_one hcont_seg hmul01
    set z' := seg t
    have hxz_norm : ‖x' - z'‖ ≤ ‖x' - y'‖ := by
      rw [show x' - z' = t • (x' - y') by
        ext i; simp only [z', seg, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hzy_norm : ‖z' - y'‖ ≤ ‖x' - y'‖ := by
      rw [show z' - y' = (1 - t) • (x' - y') by
        ext i; simp only [z', seg, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
    have h1 : |φ x'| ≤ C₂ * ‖x' - y'‖ ^ α :=
      (show |φ x'| = |(|φ x'| - |φ z'|)| by simp [z', hzero]).le.trans ((hmod x' z').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxz_norm hα.le) hC₂))
    have h2 : |φ y'| ≤ C₂ * ‖x' - y'‖ ^ α :=
      (show |φ y'| = |(|φ z'| - |φ y'|)| by simp [z', hzero]).le.trans ((hmod z' y').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hzy_norm hα.le) hC₂))
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Vertical modulus-to-signed Hölder lifting**: for `1 ≤ n` and `0 < α`, if `U` is continuous on
`closure (upperHalfSpace n)` and satisfies
`|(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α` for all `x'` and
`0 < xn`, then `|U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ 4 * C₃ * yn ^ α` for all
`x'` and `0 < xn < yn`. -/
theorem abs_vertical_sub_le_four_mul_of_abs_sub {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α) {C₃ : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hmod : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
      |(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn yn : ℝ} (hxn : 0 < xn) (hlt : xn < yn) :
    |U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)| ≤ 4 * C₃ * yn ^ α := by
  have hC₃ : 0 ≤ C₃ := by
    have h1 := hmod 0 1 one_pos
    rw [Real.one_rpow, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hyn : 0 < yn := hxn.trans hlt
  have hsame_bound : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≤ yn → b ≤ yn →
      0 ≤ U (halfSpacePoint x' a) * U (halfSpacePoint x' b) →
      |U (halfSpacePoint x' a) - U (halfSpacePoint x' b)| ≤ 2 * C₃ * yn ^ α := by
    intro a b ha hb hay hby hprod
    have ha_le : a ^ α ≤ yn ^ α := Real.rpow_le_rpow ha.le hay hα.le
    have hb_le : b ^ α ≤ yn ^ α := Real.rpow_le_rpow hb.le hby hα.le
    calc
      |U (halfSpacePoint x' a) - U (halfSpacePoint x' b)|
        = |(|U (halfSpacePoint x' a)| - |U (halfSpacePoint x' b)|)| :=
          abs_sub_eq_abs_abs_sub_abs_of_mul_nonneg hprod
      _ ≤ |(|U (halfSpacePoint x' a)| - |U (halfSpacePoint x' 0)|)| +
            |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint x' b)|)| := abs_sub_le _ _ _
      _ = |(|U (halfSpacePoint x' a)| - |U (halfSpacePoint x' 0)|)| +
            |(|U (halfSpacePoint x' b)| - |U (halfSpacePoint x' 0)|)| := by
          rw [abs_sub_comm |U (halfSpacePoint x' 0)|]
      _ ≤ C₃ * a ^ α + C₃ * b ^ α := add_le_add (hmod x' a ha) (hmod x' b hb)
      _ ≤ C₃ * yn ^ α + C₃ * yn ^ α :=
          add_le_add (mul_le_mul_of_nonneg_left ha_le hC₃) (mul_le_mul_of_nonneg_left hb_le hC₃)
      _ = 2 * C₃ * yn ^ α := by ring
  rcases le_or_gt 0 (U (halfSpacePoint x' xn) * U (halfSpacePoint x' yn)) with hsame | hopp
  · have h2 := hsame_bound hxn hyn hlt.le le_rfl hsame
    nlinarith [Real.rpow_nonneg hyn.le α]
  · have hcont_line : ContinuousOn (fun t : ℝ ↦ U (halfSpacePoint x' t)) (Icc xn yn) :=
      hcont.comp ((continuous_halfSpacePoint.comp
        (continuous_const.prodMk continuous_id)).continuousOn) fun t ht ↦
        subset_closure ((halfSpacePoint_mem_upperHalfSpace_iff hn).mpr (hxn.trans_le ht.1))
    obtain ⟨zn, hzn_mem, hzero⟩ := exists_zero_on_Icc_of_mul_neg hlt.le hcont_line hopp
    have hzn_pos : 0 < zn := hxn.trans_le hzn_mem.1
    have h1 := hsame_bound hxn hzn_pos hlt.le hzn_mem.2 (by simp [hzero])
    have h2 := hsame_bound hzn_pos hyn hzn_mem.2 le_rfl (by simp [hzero])
    exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Quantitative **global interior Hölder estimate from vertical modulus Hölder growth**:
for `1 ≤ n` and `α ∈ (0, 1)`, if `U` is bounded and harmonic on `upperHalfSpace n`, continuous on
`closure (upperHalfSpace n)`, and satisfies
`|(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C * xn ^ α` for all `x'` and
`0 < xn`, then `|U x - U y| ≤ 832 * (n + 2) / (α * (1 - α)) * C * ‖x - y‖ ^ α` for all
`x, y ∈ upperHalfSpace n`. -/
theorem abs_sub_le_of_vertical_modulus_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hmod : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
      |(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C * xn ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n)
    (hy : y ∈ upperHalfSpace n) :
    |U x - U y| ≤ 832 * ((n : ℝ) + 2) / (α * (1 - α)) * C * ‖x - y‖ ^ α := by
  have hvert := fun x' xn yn (hxn : 0 < xn) (hlt : xn < yn) ↦
    abs_vertical_sub_le_four_mul_of_abs_sub hn hα.1 hcont hmod x' hxn hlt
  refine (abs_sub_le_of_vertical_holder hn hα hU hbdd hvert hx hy).trans_eq ?_
  ring

/-- **Vertical modulus Hölder growth implies global interior Hölder continuity**:
for `1 ≤ n` and `α ∈ (0, 1)`, if `U` is a real-valued bounded harmonic function on
`upperHalfSpace n`, continuous on `closure (upperHalfSpace n)`, such that there exists `C` with
`|(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C * xn ^ α` for all `x'` and
`0 < xn`, then there exists `C̃` such that `|U x - U y| ≤ C̃ * ‖x - y‖ ^ α` for all
`x, y ∈ upperHalfSpace n`. -/
theorem holder_upperHalfSpace_of_vertical_modulus_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hmod : ∃ C : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
      |(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C * xn ^ α) :
    ∃ C' : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
      |U x - U y| ≤ C' * ‖x - y‖ ^ α := by
  obtain ⟨C, hC⟩ := hmod
  exact ⟨832 * ((n : ℝ) + 2) / (α * (1 - α)) * C, fun _ hx _ hy ↦
    abs_sub_le_of_vertical_modulus_holder hn hα hU hcont hbdd hC hx hy⟩

/-! ### Non-degenerate intended-domain harmonic witness (`shiftedPoissonWitness`) -/

/-- Shifted half-space Poisson kernel witness `x ↦ P(x + eₙ, 0)` on `ℝⁿ` (equal to `0` when
`n = 0`), providing an explicit non-constant bounded harmonic function on `upperHalfSpace n`
(`2 ≤ n`) that is smooth across `closure (upperHalfSpace n)` and satisfies all interior, boundary,
and vertical Hölder conditions simultaneously. -/
def shiftedPoissonWitness (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hn : 1 ≤ n then
    TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩ (x + lastBasisVec n) 0
  else 0

/-- Defining formula for `shiftedPoissonWitness`. -/
theorem shiftedPoissonWitness_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    shiftedPoissonWitness n x =
      if hn : 1 ≤ n then
        TauCeti.halfSpacePoissonKernel n
          ⟨lastBasisVec n, norm_lastBasisVec hn⟩ (x + lastBasisVec n) 0
      else 0 := by
  rw [shiftedPoissonWitness]

/-- For `1 ≤ n`, `shiftedPoissonWitness n x` evaluates the half-space Poisson kernel at pole
`x + lastBasisVec n` and boundary origin `0`. -/
@[grind =]
theorem shiftedPoissonWitness_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    shiftedPoissonWitness n x =
      TauCeti.halfSpacePoissonKernel n
        ⟨lastBasisVec n, norm_lastBasisVec hn⟩ (x + lastBasisVec n) 0 := by
  simp [shiftedPoissonWitness_def, hn]

private theorem harmonicOnNhd_shiftedPoissonWitness_gt_neg_one {n : ℕ} (hn : 1 ≤ n) :
    HarmonicOnNhd (shiftedPoissonWitness n) {x : EuclideanSpace ℝ (Fin n) | -1 < lastCoord x} := by
  let v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1} := ⟨lastBasisVec n, norm_lastBasisVec hn⟩
  have hfun : shiftedPoissonWitness n =
      fun x ↦ TauCeti.halfSpacePoissonKernel n v (x + lastBasisVec n) 0 := by
    ext x
    exact shiftedPoissonWitness_of_one_le hn x
  have hker : HarmonicOnNhd (fun z ↦ TauCeti.halfSpacePoissonKernel n v z 0)
      {z : EuclideanSpace ℝ (Fin n) | 0 < ⟪(v : EuclideanSpace ℝ (Fin n)), z⟫_ℝ} :=
    TauCeti.harmonicOnNhd_halfSpacePoissonKernel_left v (inner_zero_right _)
  have hshift := (TauCeti.harmonicOnNhd_comp_add_right_iff (lastBasisVec n)).mpr hker
  rw [hfun]
  refine hshift.mono fun x hx ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, inner_lastBasisVec_left hn, lastCoord_add,
    lastBasisVec_def, lastCoord_halfSpacePoint hn]
  rw [Set.mem_ofPred_eq] at hx
  linarith

private theorem abs_shiftedPoissonWitness_le_of_neg_half_le {n : ℕ} (hn : 1 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : -1 / 2 ≤ lastCoord y) :
    |shiftedPoissonWitness n y| ≤
      2 ^ n / ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1} := ⟨lastBasisVec n, norm_lastBasisVec hn⟩
  set z : EuclideanSpace ℝ (Fin n) := y + lastBasisVec n
  set t : ℝ := lastCoord y + 1
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hinner : ⟪(v : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = t := by
    dsimp [v, z, t]
    rw [inner_lastBasisVec_left hn, lastCoord_add, lastBasisVec_def, lastCoord_halfSpacePoint hn]
  set r : ℝ := ‖(0 : EuclideanSpace ℝ (Fin n)) - z‖
  have htr : t ≤ r := by
    have hle := abs_lastCoord_le_norm z
    rwa [← inner_lastBasisVec_left hn, hinner, abs_of_pos ht_pos, show ‖z‖ = r by simp [r]] at hle
  have hr_pos : 0 < r := ht_pos.trans_le htr
  have hw_pos : 0 < shiftedPoissonWitness n y := by
    rw [shiftedPoissonWitness_of_one_le hn]
    exact TauCeti.halfSpacePoissonKernel_pos (by rwa [hinner])
      (sub_ne_zero.mp (norm_pos_iff.mp hr_pos))
  rw [abs_of_pos hw_pos, shiftedPoissonWitness_of_one_le hn,
    TauCeti.halfSpacePoissonKernel_eq_div, hinner]
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω := TauCeti.volume_real_unitBall_pos n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (mul_pos (mul_pos hn_pos hω_pos) (pow_pos hr_pos n)) (mul_pos hn_pos hω_pos)]
  have hpow : 2 * t ≤ 2 ^ n * r ^ n := by
    have h1 : 2 * t ≤ (2 * r) ^ 1 := by simp; linarith
    exact (h1.trans (pow_le_pow_right₀ (by dsimp [t] at htr; linarith) hn)).trans_eq (mul_pow 2 r n)
  calc
    2 * t * ((n : ℝ) * ω) = ((n : ℝ) * ω) * (2 * t) := by ring
    _ ≤ ((n : ℝ) * ω) * (2 ^ n * r ^ n) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 ^ n * ((n : ℝ) * ω * r ^ n) := by ring

private theorem lipschitz_closedUpperHalfSpace_shiftedPoissonWitness {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
      |shiftedPoissonWitness n x - shiftedPoissonWitness n y| ≤ L * ‖x - y‖ := by
  set B : ℝ := 2 ^ n / ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  have hB0 : 0 ≤ B := by have := TauCeti.volume_real_unitBall_pos n; positivity
  set L : ℝ := harmonicSchwarzConst n / (1 / 2) * B
  have hK0 : 0 ≤ harmonicSchwarzConst n := zero_le_one.trans (one_le_harmonicSchwarzConst hn)
  have hharm := harmonicOnNhd_shiftedPoissonWitness_gt_neg_one hn
  have hconv : Convex ℝ (closedUpperHalfSpace n) := fun u hu v hv a b ha hb _ ↦ by
    rw [mem_closedUpperHalfSpace_iff] at hu hv ⊢
    rw [lastCoord_add, lastCoord_smul, lastCoord_smul]; positivity
  have hdiff : ∀ z ∈ closedUpperHalfSpace n, DifferentiableAt ℝ (shiftedPoissonWitness n) z :=
    fun z hz ↦ (hharm z (by
      rw [Set.mem_ofPred_eq]; linarith [mem_closedUpperHalfSpace_iff.mp hz])).1.differentiableAt
      (by norm_num)
  have hfderiv_le : ∀ z ∈ closedUpperHalfSpace n, ‖fderiv ℝ (shiftedPoissonWitness n) z‖ ≤ L := by
    intro z hz
    have hball_half : ∀ q ∈ ball z (1 / 2), -1 / 2 ≤ lastCoord q := fun q hq ↦ by
      have hle := abs_lastCoord_le_norm (q - z)
      rw [lastCoord_sub] at hle
      have hlt := hle.trans_lt (by simpa [dist_eq_norm] using hq)
      linarith [(abs_lt.mp hlt).1, mem_closedUpperHalfSpace_iff.mp hz]
    have hball_harm : HarmonicOnNhd (shiftedPoissonWitness n) (ball z (1 / 2)) :=
      hharm.mono fun q hq ↦ by rw [Set.mem_ofPred_eq]; linarith [hball_half q hq]
    have hgrad := norm_gradient_le_of_harmonicOnNhd_ball hn (by norm_num : (0 : ℝ) < 1 / 2)
      hball_harm fun q hq ↦ abs_shiftedPoissonWitness_le_of_neg_half_le hn (hball_half q hq)
    rwa [← toDual_gradient, LinearIsometryEquiv.norm_map]
  refine ⟨L, by positivity, fun x hx y hy ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv_le hy hx

/-- For `2 ≤ n`, `shiftedPoissonWitness n` is non-constant on `upperHalfSpace n`: its values at
`(0, 1)` and `(0, 2)` are strictly distinct. -/
theorem shiftedPoissonWitness_ne_on_upperHalfSpace {n : ℕ} (hn : 2 ≤ n) :
    shiftedPoissonWitness n (halfSpacePoint 0 1) ≠
      shiftedPoissonWitness n (halfSpacePoint 0 2) := by
  have hn1 : 1 ≤ n := by omega
  have heval : ∀ s : ℝ, 0 < s →
      shiftedPoissonWitness n (halfSpacePoint 0 s) =
        2 / ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (s + 1) ^ (n - 1)) := fun s hs ↦ by
    have hs1 : 0 < s + 1 := by linarith
    have hsum : halfSpacePoint (0 : EuclideanSpace ℝ (Fin (n - 1))) s + lastBasisVec n =
        halfSpacePoint 0 (s + 1) := by rw [lastBasisVec_def, ← halfSpacePoint_add, add_zero]
    rw [shiftedPoissonWitness_of_one_le hn1, hsum, TauCeti.halfSpacePoissonKernel_eq_div,
      inner_lastBasisVec_left hn1, lastCoord_halfSpacePoint hn1, zero_sub, norm_neg,
      norm_zero_halfSpacePoint hn1, abs_of_pos hs1,
      show (s + 1) ^ n = (s + 1) ^ (n - 1) * (s + 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]]
    have hω_ne := (TauCeti.volume_real_unitBall_pos n).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hs1.ne', hω_ne, hn_ne]
  rw [heval 1 one_pos, heval 2 two_pos]
  norm_num only
  have hω_pos := TauCeti.volume_real_unitBall_pos n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_lt : (2 : ℝ) ^ (n - 1) < (3 : ℝ) ^ (n - 1) :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  exact (div_lt_div_of_pos_left two_pos (by positivity)
    (mul_lt_mul_of_pos_left hpow_lt (mul_pos hn_pos hω_pos))).ne'

/-- For `1 ≤ n`, `shiftedPoissonWitness n` is harmonic on a neighborhood of `upperHalfSpace n`. -/
theorem harmonicOnNhd_shiftedPoissonWitness {n : ℕ} (hn : 1 ≤ n) :
    HarmonicOnNhd (shiftedPoissonWitness n) (upperHalfSpace n) :=
  (harmonicOnNhd_shiftedPoissonWitness_gt_neg_one hn).mono fun _ hx ↦ by
    rw [Set.mem_ofPred_eq]; linarith [mem_upperHalfSpace_iff.mp hx]

/-- For `1 ≤ n`, `shiftedPoissonWitness n` is continuous on `closure (upperHalfSpace n)`. -/
theorem continuousOn_shiftedPoissonWitness_closure {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (shiftedPoissonWitness n) (closure (upperHalfSpace n)) :=
  ((harmonicOnNhd_shiftedPoissonWitness_gt_neg_one hn).mono fun x hx ↦ by
    rw [Set.mem_ofPred_eq]
    rw [closure_upperHalfSpace hn, mem_closedUpperHalfSpace_iff] at hx
    linarith).contDiffOn.continuousOn

/-- `shiftedPoissonWitness n` is bounded on `upperHalfSpace n`. -/
theorem isBounded_shiftedPoissonWitness_upperHalfSpace (n : ℕ) :
    Bornology.IsBounded (shiftedPoissonWitness n '' upperHalfSpace n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩; simp [shiftedPoissonWitness_def]
  · refine Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨2 ^ n / ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact abs_shiftedPoissonWitness_le_of_neg_half_le hn
      (by linarith [mem_upperHalfSpace_iff.mp hx])

/-- For `1 ≤ n` and `α ∈ (0, 1)`, `shiftedPoissonWitness n` satisfies a global `α`-Hölder bound on
`closedUpperHalfSpace n` with a strictly positive constant. -/
theorem exists_holder_bounds_shiftedPoissonWitness {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
      |shiftedPoissonWitness n x - shiftedPoissonWitness n y| ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨L, hL0, hLip⟩ := lipschitz_closedUpperHalfSpace_shiftedPoissonWitness hn
  set B : ℝ := 2 ^ n / ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  have hB_pos : 0 < B := by have := TauCeti.volume_real_unitBall_pos n; positivity
  refine ⟨L + 2 * B, by linarith, fun x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.zero_rpow hα.1.ne']
  set d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne
  have hd_rpow_nonneg : 0 ≤ d ^ α := Real.rpow_nonneg hd_pos.le α
  rcases le_or_gt d 1 with hd1 | hd1
  · have hd_le : d ≤ d ^ α := by
      conv_lhs => rw [← Real.rpow_one d]
      exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hα.2.le
    exact (hLip x hx y hy).trans ((mul_le_mul_of_nonneg_left hd_le hL0).trans
      (mul_le_mul_of_nonneg_right (by linarith) hd_rpow_nonneg))
  · have h1_le : 1 ≤ d ^ α := Real.one_le_rpow hd1.le hα.1.le
    have hx_le := abs_shiftedPoissonWitness_le_of_neg_half_le hn (y := x)
      (by linarith [mem_closedUpperHalfSpace_iff.mp hx])
    have hy_le := abs_shiftedPoissonWitness_le_of_neg_half_le hn (y := y)
      (by linarith [mem_closedUpperHalfSpace_iff.mp hy])
    exact (abs_sub _ _).trans ((by linarith : _ ≤ 2 * B).trans
      ((by nlinarith : 2 * B ≤ 2 * B * d ^ α).trans
        (mul_le_mul_of_nonneg_right (by linarith) hd_rpow_nonneg)))

/-- For `2 ≤ n` and any `α : ℝ`, the interior `α`-Hölder seminorm of `shiftedPoissonWitness n` is
strictly positive. -/
theorem halfSpaceHolderSeminorm1_shiftedPoissonWitness_pos {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    0 < halfSpaceHolderSeminorm1 n α (shiftedPoissonWitness n) := by
  have hn1 : 1 ≤ n := by omega
  let p : EuclideanSpace ℝ (Fin n) := halfSpacePoint 0 1
  let q : EuclideanSpace ℝ (Fin n) := halfSpacePoint 0 2
  have hp : p ∈ upperHalfSpace n := (halfSpacePoint_mem_upperHalfSpace_iff hn1).mpr one_pos
  have hq : q ∈ upperHalfSpace n := (halfSpacePoint_mem_upperHalfSpace_iff hn1).mpr two_pos
  have hpq : p ≠ q := fun h ↦ by simpa [p, q, hn1] using congrArg lastCoord h
  have hpos : 0 < ENNReal.ofReal
      (‖shiftedPoissonWitness n p - shiftedPoissonWitness n q‖ / ‖p - q‖ ^ α) :=
    ENNReal.ofReal_pos.mpr (div_pos
      (norm_sub_pos_iff.mpr (shiftedPoissonWitness_ne_on_upperHalfSpace hn))
      (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hpq) α))
  rw [halfSpaceHolderSeminorm1_def]
  exact hpos.trans_le (le_iSup_of_le p (le_iSup_of_le hp
    (le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le hpq le_rfl)))))

/-- **Joint intended-domain non-vacuity verification**: for every dimension `2 ≤ n` and every
exponent `α ∈ (0, 1)`, `shiftedPoissonWitness n` is a non-constant bounded harmonic function on
`upperHalfSpace n`, continuous on `closure (upperHalfSpace n)`, with strictly positive finite
`halfSpaceHolderSeminorm1`, simultaneously satisfying the interior Hölder condition `(H1)`, the
boundary modulus Hölder condition `(H2)`, the vertical modulus Hölder condition `(H3)`, the signed
boundary Hölder condition, and the one-sided vertical Hölder condition. -/
theorem joint_nonvacuity_shiftedPoissonWitness {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let W := shiftedPoissonWitness n
    HarmonicOnNhd W (upperHalfSpace n) ∧
    ContinuousOn W (closure (upperHalfSpace n)) ∧
    Bornology.IsBounded (W '' upperHalfSpace n) ∧
    W (halfSpacePoint 0 1) ≠ W (halfSpacePoint 0 2) ∧
    (0 < halfSpaceHolderSeminorm1 n α W ∧ halfSpaceHolderSeminorm1 n α W < ⊤) ∧
    (∃ C₁ : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
      |W x - W y| ≤ C₁ * ‖x - y‖ ^ α) ∧
    (∃ C₂ : ℝ, ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |(|W (halfSpacePoint x' 0)| - |W (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α) ∧
    (∃ C₃ : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
      |(|W (halfSpacePoint x' xn)| - |W (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α) ∧
    (∃ C : ℝ, ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |W (halfSpacePoint x' 0) - W (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α) ∧
    (∃ C : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |W (halfSpacePoint x' xn) - W (halfSpacePoint x' yn)| ≤ C * yn ^ α) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨C, hC_pos, hC⟩ := exists_holder_bounds_shiftedPoissonWitness hn1 hα
  have h1 : ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
      |shiftedPoissonWitness n x - shiftedPoissonWitness n y| ≤ C * ‖x - y‖ ^ α :=
    fun x hx y hy ↦ hC x (upperHalfSpace_subset_closedUpperHalfSpace n hx)
      y (upperHalfSpace_subset_closedUpperHalfSpace n hy)
  have hsem_lt : halfSpaceHolderSeminorm1 n α (shiftedPoissonWitness n) < ⊤ :=
    ((halfSpaceHolderSeminorm1_le_ofReal_iff hC_pos.le).mpr fun x hx y hy ↦ by
      simpa only [Real.norm_eq_abs] using h1 x hx y hy).trans_lt ENNReal.ofReal_lt_top
  have hbdy_signed : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |shiftedPoissonWitness n (halfSpacePoint x' 0) -
        shiftedPoissonWitness n (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α := fun x' y' ↦ by
    have hx' : halfSpacePoint x' 0 ∈ closedUpperHalfSpace n :=
      (halfSpacePoint_mem_closedUpperHalfSpace_iff hn1).mpr le_rfl
    have hy' : halfSpacePoint y' 0 ∈ closedUpperHalfSpace n :=
      (halfSpacePoint_mem_closedUpperHalfSpace_iff hn1).mpr le_rfl
    have h := hC _ hx' _ hy'
    rwa [← dist_eq_norm, dist_halfSpacePoint_zero, dist_eq_norm] at h
  have hvert_mod : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
      |(|shiftedPoissonWitness n (halfSpacePoint x' xn)| -
        |shiftedPoissonWitness n (halfSpacePoint x' 0)|)| ≤ C * xn ^ α := fun x' xn hxn ↦ by
    have hx1 : halfSpacePoint x' xn ∈ closedUpperHalfSpace n :=
      (halfSpacePoint_mem_closedUpperHalfSpace_iff hn1).mpr hxn.le
    have hx0 : halfSpacePoint x' 0 ∈ closedUpperHalfSpace n :=
      (halfSpacePoint_mem_closedUpperHalfSpace_iff hn1).mpr le_rfl
    refine (abs_abs_sub_abs_le _ _).trans ((hC _ hx1 _ hx0).trans_eq ?_)
    rw [← dist_eq_norm, dist_halfSpacePoint_same_fst hn1, sub_zero, abs_of_pos hxn]
  have hvert_signed : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
      0 < xn → xn < yn →
        |shiftedPoissonWitness n (halfSpacePoint x' xn) -
          shiftedPoissonWitness n (halfSpacePoint x' yn)| ≤ C * yn ^ α :=
    fun x' xn yn hxn hlt ↦ by
      have hx1 : halfSpacePoint x' xn ∈ closedUpperHalfSpace n :=
        (halfSpacePoint_mem_closedUpperHalfSpace_iff hn1).mpr hxn.le
      have hy1 : halfSpacePoint x' yn ∈ closedUpperHalfSpace n :=
        (halfSpacePoint_mem_closedUpperHalfSpace_iff hn1).mpr (hxn.trans hlt).le
      refine (hC _ hx1 _ hy1).trans ?_
      rw [← dist_eq_norm, dist_halfSpacePoint_same_fst hn1, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hlt.le) (by linarith) hα.1.le) hC_pos.le
  exact ⟨harmonicOnNhd_shiftedPoissonWitness hn1,
    continuousOn_shiftedPoissonWitness_closure hn1,
    isBounded_shiftedPoissonWitness_upperHalfSpace n,
    shiftedPoissonWitness_ne_on_upperHalfSpace hn,
    ⟨halfSpaceHolderSeminorm1_shiftedPoissonWitness_pos hn α, hsem_lt⟩,
    ⟨C, h1⟩,
    ⟨C, fun x' y' ↦ (abs_abs_sub_abs_le _ _).trans (hbdy_signed x' y')⟩,
    ⟨C, hvert_mod⟩,
    ⟨C, hbdy_signed⟩,
    ⟨C, hvert_signed⟩⟩

end Papers.arxiv_2501_15315
