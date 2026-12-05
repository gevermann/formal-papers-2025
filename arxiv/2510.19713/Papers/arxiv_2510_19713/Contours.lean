module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra Akbulut, Ilmar Gahramanov, Anıl
   Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım, "Bailey chain approach to 2d
   $\mathcal{N}=(0,2)$ dualities", arXiv:2510.19713 (v1), https://arxiv.org/abs/2510.19713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Meromorphic.Order
public import Papers.arxiv_2510_19713.Defs
public import TauCeti.Analysis.Contour.Cycle.Circle
import PaperLib.NumberTheory.QSeries.ThetaIdentities

/-!
# Product Bridge, Local Theta Order, and Separating Contours

This module bridges `TauCeti.qPochhammerInf` and `TauCeti.qTheta` to the infinite products in
`arXiv:2510.19713v1` (`main.tex:109–110`), develops analyticity, derivative, and simple-zero
meromorphic-order lemmas for shifted `TauCeti.qTheta` factors away from `0`, and constructs the
explicit annulus and multi-circle separating contour cycles satisfying `IsPositivePoleCycle`:

1. **Infinite-product bridge (`main.tex:109–110`)**: `qPochhammerInf_eq_tprod_nat` and
   `qTheta_eq_paper_def` identify `TauCeti.qPochhammerInf` and `TauCeti.qTheta` with the exact
   infinite products $\prod_{i=0}^\infty (1 - z q^i)$ and $(z; q)_\infty (q z^{-1}; q)_\infty$.
2. **Local theta derivatives and meromorphic order**: `analyticAt_qTheta_mul`,
   `analyticAt_qTheta_mul_inv`, `deriv_qTheta_mul_ne_zero_of_eq_zpow`,
   `meromorphicOrderAt_qTheta_mul_eq_one`, `deriv_qTheta_mul_inv_at_self`,
   `meromorphicOrderAt_qTheta_mul_inv_eq_one`, `qTheta_q_mul_inv`, and `qTheta_inv_sq_mul_q`.
3. **Explicit separating contours**: `annulusCycle` and `fourCircleCycle` satisfy
   `IsPositivePoleCycle` (`isPositivePoleCycle_annulus`, `isPositivePoleCycle_fourCircle`, and
   `exists_fourCircleCycle_isPositivePoleCycle`).

## Main declarations

* `Papers.arxiv_2510_19713.qPochhammerInf_eq_tprod_nat`, `qTheta_eq_paper_def`
* `Papers.arxiv_2510_19713.annulusCycle`, `fourCircleCycle`
* `Papers.arxiv_2510_19713.isPositivePoleCycle_annulus`, `isPositivePoleCycle_fourCircle`,
  `exists_fourCircleCycle_isPositivePoleCycle`

## Source correspondence

* `main.tex` (`arXiv:2510.19713v1`), Section 1, lines 101–111:
  - Lines 109–110: `qPochhammerInf_eq_tprod_nat`, `qTheta_eq_paper_def`.
  - Lines 101–107: `annulusCycle`, `fourCircleCycle`,
    `isPositivePoleCycle_annulus`, `isPositivePoleCycle_fourCircle`,
    `exists_fourCircleCycle_isPositivePoleCycle`.

## Formalization Notes

None in this module; the contour $\oint$ in `\eqref{decorationequation}` is realized concretely by
`annulusCycle` and `fourCircleCycle`.
-/

public section

open Complex Filter Topology Metric Set

namespace Papers.arxiv_2510_19713

/-! ### Infinite-product bridge for $(z; q)_\infty$ and $\theta(z; q)$ (`main.tex:109–110`) -/

section ProductBridge

/-- Identification $(z; q)_\infty = \prod_{i=0}^\infty (1 - z q^i)$ (`main.tex:109`) for
`‖q‖ < 1` in any complete normed field. -/
theorem qPochhammerInf_eq_tprod_nat {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    TauCeti.qPochhammerInf z q = ∏' i : ℕ, (1 - z * q ^ i) := by
  have hm : Multipliable fun i : ℕ ↦ 1 - z * q ^ (i + 1) := by
    simpa [mul_comm z] using TauCeti.multipliable_one_sub_pow_mul hq z
  have hsh := tprod_eq_zero_mul' (f := fun i : ℕ ↦ 1 - z * q ^ i)
    (by simpa [pow_succ'] using hm)
  rw [TauCeti.qPochhammerInf_def, hsh]
  simp [pow_succ', mul_comm z]

/-- Exact agreement of `TauCeti.qTheta q z` with the paper's defining product
$(z; q)_\infty (q z^{-1}; q)_\infty = \bigl(\prod_{i=0}^\infty (1 - z q^i)\bigr)
\bigl(\prod_{i=0}^\infty (1 - q z^{-1} q^i)\bigr)$ (`main.tex:109`). -/
theorem qTheta_eq_paper_def {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    TauCeti.qTheta q z =
      (∏' i : ℕ, (1 - z * q ^ i)) * ∏' i : ℕ, (1 - q * z⁻¹ * q ^ i) := by
  rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq z, qPochhammerInf_eq_tprod_nat hq z,
    qPochhammerInf_eq_tprod_nat hq (q * z⁻¹)]

end ProductBridge

/-! ### Local theta analyticity, derivatives, and meromorphic order at integral powers of $q$ -/

section ThetaLocal

/-- Analyticity of `z ↦ TauCeti.qTheta q (c * z)` at `z₀ ≠ 0` for `‖q‖ < 1` and `c ≠ 0`. -/
theorem analyticAt_qTheta_mul {q : ℂ} (hq : ‖q‖ < 1) {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : z₀ ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ TauCeti.qTheta q (c * z)) z₀ :=
  ((TauCeti.differentiableOn_qTheta hq).analyticAt
    (isOpen_compl_singleton.mem_nhds (mul_ne_zero hc hz₀))).comp
      (analyticAt_const.mul analyticAt_id)

/-- Analyticity of `z ↦ TauCeti.qTheta q (c * z⁻¹)` at `z₀ ≠ 0` for `‖q‖ < 1` and `c ≠ 0`. -/
theorem analyticAt_qTheta_mul_inv {q : ℂ} (hq : ‖q‖ < 1) {c z₀ : ℂ} (hc : c ≠ 0)
    (hz₀ : z₀ ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ TauCeti.qTheta q (c * z⁻¹)) z₀ := by
  have hf : AnalyticAt ℂ (TauCeti.qTheta q) (c * z₀⁻¹) :=
    (TauCeti.differentiableOn_qTheta hq).analyticAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero hc (inv_ne_zero hz₀)))
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ c * z⁻¹) z₀ :=
    analyticAt_const.mul (analyticAt_id.inv hz₀)
  exact AnalyticAt.comp hf hg

private lemma hasDerivAt_qTheta_mul_at_one {q : ℂ} (hq : ‖q‖ < 1) {u z₀ : ℂ}
    (huz : u * z₀ = 1) :
    HasDerivAt (fun z : ℂ ↦ TauCeti.qTheta q (u * z))
      (-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * u) z₀ := by
  have hlin : HasDerivAt (fun z : ℂ ↦ u * z) u z₀ := by
    simpa using (hasDerivAt_id z₀).const_mul u
  exact (TauCeti.hasDerivAt_qTheta_one hq).comp_of_eq z₀ hlin huz.symm

/-- Nonvanishing of the derivative of `z ↦ TauCeti.qTheta q (c * z)` at a zero `c * z₀ = q ^ k`. -/
theorem deriv_qTheta_mul_ne_zero_of_eq_zpow {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : z₀ ≠ 0) (k : ℤ) (hk : c * z₀ = q ^ k) :
    deriv (fun z : ℂ ↦ TauCeti.qTheta q (c * z)) z₀ ≠ 0 := by
  let u : ℂ := q ^ (-k) * c
  have hu : u ≠ 0 := mul_ne_zero (zpow_ne_zero (-k) hq0) hc
  have huz : u * z₀ = 1 := by
    dsimp only [u]
    rw [mul_assoc, hk, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k hq0)]
  let φ : ℂ → ℂ := fun z ↦
    (-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2)) * (u * z) ^ (-k)
  have hφ_diff : DifferentiableAt ℂ φ z₀ := by
    refine DifferentiableAt.const_mul ?_ _
    exact (differentiableAt_id.const_mul u).zpow (by simp [huz])
  have hφ_ne : φ z₀ ≠ 0 := by
    dsimp only [φ]
    rw [huz, one_zpow, mul_one]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hq0)
  have heq : (fun z : ℂ ↦ TauCeti.qTheta q (c * z)) =ᶠ[𝓝 z₀]
      fun z ↦ φ z * TauCeti.qTheta q (u * z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z (hz : z ≠ 0)
    have hcz : c * z = q ^ k * (u * z) := by
      dsimp only [u]
      rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_mul]
    rw [hcz, TauCeti.qTheta_zpow_mul hq1 hq0 (mul_ne_zero hu hz) k]
  have hmul : HasDerivAt (fun z ↦ φ z * TauCeti.qTheta q (u * z))
      (deriv φ z₀ * TauCeti.qTheta q (u * z₀) +
        φ z₀ * (-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * u)) z₀ :=
    hφ_diff.hasDerivAt.mul (hasDerivAt_qTheta_mul_at_one hq1 huz)
  rw [huz, TauCeti.qTheta_one, mul_zero, zero_add] at hmul
  rw [(hmul.congr_of_eventuallyEq heq).deriv]
  exact mul_ne_zero hφ_ne (mul_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1))) hu)

/-- Simple-zero meromorphic order of `z ↦ TauCeti.qTheta q (c * z)` at `c * z₀ = q ^ k`. -/
theorem meromorphicOrderAt_qTheta_mul_eq_one {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : z₀ ≠ 0) (k : ℤ) (hk : c * z₀ = q ^ k) :
    meromorphicOrderAt (fun z : ℂ ↦ TauCeti.qTheta q (c * z)) z₀ = 1 := by
  have han := analyticAt_qTheta_mul hq1 hc hz₀
  have h0 : TauCeti.qTheta q (c * z₀) = 0 := by
    rw [hk, TauCeti.qTheta_zpow_eq_zero hq1 hq0 k]
  have hd := deriv_qTheta_mul_ne_zero_of_eq_zpow hq0 hq1 hc hz₀ k hk
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd]
  simp

private lemma eventually_qTheta_mul_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : z₀ ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, TauCeti.qTheta q (c * z) ≠ 0 := by
  by_cases hzero : TauCeti.qTheta q (c * z₀) = 0
  · obtain ⟨k, hk⟩ := (TauCeti.qTheta_eq_zero_iff hq1 (mul_ne_zero hc hz₀)).mp hzero
    have hord := meromorphicOrderAt_qTheta_mul_eq_one hq0 hq1 hc hz₀ k hk
    have han := analyticAt_qTheta_mul hq1 hc hz₀
    exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero han.meromorphicAt).mp
      (by rw [hord]; decide)
  · exact ((analyticAt_qTheta_mul hq1 hc hz₀).continuousAt.eventually_ne hzero).filter_mono
      nhdsWithin_le_nhds

/-- Derivative of `z ↦ TauCeti.qTheta q (c * z⁻¹)` at `z = c`. -/
theorem deriv_qTheta_mul_inv_at_self {q c : ℂ} (hq1 : ‖q‖ < 1) (hc : c ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ TauCeti.qTheta q (c * z⁻¹))
      (c⁻¹ * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) c := by
  have hinv : HasDerivAt (fun z : ℂ ↦ c * z⁻¹) (-c⁻¹) c := by
    have h := (hasDerivAt_inv hc).const_mul c
    convert h using 1
    field_simp [hc]
  have hc1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have hcomp := (TauCeti.hasDerivAt_qTheta_one hq1).comp_of_eq c hinv hc1.symm
  rw [show c⁻¹ * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 =
      -(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * -c⁻¹ by ring]
  exact hcomp

/-- Simple-zero meromorphic order of `z ↦ TauCeti.qTheta q (c * z⁻¹)` at `c * z₀⁻¹ = q ^ k`. -/
theorem meromorphicOrderAt_qTheta_mul_inv_eq_one {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : z₀ ≠ 0) (k : ℤ) (hk : c * z₀⁻¹ = q ^ k) :
    meromorphicOrderAt (fun z : ℂ ↦ TauCeti.qTheta q (c * z⁻¹)) z₀ = 1 := by
  have han := analyticAt_qTheta_mul_inv hq1 hc hz₀
  have h0 : TauCeti.qTheta q (c * z₀⁻¹) = 0 := by
    rw [hk, TauCeti.qTheta_zpow_eq_zero hq1 hq0 k]
  have hinv : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-(z₀ ^ 2)⁻¹) z₀ := hasDerivAt_inv hz₀
  have hmul : deriv (fun z : ℂ ↦ TauCeti.qTheta q (c * z⁻¹)) z₀ ≠ 0 := by
    have hcomp := (analyticAt_qTheta_mul hq1 hc (inv_ne_zero hz₀)).differentiableAt.hasDerivAt.comp
      z₀ hinv
    have hderiv_mul : deriv (fun w : ℂ ↦ TauCeti.qTheta q (c * w)) z₀⁻¹ ≠ 0 :=
      deriv_qTheta_mul_ne_zero_of_eq_zpow hq0 hq1 hc (inv_ne_zero hz₀) k hk
    rw [show (fun z : ℂ ↦ TauCeti.qTheta q (c * z⁻¹)) =
        (fun w : ℂ ↦ TauCeti.qTheta q (c * w)) ∘ (fun z : ℂ ↦ z⁻¹) from rfl, hcomp.deriv]
    exact mul_ne_zero hderiv_mul (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hz₀)))
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hmul]
  simp

private lemma eventually_qTheta_mul_inv_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : z₀ ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, TauCeti.qTheta q (c * z⁻¹) ≠ 0 := by
  by_cases hzero : TauCeti.qTheta q (c * z₀⁻¹) = 0
  · obtain ⟨k, hk⟩ :=
      (TauCeti.qTheta_eq_zero_iff hq1 (mul_ne_zero hc (inv_ne_zero hz₀))).mp hzero
    have hord := meromorphicOrderAt_qTheta_mul_inv_eq_one hq0 hq1 hc hz₀ k hk
    have han := analyticAt_qTheta_mul_inv hq1 hc hz₀
    exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero han.meromorphicAt).mp
      (by rw [hord]; decide)
  · exact ((analyticAt_qTheta_mul_inv hq1 hc hz₀).continuousAt.eventually_ne hzero).filter_mono
      nhdsWithin_le_nhds

/-- Inverse quasi-periodicity $\theta_q(q^{-1} w) = -q^{-1} w\,\theta_q(w)$ for
`0 < ‖q‖ < 1` and `w ≠ 0`. -/
theorem qTheta_q_mul_inv {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    TauCeti.qTheta q (q⁻¹ * w) = -q⁻¹ * w * TauCeti.qTheta q w := by
  have hmul : q * (q⁻¹ * w) = w := by field_simp [hq0]
  have h := TauCeti.qTheta_mul_left hq1 hq0 (mul_ne_zero (inv_ne_zero hq0) hw)
  rw [hmul, mul_inv, inv_inv] at h
  have hne : -(q * w⁻¹) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hq0 (inv_ne_zero hw))
  apply mul_left_cancel₀ hne
  calc -(q * w⁻¹) * TauCeti.qTheta q (q⁻¹ * w)
      = TauCeti.qTheta q w := h.symm
    _ = -(q * w⁻¹) * (-q⁻¹ * w * TauCeti.qTheta q w) := by
        field_simp [hq0, hw]

/-- Quasi-periodicity for $\theta_q((q z)^{-2}) = q^{-3} z^{-4} \theta_q(z^{-2})$. -/
theorem qTheta_inv_sq_mul_q {q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz : z ≠ 0) :
    TauCeti.qTheta q ((q * z)⁻¹ ^ 2) =
      q ^ (-3 : ℤ) * z ^ (-4 : ℤ) * TauCeti.qTheta q (z⁻¹ ^ 2) := by
  have harg : (q * z)⁻¹ ^ 2 = q ^ (-2 : ℤ) * z⁻¹ ^ 2 := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    ring
  rw [harg, TauCeti.qTheta_zpow_mul hq1 hq0 (pow_ne_zero 2 (inv_ne_zero hz)) (-2)]
  have hsign : (-1 : ℂ) ^ (-2 : ℤ) = 1 := by norm_num
  have hqexp : -((-2 : ℤ) * (-2 - 1) / 2) = (-3 : ℤ) := by norm_num
  have hzexp : (z⁻¹ ^ 2) ^ (-(-2 : ℤ)) = z ^ (-4 : ℤ) := by
    rw [show -(-2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
    ring
  rw [hsign, one_mul, hqexp, hzexp]

end ThetaLocal

/-! ### Explicit separating contours: annulus and multi-circle cycles -/

section Contours

/-- Annulus contour cycle `circleCycle 0 r₂ - circleCycle 0 r₁` enclosing
`{z | r₁ < ‖z‖ < r₂}`. -/
noncomputable def annulusCycle (r₁ r₂ : ℝ) : TauCeti.Contour.Cycle :=
  TauCeti.Contour.circleCycle 0 r₂ - TauCeti.Contour.circleCycle 0 r₁

/-- Defining formula for `annulusCycle`. -/
theorem annulusCycle_def (r₁ r₂ : ℝ) :
    annulusCycle r₁ r₂ = TauCeti.Contour.circleCycle 0 r₂ - TauCeti.Contour.circleCycle 0 r₁ := by
  rfl

/-- Multi-circle contour cycle `∑ i, circleCycle (a i) ε` enclosing each `a i` individually. -/
noncomputable def fourCircleCycle {n : ℕ} (a : Fin n → ℂ) (ε : ℝ) : TauCeti.Contour.Cycle :=
  ∑ i : Fin n, TauCeti.Contour.circleCycle (a i) ε

/-- Defining formula for `fourCircleCycle`. -/
theorem fourCircleCycle_def {n : ℕ} (a : Fin n → ℂ) (ε : ℝ) :
    fourCircleCycle a ε = ∑ i : Fin n, TauCeti.Contour.circleCycle (a i) ε := by
  rfl

private lemma norm_zpow_ge_one_of_nonpos {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {k : ℤ} (hk : k ≤ 0) : 1 ≤ ‖q ^ k‖ := by
  have hk_nn : 0 ≤ -k := by omega
  lift -k to ℕ using hk_nn with m hm
  have hk_eq : k = -(m : ℤ) := by omega
  rw [hk_eq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
  exact (one_le_inv₀ (pow_pos hq0 m)).mpr (pow_le_one₀ hq0.le hq1.le)

private lemma norm_zpow_le_of_pos {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {k : ℤ} (hk : 1 ≤ k) : ‖q ^ k‖ ≤ ‖q‖ := by
  lift k to ℕ using (by omega : 0 ≤ k) with m hm
  rw [zpow_natCast, norm_pow]
  have hm1 : 1 ≤ m := by omega
  calc ‖q‖ ^ m ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm1
    _ = ‖q‖ := pow_one _

/-- If `0 < ‖q‖ < 1`, `0 < r₁ < r₂ < 1`, every pole `a i` lies strictly in the annulus
`r₁ < ‖a i‖ < r₂`, and `‖q‖ < r₁ * ‖a i‖` for all `i`, then `annulusCycle r₁ r₂` is a
positive-pole separating cycle for `a`. -/
theorem isPositivePoleCycle_annulus {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {n : ℕ} {a : Fin n → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
    (ha_lo : ∀ i, r₁ < ‖a i‖) (ha_hi : ∀ i, ‖a i‖ < r₂)
    (hq_sep : ∀ i, ‖q‖ < r₁ * ‖a i‖) :
    IsPositivePoleCycle q a (annulusCycle r₁ r₂) := by
  let r₀ : ℝ := (Finset.univ : Finset (Fin n)).fold max (r₁ / 2) (fun i ↦ ‖q‖ / ‖a i‖)
  have hr₀_ge : r₁ / 2 ≤ r₀ := by
    dsimp only [r₀]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.fold_insert hj]; exact le_trans ih (le_max_right _ _)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos hr₁) hr₀_ge
  have hr₀_lt : r₀ < r₁ := by
    dsimp only [r₀]
    have hfold : ∀ s : Finset (Fin n), s.fold max (r₁ / 2) (fun i ↦ ‖q‖ / ‖a i‖) < r₁ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using half_lt_self hr₁
      | insert j s hj ih =>
        rw [Finset.fold_insert hj]
        exact max_lt ((div_lt_iff₀ (hr₁.trans (ha_lo j))).mpr
          (by simpa [mul_comm] using hq_sep j)) ih
    exact hfold Finset.univ
  have hr₀_mem : ∀ j, ‖q‖ / ‖a j‖ ≤ r₀ := by
    intro j
    have hmem : ∀ s : Finset (Fin n), j ∈ s →
        ‖q‖ / ‖a j‖ ≤ s.fold max (r₁ / 2) (fun i ↦ ‖q‖ / ‖a i‖) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | insert k s hk ih =>
        rw [Finset.fold_insert hk]
        rcases Finset.mem_insert.mp hs with rfl | hks
        · exact le_max_left _ _
        · exact le_trans (ih hks) (le_max_right _ _)
    exact hmem Finset.univ (Finset.mem_univ j)
  let U : Set ℂ := {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}
  rw [isPositivePoleCycle_def]
  refine ⟨U, ?_⟩
  rw [isPositivePoleCycleOn_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_Ioo.preimage continuous_norm
  · simp only [U, Set.mem_ofPred_eq, norm_zero, not_and]
    intro h
    linarith [hr₀_pos]
  · rw [TauCeti.Contour.Cycle.isIn_iff, annulusCycle_def, sub_eq_add_neg]
    refine (TauCeti.Contour.Cycle.trace_add_subset _ _).trans (Set.union_subset ?_ ?_)
    · rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (hr₁.trans hr₁₂)]
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact ⟨by linarith, by linarith⟩
    · rw [TauCeti.Contour.Cycle.trace_neg, TauCeti.Contour.Cycle.trace_circleCycle,
        abs_of_pos hr₁]
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact ⟨by linarith, by linarith⟩
  · rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro z hzU
    simp only [U, Set.mem_ofPred_eq, not_and_or, not_lt] at hzU
    rw [annulusCycle_def, map_sub]
    rcases hzU with hz_le | hz_ge
    · rw [TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by rw [dist_zero_right]; linarith),
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by rw [dist_zero_right]; linarith), sub_self]
    · rw [TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
          (hr₁.trans hr₁₂).le (by rw [dist_zero_right]; linarith),
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
          hr₁.le (by rw [dist_zero_right]; linarith), sub_self]
  · intro i
    refine ⟨⟨hr₀_lt.trans (ha_lo i), (ha_hi i).trans hr₂⟩, ?_, ?_⟩
    · intro htr
      rw [annulusCycle_def, sub_eq_add_neg] at htr
      rcases TauCeti.Contour.Cycle.trace_add_subset _ _ htr with h2 | h1
      · rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (hr₁.trans hr₁₂),
          Metric.mem_sphere, dist_zero_right] at h2
        linarith [ha_hi i]
      · rw [TauCeti.Contour.Cycle.trace_neg, TauCeti.Contour.Cycle.trace_circleCycle,
          abs_of_pos hr₁, Metric.mem_sphere, dist_zero_right] at h1
        linarith [ha_lo i]
    · rw [annulusCycle_def, map_sub,
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by rw [dist_zero_right]; exact ha_hi i),
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
          hr₁.le (by rw [dist_zero_right]; exact ha_lo i),
        sub_zero]
  · intro z hzU hprod
    obtain ⟨j, -, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod
    have hz_ne : z ≠ 0 := by
      intro hz0
      subst hz0
      simp only [U, Set.mem_ofPred_eq, norm_zero] at hzU
      linarith [hr₀_pos]
    have haj_ne : a j ≠ 0 := norm_pos_iff.mp (hr₁.trans (ha_lo j))
    have haj_lt : ‖a j‖ < 1 := (ha_hi j).trans hr₂
    rw [thetaShiftPm_def, mul_eq_zero] at hj0
    rcases hj0 with hj1 | hj2
    · obtain ⟨k, hk⟩ := (TauCeti.qTheta_eq_zero_iff hq1 (mul_ne_zero haj_ne hz_ne)).mp hj1
      have hz_eq : z = (a j)⁻¹ * q ^ k := by
        rw [← hk]; field_simp [haj_ne]
      have hzn : ‖z‖ = ‖q ^ k‖ / ‖a j‖ := by
        rw [hz_eq, norm_mul, norm_inv, inv_mul_eq_div]
      rcases le_or_gt k 0 with hk0 | hk0
      · have h1 : 1 ≤ ‖z‖ := by
          rw [hzn, le_div_iff₀ (norm_pos_iff.mpr haj_ne), one_mul]
          exact le_trans haj_lt.le (norm_zpow_ge_one_of_nonpos hq0 hq1 hk0)
        linarith [hzU.2]
      · have h2 : ‖z‖ ≤ r₀ := by
          rw [hzn]
          exact (div_le_div_of_nonneg_right (norm_zpow_le_of_pos hq0 hq1 hk0)
            (norm_nonneg _)).trans (hr₀_mem j)
        linarith [hzU.1]
    · obtain ⟨k, hk⟩ :=
        (TauCeti.qTheta_eq_zero_iff hq1 (mul_ne_zero haj_ne (inv_ne_zero hz_ne))).mp hj2
      have hqne : q ≠ 0 := norm_pos_iff.mp hq0
      have hz_eq : z = a j * q ^ (-k) := by
        rw [zpow_neg, ← hk]
        field_simp [hz_ne]
      rcases lt_trichotomy (-k) 0 with hm | hm | hm
      · have hpos : 1 ≤ k := by omega
        have h1 : 1 ≤ ‖z‖ := by
          rw [hz_eq, zpow_neg, norm_mul, norm_inv, ← div_eq_mul_inv,
            le_div_iff₀ (norm_pos_iff.mpr (zpow_ne_zero k hqne)), one_mul]
          have hqk : ‖q ^ k‖ ≤ ‖q‖ := norm_zpow_le_of_pos hq0 hq1 hpos
          have hqa : ‖q‖ < ‖a j‖ := by
            have := hq_sep j
            nlinarith [ha_lo j, ha_hi j, hr₂]
          exact hqk.trans hqa.le
        linarith [hzU.2]
      · have hk0 : k = 0 := by omega
        rw [hk0, neg_zero, zpow_zero, mul_one] at hz_eq
        exact ⟨j, hz_eq.symm⟩
      · have h2 : ‖z‖ ≤ r₀ := by
          rw [hz_eq, norm_mul]
          have hm1 : 1 ≤ -k := by omega
          have hqle : ‖q ^ (-k)‖ ≤ ‖q‖ := norm_zpow_le_of_pos hq0 hq1 hm1
          have hqa : ‖a j‖ * ‖q‖ ≤ ‖q‖ / ‖a j‖ := by
            have hsq : ‖a j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a j), haj_lt]
            rw [le_div_iff₀ (norm_pos_iff.mpr haj_ne)]
            nlinarith [norm_nonneg q]
          exact ((mul_le_mul_of_nonneg_left hqle (norm_nonneg _)).trans hqa).trans (hr₀_mem j)
        linarith [hzU.1]

/-- If `U` is an open subset of `{0}ᶜ` on which
`∏ i, thetaShiftPm q (a i) z = 0 → z ∈ Set.range a`, and the closed `ε`-balls around `a i` lie
in `U` with `ε < dist (a j) (a i)` for `i ≠ j`, then `fourCircleCycle a ε` is a positive-pole
separating cycle on `U`. -/
theorem isPositivePoleCycle_fourCircle {q : ℂ} {n : ℕ} {a : Fin n → ℂ} {U : Set ℂ} {ε : ℝ}
    (hU : IsOpen U) (hU0 : (0 : ℂ) ∉ U) (hε : 0 < ε)
    (hball : ∀ i, Metric.closedBall (a i) ε ⊆ U)
    (hsep : ∀ i j, i ≠ j → ε < dist (a j) (a i))
    (hpoles : ∀ z ∈ U, (∏ i, thetaShiftPm q (a i) z) = 0 → z ∈ Set.range a) :
    IsPositivePoleCycleOn q a (fourCircleCycle a ε) U := by
  rw [isPositivePoleCycleOn_def]
  refine ⟨hU, hU0, ?_, ?_, ?_, hpoles⟩
  · rw [TauCeti.Contour.Cycle.isIn_iff, fourCircleCycle_def]
    refine (TauCeti.Contour.Cycle.trace_sum_subset _ _).trans (Set.iUnion₂_subset fun i _ ↦ ?_)
    rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hε]
    exact Metric.sphere_subset_closedBall.trans (hball i)
  · rw [TauCeti.Contour.Cycle.isNullHomologous_iff, fourCircleCycle_def]
    intro z hzU
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hε.le ?_
    by_contra! hle
    exact hzU (hball i (Metric.mem_closedBall.mpr hle))
  · intro i
    refine ⟨hball i (Metric.mem_closedBall_self hε.le), ?_, ?_⟩
    · intro htr
      rw [fourCircleCycle_def] at htr
      obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.mp (TauCeti.Contour.Cycle.trace_sum_subset _ _ htr)
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hε, Metric.mem_sphere] at hj
      by_cases hij : j = i
      · subst hij; simp only [dist_self] at hj; linarith
      · linarith [hsep j i hij]
    · rw [fourCircleCycle_def, map_sum, Finset.sum_eq_single i]
      · exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hε)
      · intro j _ hji
        exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
          hε.le (hsep j i hji)
      · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Under generic non-collision hypotheses (`0 < ‖q‖ < 1`, `a i ≠ 0`, `a i ≠ a j * q ^ k`,
`a i * a j ≠ q ^ k` for `i ≠ j`), there exists `ε > 0` such that `fourCircleCycle a ε` is a
positive-pole separating cycle. -/
theorem exists_fourCircleCycle_isPositivePoleCycle {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {n : ℕ} {a : Fin n → ℂ} (ha0 : ∀ i, a i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k)
    (hprod : ∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k) :
    ∃ ε > 0, IsPositivePoleCycle q a (fourCircleCycle a ε) := by
  have hlocal : ∀ i : Fin n, ∃ δ > 0,
      Metric.ball (a i) δ ⊆ ({0}ᶜ : Set ℂ) ∧
      (∀ z ∈ Metric.ball (a i) δ, (∏ j : Fin n, thetaShiftPm q (a j) z) = 0 → z = a i) ∧
      (∀ j ≠ i, ∀ z ∈ Metric.ball (a i) δ, z ∉ Metric.closedBall (a j) δ) := by
    intro i
    have hev_prod : ∀ᶠ z in 𝓝[≠] (a i),
        (∏ j : Fin n, thetaShiftPm q (a j) z) ≠ 0 := by
      have hother : ∀ᶠ z in 𝓝 (a i), ∀ j, j ≠ i → thetaShiftPm q (a j) z ≠ 0 := by
        rw [Filter.eventually_all]
        intro j
        by_cases hj : j = i
        · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hj).elim
        · have hne_at : thetaShiftPm q (a j) (a i) ≠ 0 := by
            rw [thetaShiftPm_def, mul_ne_zero_iff]
            refine ⟨(TauCeti.qTheta_eq_zero_iff hq1 (mul_ne_zero (ha0 j) (ha0 i))).not.mpr ?_,
              (TauCeti.qTheta_eq_zero_iff hq1
                (mul_ne_zero (ha0 j) (inv_ne_zero (ha0 i)))).not.mpr ?_⟩
            · push Not; exact fun k hk ↦ hprod j i hj k hk
            · push Not; intro k hk
              exact hsep j i hj k (by rw [← hk]; field_simp [ha0 i])
          have hcont : ContinuousAt (thetaShiftPm q (a j)) (a i) := by
            have hcont_eq : ContinuousAt (fun z ↦ TauCeti.qTheta q (a j * z) *
                TauCeti.qTheta q (a j * z⁻¹)) (a i) :=
              ((analyticAt_qTheta_mul hq1 (ha0 j) (ha0 i)).mul
                (analyticAt_qTheta_mul_inv hq1 (ha0 j) (ha0 i))).continuousAt
            exact hcont_eq.congr (Eventually.of_forall fun z ↦ (thetaShiftPm_def _ _ _).symm)
          exact (hcont.eventually_ne hne_at).mono fun z hz _ ↦ hz
      have hself1 := eventually_qTheta_mul_ne_zero hq0 hq1 (ha0 i) (ha0 i)
      have hself2 := eventually_qTheta_mul_inv_ne_zero hq0 hq1 (ha0 i) (ha0 i)
      filter_upwards [hother.filter_mono nhdsWithin_le_nhds, hself1, hself2] with z hO h1 h2
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; rw [thetaShiftPm_def]; exact mul_ne_zero h1 h2
      · exact hO j hji
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_prod)
    let rSep : ℝ := (Finset.univ : Finset (Fin n)).fold min ‖a i‖
      (fun j ↦ if j = i then ‖a i‖ else dist (a i) (a j) / 3)
    have hrSep_pos : 0 < rSep := by
      dsimp only [rSep]
      have hfold : ∀ s : Finset (Fin n),
          0 < s.fold min ‖a i‖ (fun j ↦ if j = i then ‖a i‖ else dist (a i) (a j) / 3) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using norm_pos_iff.mpr (ha0 i)
        | insert k s hk ih =>
          rw [Finset.fold_insert hk]
          refine lt_min ?_ ih
          split_ifs with hki
          · exact norm_pos_iff.mpr (ha0 i)
          · have hne : a i ≠ a k := fun h ↦ by
              have h0 := hsep i k (Ne.symm hki) 0
              simp only [zpow_zero, mul_one] at h0
              exact h0 h
            exact div_pos (dist_pos.mpr hne) (by norm_num)
      exact hfold Finset.univ
    let δ : ℝ := min δ₁ rSep
    have hδ : 0 < δ := lt_min hδ₁ hrSep_pos
    have hδ_le_norm : δ ≤ ‖a i‖ := by
      have hle : rSep ≤ ‖a i‖ := by
        dsimp only [rSep]
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert k s hk ih => rw [Finset.fold_insert hk]; exact le_trans (min_le_right _ _) ih
      exact (min_le_right _ _).trans hle
    have hδ_sep : ∀ j ≠ i, δ ≤ dist (a i) (a j) / 3 := by
      intro j hji
      have hmem : ∀ s : Finset (Fin n), j ∈ s →
          s.fold min ‖a i‖ (fun k ↦ if k = i then ‖a i‖ else dist (a i) (a k) / 3) ≤
            dist (a i) (a j) / 3 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp at hs
        | insert k s hk ih =>
          rw [Finset.fold_insert hk]
          rcases Finset.mem_insert.mp hs with rfl | hjs
          · simp [hji]
          · exact le_trans (min_le_right _ _) (ih hjs)
      exact (min_le_right _ _).trans (hmem Finset.univ (Finset.mem_univ j))
    refine ⟨δ, hδ, fun z hz hz0 ↦ ?_, fun z hz hp0 ↦ by_contra fun hne ↦ ?_, ?_⟩
    · rw [Metric.mem_ball, hz0, dist_zero_left] at hz
      linarith [hδ_le_norm]
    · exact hball₁ (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hz)) hne hp0
    · intro j hji z hzi hzj
      rw [Metric.mem_ball] at hzi
      rw [Metric.mem_closedBall] at hzj
      have htri := dist_triangle (a i) z (a j)
      have hle := hδ_sep j hji
      linarith [dist_comm z (a i)]
  choose δ hδ_pos hδ_nz hδ_poles hδ_sep using hlocal
  let ε₀ : ℝ := (Finset.univ : Finset (Fin n)).fold min 1 (fun i ↦ δ i / 2)
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => norm_num
    | insert k s hk ih =>
      rw [Finset.fold_insert hk]
      exact lt_min (half_pos (hδ_pos k)) ih
  have hε₀_le : ∀ i : Fin n, ε₀ ≤ δ i / 2 := by
    intro i
    have hmem : ∀ s : Finset (Fin n), i ∈ s →
        s.fold min 1 (fun j ↦ δ j / 2) ≤ δ i / 2 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | insert k s hk ih =>
        rw [Finset.fold_insert hk]
        rcases Finset.mem_insert.mp hs with rfl | his
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih his)
    exact hmem Finset.univ (Finset.mem_univ i)
  let U : Set ℂ := ⋃ i : Fin n, Metric.ball (a i) (δ i)
  refine ⟨ε₀, hε₀_pos, ?_⟩
  rw [isPositivePoleCycle_def]
  refine ⟨U, ?_⟩
  refine isPositivePoleCycle_fourCircle (isOpen_iUnion fun i ↦ Metric.isOpen_ball) ?_
    hε₀_pos ?_ ?_ ?_
  · simp only [U, Set.mem_iUnion, not_exists]
    intro i h0
    exact hδ_nz i h0 rfl
  · intro i z hz
    rw [Metric.mem_closedBall] at hz
    refine Set.mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩
    linarith [hε₀_le i, hδ_pos i]
  · intro i j hij
    by_contra! hle
    have := hδ_sep j i hij (a j) (Metric.mem_ball_self (hδ_pos j))
    apply this
    rw [Metric.mem_closedBall]
    exact hle.trans (by linarith [hε₀_le j, hδ_pos j])
  · intro z hz hp0
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
    exact ⟨i, (hδ_poles i z hzi hp0).symm⟩

end Contours

end Papers.arxiv_2510_19713
