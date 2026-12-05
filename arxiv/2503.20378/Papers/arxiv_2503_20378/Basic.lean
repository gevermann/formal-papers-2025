module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fradkov, "Estimated optimality
   and robustness of nonlinear adaptive control systems under bounded disturbances",
   arXiv:2503.20378 (v1), https://arxiv.org/abs/2503.20378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.ODE.Gronwall

/-!
# Analytical and spectral helpers for adaptive speed-gradient control

Provides real `limsup` comparison lemmas, the weighted Young inequality needed in the
disturbance-to-goal estimate (`neg_mul_add_mul_rpow_le`), quadratic-form Rayleigh bridges using
`Matrix.IsHermitian.minEigenvalue` / `Matrix.IsHermitian.maxEigenvalue` from
`PaperLib.Analysis.Matrix.HermitianInverse`, exponential-to-`limsup` decay estimates for
differential inequalities on `[0, ∞)` (`le_add_exp_of_hasDerivAt_le`,
`limsup_le_div_of_hasDerivAt_le`), and the square-root linearization bound (`sqrt_add_le_add_div`)
supporting `arXiv:2503.20378v1`.

## Main declarations

* `Papers.«arxiv-2503.20378».limsup_le_of_eventually_le`,
  `Papers.«arxiv-2503.20378».limsup_le_limsup_of_eventually_le`,
  `Papers.«arxiv-2503.20378».sq_limsup_le_limsup_sq`: `limsup` comparison and squaring lemmas.
* `Papers.«arxiv-2503.20378».neg_mul_add_mul_rpow_le`: weighted Young bound
  `-α₀ Q + d α₁ Q^σ ≤ -α₀ (1 - σ) (Q - (d α₁ / α₀)^(1/(1 - σ)))`.
* `Papers.«arxiv-2503.20378».sqrt_add_le_add_div`: `√(p + q) ≤ √p + q / (2 √p)`.
* `Papers.«arxiv-2503.20378».minEigenvalue_mul_norm_sq_le_dotProduct`,
  `Papers.«arxiv-2503.20378».dotProduct_mulVec_le_maxEigenvalue`,
  `Papers.«arxiv-2503.20378».norm_sq_mulVec_le_maxEigenvalue_mul_dotProduct`,
  `Papers.«arxiv-2503.20378».minEigenvalue_mul_dotProduct_inv_mulVec_le`,
  `Papers.«arxiv-2503.20378».norm_sq_div_maxEigenvalue_le_dotProduct_inv_mulVec`: Rayleigh bridges
  for positive-definite real matrices on `Fin d` (`[NeZero d]`).
* `Papers.«arxiv-2503.20378».le_add_exp_of_hasDerivAt_le`,
  `Papers.«arxiv-2503.20378».limsup_le_div_of_hasDerivAt_le`: exponential decay and asymptotic
  `limsup` bound from `V'(t) ≤ -α V(t) + β` on `[0, ∞)`.
-/

public section

namespace Papers.arxiv_2503_20378

open Filter Matrix Real Set
open scoped Topology InnerProductSpace

section LimsupAndYoung

/-- If `u t ≤ B` and `A ≤ u t` eventually along `atTop`, then `limsup u atTop ≤ B`. -/
lemma limsup_le_of_eventually_le {u : ℝ → ℝ} {A B : ℝ}
    (hlow : ∀ᶠ t in atTop, A ≤ u t) (hup : ∀ᶠ t in atTop, u t ≤ B) :
    limsup u atTop ≤ B :=
  Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop hlow) hup

/-- If `u` is eventually bounded below and eventually bounded above by `v`, then
`limsup u atTop ≤ limsup v atTop`. -/
lemma limsup_le_limsup_of_eventually_le {u v : ℝ → ℝ} {A B : ℝ}
    (huv : ∀ᶠ t in atTop, u t ≤ v t)
    (hu : ∀ᶠ t in atTop, A ≤ u t) (hv : ∀ᶠ t in atTop, v t ≤ B) :
    limsup u atTop ≤ limsup v atTop :=
  Filter.limsup_le_limsup huv (Filter.isCoboundedUnder_le_of_eventually_le atTop hu) ⟨B, hv⟩

/-- For an eventually nonnegative and bounded real function `u`,
`(limsup u atTop) ^ 2 ≤ limsup (fun t ↦ u t ^ 2) atTop`. -/
theorem sq_limsup_le_limsup_sq {u : ℝ → ℝ} {B : ℝ}
    (hnn : ∀ᶠ t in atTop, 0 ≤ u t) (hbdd : ∀ᶠ t in atTop, u t ≤ B) :
    (limsup u atTop) ^ 2 ≤ limsup (fun t ↦ u t ^ 2) atTop := by
  let L : ℝ := limsup u atTop
  have hL_nn : 0 ≤ L := by
    refine Filter.le_limsup_of_frequently_le ?_ ⟨B, hbdd⟩
    exact hnn.frequently
  have hB_nn : 0 ≤ B := by
    obtain ⟨t, ht⟩ := (hnn.and hbdd).exists
    exact ht.1.trans ht.2
  have hu2_up : ∀ᶠ t in atTop, u t ^ 2 ≤ B ^ 2 := by
    filter_upwards [hnn, hbdd] with t ht1 ht2
    exact pow_le_pow_left₀ ht1 ht2 2
  have hu2_low : ∀ᶠ t in atTop, (0 : ℝ) ≤ u t ^ 2 := Eventually.of_forall fun t ↦ sq_nonneg _
  have h_le : ∀ ε > 0, L ^ 2 ≤ limsup (fun t ↦ u t ^ 2) atTop + ε := by
    intro ε hε
    rcases eq_or_lt_of_le hL_nn with hL0 | hLpos
    · have h0 : 0 ≤ limsup (fun t ↦ u t ^ 2) atTop :=
        Filter.le_limsup_of_frequently_le hu2_low.frequently ⟨B ^ 2, hu2_up⟩
      rw [← hL0, zero_pow two_ne_zero]
      linarith
    · let δ : ℝ := min (L / 2) (ε / (2 * L))
      have hδ_pos : 0 < δ := lt_min (half_pos hLpos) (div_pos hε (by positivity))
      have hfreq : ∃ᶠ t in atTop, L - δ < u t :=
        Filter.frequently_lt_of_lt_limsup
          (Filter.isCoboundedUnder_le_of_eventually_le atTop hnn) (by linarith)
      have hfreq_sq : ∃ᶠ t in atTop, (L - δ) ^ 2 ≤ u t ^ 2 := by
        refine (hfreq.and_eventually hnn).mono fun t ⟨ht1, _⟩ ↦ ?_
        have hLδ_nn : 0 ≤ L - δ := by
          have : δ ≤ L / 2 := min_le_left _ _
          linarith
        exact pow_le_pow_left₀ hLδ_nn ht1.le 2
      have hsub_le : (L - δ) ^ 2 ≤ limsup (fun t ↦ u t ^ 2) atTop :=
        Filter.le_limsup_of_frequently_le hfreq_sq ⟨B ^ 2, hu2_up⟩
      have hδL : 2 * L * δ ≤ ε := by
        have h1 : δ ≤ ε / (2 * L) := min_le_right _ _
        exact (le_div_iff₀' (by positivity : 0 < 2 * L)).mp h1
      nlinarith [sq_nonneg δ]
  refine le_of_forall_pos_le_add fun ε hε ↦ h_le ε hε

/-- Young-type estimate used in Proposition 1 and Theorem 1: for `α₀ > 0`, `α₁ ≥ 0`, `d ≥ 0`,
`0 ≤ σ < 1`, and `Q ≥ 0`,
`-α₀ Q + d α₁ Q^σ ≤ -α₀ (1 - σ) (Q - (d α₁ / α₀)^(1/(1 - σ)))`. -/
theorem neg_mul_add_mul_rpow_le {α₀ α₁ d σ Q : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hd : 0 ≤ d)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hQ : 0 ≤ Q) :
    -α₀ * Q + d * α₁ * Q ^ σ ≤
      -α₀ * (1 - σ) * (Q - (d * α₁ / α₀) ^ (1 - σ)⁻¹) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hda : 0 ≤ d * α₁ / α₀ := div_nonneg (mul_nonneg hd hα₁) hα₀.le
  rcases eq_or_lt_of_le hσ0 with rfl | hσpos
  · simp only [rpow_zero, mul_one, sub_zero, inv_one, rpow_one]
    have : α₀ * (d * α₁ / α₀) = d * α₁ := by field_simp [hα₀.ne']
    linarith
  · let y : ℝ := (d * α₁ / α₀) ^ (1 - σ)⁻¹
    have hy : 0 ≤ y := rpow_nonneg hda _
    have h_amgm :
        Q ^ σ * y ^ (1 - σ) ≤ σ * Q + (1 - σ) * y :=
      Real.geom_mean_le_arith_mean2_weighted hσ0 h1σ.le hQ hy (add_sub_cancel σ 1)
    have h_pow : y ^ (1 - σ) = d * α₁ / α₀ := by
      dsimp [y]
      rw [← Real.rpow_mul hda, inv_mul_cancel₀ h1σ.ne', Real.rpow_one]
    rw [h_pow] at h_amgm
    have h_scaled := mul_le_mul_of_nonneg_left h_amgm hα₀.le
    have h_eq1 : α₀ * (Q ^ σ * (d * α₁ / α₀)) = d * α₁ * Q ^ σ := by
      field_simp [hα₀.ne']
    have h_eq2 : α₀ * (σ * Q + (1 - σ) * y) =
        α₀ * σ * Q + α₀ * (1 - σ) * y := by ring
    rw [h_eq1, h_eq2] at h_scaled
    dsimp [y] at h_scaled
    linarith

/-- Linearization bound `√(p + q) ≤ √p + q / (2 √p)` for `p > 0` and `q ≥ 0`. -/
theorem sqrt_add_le_add_div {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    √(p + q) ≤ √p + q / (2 * √p) := by
  have hsqrt : 0 < √p := Real.sqrt_pos.mpr hp
  have hrhs : 0 ≤ √p + q / (2 * √p) := by positivity
  refine Real.sqrt_le_iff.mpr ⟨hrhs, ?_⟩
  have hsq : (√p + q / (2 * √p)) ^ 2 = p + q + (q / (2 * √p)) ^ 2 := by
    have hp_sq : √p ^ 2 = p := Real.sq_sqrt hp.le
    field_simp [hsqrt.ne']
    nlinarith [hp_sq]
  nlinarith [sq_nonneg (q / (2 * √p))]

end LimsupAndYoung

section SpectralRayleigh

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, dotProduct_comm]

/-- Rayleigh lower bound: `hM.isHermitian.minEigenvalue * ‖x‖^2 ≤ x.ofLp ⬝ᵥ M *ᵥ x.ofLp`. -/
theorem minEigenvalue_mul_norm_sq_le_dotProduct {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    hM.isHermitian.minEigenvalue * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  simpa only [RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct] using
    hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x

/-- Rayleigh upper bound: `x.ofLp ⬝ᵥ M *ᵥ x.ofLp ≤ hM.isHermitian.maxEigenvalue * ‖x‖^2`. -/
theorem dotProduct_mulVec_le_maxEigenvalue {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    x.ofLp ⬝ᵥ M *ᵥ x.ofLp ≤ hM.isHermitian.maxEigenvalue * ‖x‖ ^ 2 := by
  simpa only [RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct] using
    hM.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x

/-- Norm-squared upper bound on `M *ᵥ x` in terms of the quadratic form `xᵀ M x`:
`‖M.toEuclideanLin x‖ ^ 2 ≤ hM.isHermitian.maxEigenvalue * (x.ofLp ⬝ᵥ M *ᵥ x.ofLp)`. -/
theorem norm_sq_mulVec_le_maxEigenvalue_mul_dotProduct {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    ‖M.toEuclideanLin x‖ ^ 2 ≤ hM.isHermitian.maxEigenvalue * (x.ofLp ⬝ᵥ M *ᵥ x.ofLp) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hnorm : ‖M.toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin (Fintype.card (Fin d)),
        ‖hM.isHermitian.eigenvalues₀ i‖ ^ 2 * ‖b.repr x i‖ ^ 2 := by
    simpa [Matrix.IsHermitian.eigenvalues₀, b] using
      LinearMap.sq_norm_apply_eq_sum_of_eigenbasis M.toEuclideanLin b
        (hT.apply_eigenvectorBasis finrank_euclideanSpace) x
  have hquad : x.ofLp ⬝ᵥ M *ᵥ x.ofLp =
      ∑ i : Fin (Fintype.card (Fin d)), hM.isHermitian.eigenvalues₀ i * ‖b.repr x i‖ ^ 2 := by
    have hin : RCLike.re ⟪M.toEuclideanLin x, x⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
      rw [RCLike.re_to_real, real_inner_comm, inner_toEuclideanLin_eq_dotProduct]
    rw [← hin]
    exact hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig_nonneg : 0 ≤ hM.isHermitian.eigenvalues₀ i := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    simpa [Matrix.IsHermitian.eigenvalues, e] using (hM.eigenvalues_pos (e i)).le
  have heig_le : hM.isHermitian.eigenvalues₀ i ≤ hM.isHermitian.maxEigenvalue :=
    hM.isHermitian.eigenvalues₀_le_maxEigenvalue i
  rw [Real.norm_of_nonneg heig_nonneg]
  have h_le : hM.isHermitian.eigenvalues₀ i ^ 2 ≤
      hM.isHermitian.maxEigenvalue * hM.isHermitian.eigenvalues₀ i := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right heig_le heig_nonneg
  calc
    hM.isHermitian.eigenvalues₀ i ^ 2 * ‖b.repr x i‖ ^ 2
        ≤ (hM.isHermitian.maxEigenvalue * hM.isHermitian.eigenvalues₀ i) * ‖b.repr x i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h_le (sq_nonneg _)
    _ = hM.isHermitian.maxEigenvalue * (hM.isHermitian.eigenvalues₀ i * ‖b.repr x i‖ ^ 2) := by ring

/-- Inverse Rayleigh bound:
`hM.isHermitian.minEigenvalue * (x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp) ≤ ‖x‖^2`. -/
theorem minEigenvalue_mul_dotProduct_inv_mulVec_le {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    hM.isHermitian.minEigenvalue * (x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp) ≤ ‖x‖ ^ 2 := by
  have hup := (hM.inv_quadratic_bounds x).2
  rw [RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct] at hup
  have hmul := mul_le_mul_of_nonneg_left hup hM.minEigenvalue_pos.le
  simpa only [mul_inv_cancel_left₀ hM.minEigenvalue_pos.ne'] using hmul

/-- Lower bound on `x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp`:
`‖x‖ ^ 2 / hM.isHermitian.maxEigenvalue ≤ x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp`. -/
theorem norm_sq_div_maxEigenvalue_le_dotProduct_inv_mulVec {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 / hM.isHermitian.maxEigenvalue ≤ x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp := by
  have hlow := (hM.inv_quadratic_bounds x).1
  rw [RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct,
    hM.posSemidef.l2_opNorm_eq_maxEigenvalue] at hlow
  simpa only [div_eq_inv_mul] using hlow

end SpectralRayleigh

section DifferentialComparison

/-- Affine exponential decay bound from a differential inequality on `[0, ∞)`:
if `V' t ≤ -α * V t + β` with `α > 0` for all `t ≥ 0`, then
`V t ≤ V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t))` for all `t ≥ 0`. -/
theorem le_add_exp_of_hasDerivAt_le {V V' : ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hV : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (V' t) t)
    (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -α * V t + β) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t)) := by
  let g : ℝ → ℝ := fun s ↦ V s - β / α
  let g' : ℝ → ℝ := fun s ↦ V' s
  have hg : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g (g' s) s :=
    fun s hs ↦ (hV s hs).sub_const (β / α)
  have hgle : ∀ s ∈ Ici (0 : ℝ), g' s ≤ -α * g s := by
    intro s hs
    have hsle := hle s hs
    have hαne : α ≠ 0 := hα.ne'
    calc
      g' s = V' s := rfl
      _ ≤ -α * V s + β := hsle
      _ = -α * (V s - β / α) := by field_simp [hαne]; ring
  have hdecay := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hg hgle ht
  simp only [g, sub_zero] at hdecay
  have hlin : V t - β / α ≤ (V 0 - β / α) * Real.exp (-α * t) := by
    simpa [neg_mul] using hdecay
  linarith

/-- If `V' t ≤ -α * V t + β` with `α > 0` for all `t ≥ 0` and `V` is eventually bounded below,
then `limsup_{t → ∞} V t ≤ β / α`. -/
theorem limsup_le_div_of_hasDerivAt_le {V V' : ℝ → ℝ} {α β C : ℝ}
    (hα : 0 < α) (hV : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (V' t) t)
    (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -α * V t + β)
    (hlow : ∀ᶠ t in atTop, C ≤ V t) :
    limsup V atTop ≤ β / α := by
  let B : ℝ → ℝ := fun t ↦ V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t))
  have hBV : ∀ᶠ t in atTop, V t ≤ B t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact le_add_exp_of_hasDerivAt_le hα hV hle ht
  have hlimB : Tendsto B atTop (𝓝 (β / α)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_neg_iff_pos.mpr hα)
        tendsto_id)
    have hsub : Tendsto (fun t : ℝ ↦ V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t)))
        atTop (𝓝 (V 0 * 0 + (β / α) * (1 - 0))) :=
      (tendsto_const_nhds.mul hexp).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp))
    simpa [B] using hsub
  have hbddB : ∀ᶠ t in atTop, B t ≤ β / α + 1 :=
    (hlimB.eventually (Iic_mem_nhds (by linarith))).mono fun _ ht ↦ ht
  have h1 : limsup V atTop ≤ limsup B atTop :=
    limsup_le_limsup_of_eventually_le hBV hlow hbddB
  exact h1.trans_eq hlimB.limsup_eq

end DifferentialComparison

end Papers.arxiv_2503_20378
