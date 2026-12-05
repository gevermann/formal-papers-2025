module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import Papers.arxiv_2509_18709.AppLemmas
public import Mathlib.Data.Finset.Sort

/-!
# Application Verification for Nonstationary Stochastic Optimization

Verification lemmas and framework instantiations for the first-price auction, quadratic
newsvendor, linear newsvendor, and supply-uncertainty procurement applications in
`arXiv:2509.18709v1`.

## Main declarations

* `auctionLoss`, `empAuctionObj`, `integral_auctionLoss_eq`, `abs_integral_auctionLoss_le_one`,
  `abs_integral_auctionLoss_sub_le`, `auctionEmpMinimizer`, `auctionEmpMinimizer_mem_Icc`,
  `empAuctionObj_auctionEmpMinimizer_le`, `isBoundedProblem_auctionLoss`, `isOptOracle_auctionLoss`,
  `hasCdfLipObj_auctionLoss`
* `quadLoss`, `quadGrad`, `quadLoss_le_mul_sq`, `abs_integral_quadLoss_sub_le`,
  `strongConvexOn_quadCost`, `quadCost_pl_inequality`, `abs_integral_quadGrad_sub_le`,
  `not_quadGrad_cdfLip_xBar_sq`, `quadEmpMinimizer`, `isBoundedProblem_quadLoss`,
  `isOptOracle_quadLoss`, `hasCdfLipObj_quadLoss`, `hasPLCondition_quadLoss`,
  `isGradOptOracle_quadGrad`, `hasCdfLipGrad_quadGrad`
* `linLoss`, `linGrad`, `empLinGrad`, `abs_integral_linLoss_sub_le`, `abs_linGrad_sub_le`,
  `exists_emp_linGrad_abs_le`, `linEmpMinimizer`, `isBoundedProblem_linLoss`,
  `isOptOracle_linLoss`, `hasCdfLipObj_linLoss`, `hasPLCondition_newsvendorLoss`,
  `hasCdfLipGrad_newsvendorSubgrad`, `exists_empGradInterval_newsvendorSubgrad_abs_le`,
  `not_exists_empGradInterval_newsvendorSubgrad_le`, `not_exists_gradOptOracle_newsvendorSubgrad`,
  `linGradEmpOracle`, `linGradEmpOracle_mem_Icc`, `linGradEmpOracle_norm_le`
* `capLoss`, `capObj_bounded`, `yieldObj_bounded`, `hasGradientAt_capObj`,
  `capObj_pl_inequality_explicit`, `empYieldObj`, `yieldEmpMinimizer`, `yieldEmpMinimizer_mem_Icc`,
  `yieldEmpMinimizer_le`, `not_hasGradientAt_capObj_atomic`

## Source correspondence

* `\label{subsec:app}`–`\label{subsec:app3}` — `quadLoss`, `linLoss`, `capLoss`, `yieldLoss`,
  `auctionLoss`.
* `\label{lem:verify1}` — `quadLoss_le_mul_sq`, `abs_integral_quadLoss_sub_le`,
  `strongConvexOn_quadCost`, `quadCost_pl_inequality`, `abs_integral_quadGrad_sub_le`,
  `not_quadGrad_cdfLip_xBar_sq`, `abs_integral_linLoss_sub_le`, `abs_linGrad_sub_le`,
  `exists_emp_linGrad_abs_le`, `linGradEmpOracle`, `linGradEmpOracle_norm_le`,
  `not_exists_empGradInterval_newsvendorSubgrad_le`, `not_exists_gradOptOracle_newsvendorSubgrad`,
  and the `IsBoundedProblem`–`HasCdfLipGrad` verification theorems.
* `\label{subsec:app2}`, `\label{appendix:app2}` — `capLoss`, `capObj_bounded`,
  `yieldObj_bounded`, `hasGradientAt_capObj`, `capObj_pl_inequality_explicit`, `empYieldObj`,
  `yieldEmpMinimizer`, `yieldEmpMinimizer_mem_Icc`, `yieldEmpMinimizer_le`,
  `not_hasGradientAt_capObj_atomic`.
* `\label{lem:verify3}` — `integral_auctionLoss_eq`, `abs_integral_auctionLoss_le_one`,
  `abs_integral_auctionLoss_sub_le`, `auctionEmpMinimizer_mem_Icc`,
  `empAuctionObj_auctionEmpMinimizer_le`, `isBoundedProblem_auctionLoss`, `isOptOracle_auctionLoss`,
  `hasCdfLipObj_auctionLoss`.

## Formalization notes

* In `\label{lem:verify1}` (6), the quadratic gradient sensitivity constant is printed as
  `2 a \bar{x}^2` rather than `2 a \bar{x}`. At `a = 1`, `\bar{x} = 1 / 2`, Dirac measures at `0`
  and `1 / 2` refute `2 a \bar{x}^2` (`not_quadGrad_cdfLip_xBar_sq`), whereas `2 a \bar{x}` holds
  unconditionally (`abs_integral_quadGrad_sub_le`, `hasCdfLipGrad_quadGrad`).
* In `\label{lem:verify1}` (5), the empirical subgradient bound `(h + b) / (t - s + 1)` requires
  pairwise-distinct sample demands in `(0, \bar{x})` (`linGradEmpOracle_norm_le`); constant demand
  `D ≡ 1 / 2` refutes the bound without distinctness
  (`not_exists_empGradInterval_newsvendorSubgrad_le`, `not_exists_gradOptOracle_newsvendorSubgrad`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Gradient InnerProductSpace

namespace Papers.arxiv_2509_18709

/-! ### 1. First-Price Auction Loss Verification -/
section FirstPriceAuction

/-- Single-realization loss `F(x, d) = (x - v) * 𝕀[d ≤ x]` in a repeated first-price auction. -/
noncomputable def auctionLoss (v x d : ℝ) : ℝ := (x - v) * if d ≤ x then 1 else 0

lemma auctionLoss_def (v x d : ℝ) : auctionLoss v x d = (x - v) * if d ≤ x then 1 else 0 := rfl

/-- Empirical first-price auction objective over `[s, t]`. -/
noncomputable def empAuctionObj (v : ℝ) (D : ℕ → ℝ) (s t : ℕ) (x : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, auctionLoss v x (D k)

lemma empAuctionObj_def (v : ℝ) (D : ℕ → ℝ) (s t : ℕ) (x : ℝ) :
    empAuctionObj v D s t x =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, auctionLoss v x (D k) := rfl

/-- Expected first-price auction loss equals `(x - v) * cdf μ x`. -/
theorem integral_auctionLoss_eq (v x : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ d, auctionLoss v x d ∂μ = (x - v) * cdf μ x := by
  rw [show (fun d ↦ auctionLoss v x d) = fun d ↦ (x - v) * (Iic x).indicator (fun _ ↦ (1 : ℝ)) d
    by ext d; simp [auctionLoss, Set.indicator_apply], integral_const_mul,
    integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, ← cdf_eq_real]

/-- For valuation `v ∈ [0, 1]` and bid `x ∈ [0, 1]`, `|∫ d, auctionLoss v x d ∂μ| ≤ 1`. -/
theorem abs_integral_auctionLoss_le_one {v x : ℝ} (hv : v ∈ Icc 0 1) (hx : x ∈ Icc 0 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : |∫ d, auctionLoss v x d ∂μ| ≤ 1 := by
  rw [integral_auctionLoss_eq, abs_mul, abs_of_nonneg (cdf_nonneg μ x)]
  simpa using mul_le_mul (abs_le.mpr ⟨by linarith [hx.1, hv.2], by linarith [hx.2, hv.1]⟩)
    (cdf_le_one μ x) (cdf_nonneg μ x) zero_le_one

/-- Kolmogorov CDF sensitivity of the expected first-price auction loss on `[0, 1]` (`L_F = 1`). -/
theorem abs_integral_auctionLoss_sub_le {v x ε : ℝ} (hv : v ∈ Icc 0 1) (hx : x ∈ Icc 0 1)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hcdf : ∀ y, |cdf μ₁ y - cdf μ₂ y| ≤ ε) :
    |∫ d, auctionLoss v x d ∂μ₁ - ∫ d, auctionLoss v x d ∂μ₂| ≤ ε := by
  rw [integral_auctionLoss_eq, integral_auctionLoss_eq, ← mul_sub, abs_mul]
  simpa using mul_le_mul (abs_le.mpr ⟨by linarith [hx.1, hv.2], by linarith [hx.2, hv.1]⟩)
    (hcdf x) (abs_nonneg _) zero_le_one

/-- Finite candidate minimizer of `empAuctionObj v D s t` over `{0} ∪ (Finset.Icc s t).image D`. -/
noncomputable def auctionEmpMinimizer (v : ℝ) (D : ℕ → ℝ) (s t : ℕ) : ℝ :=
  let cand : Finset ℝ := insert 0 ((Finset.Icc s t).image D)
  (cand.exists_min_image (empAuctionObj v D s t) (Finset.insert_nonempty 0 _)).choose

/-- When sample competing bids lie in `[0, 1]`, `auctionEmpMinimizer` belongs to `[0, 1]`. -/
theorem auctionEmpMinimizer_mem_Icc (v : ℝ) {D : ℕ → ℝ} {s t : ℕ}
    (hD : ∀ k ∈ Finset.Icc s t, D k ∈ Icc 0 1) : auctionEmpMinimizer v D s t ∈ Icc 0 1 := by
  let cand : Finset ℝ := insert 0 ((Finset.Icc s t).image D)
  have hmem : auctionEmpMinimizer v D s t ∈ cand :=
    (cand.exists_min_image (empAuctionObj v D s t) (Finset.insert_nonempty 0 _)).choose_spec.1
  rcases Finset.mem_insert.mp hmem with h0 | himg
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨k, hk, hDk⟩ := Finset.mem_image.mp himg; rw [← hDk]; exact hD k hk

/-- `auctionEmpMinimizer v D s t` minimizes `empAuctionObj v D s t` over all `x ∈ [0, 1]`. -/
theorem empAuctionObj_auctionEmpMinimizer_le (v : ℝ) (D : ℕ → ℝ) (s t : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    empAuctionObj v D s t (auctionEmpMinimizer v D s t) ≤ empAuctionObj v D s t x := by
  let cand : Finset ℝ := insert 0 ((Finset.Icc s t).image D)
  have hmin : ∀ c ∈ cand,
      empAuctionObj v D s t (auctionEmpMinimizer v D s t) ≤ empAuctionObj v D s t c :=
    (cand.exists_min_image (empAuctionObj v D s t) (Finset.insert_nonempty 0 _)).choose_spec.2
  let candLe : Finset ℝ := cand.filter (· ≤ x)
  have hcandLe_ne : candLe.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hx.1⟩⟩
  set c := candLe.max' hcandLe_ne
  obtain ⟨hc_cand, hcx⟩ := Finset.mem_filter.mp (Finset.max'_mem candLe hcandLe_ne)
  refine (hmin c hc_cand).trans ?_; rw [empAuctionObj, empAuctionObj]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
  by_cases hDk : D k ≤ x
  · have hDk_le_c : D k ≤ c := Finset.le_max' candLe (D k)
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem D hk), hDk⟩)
    simp only [auctionLoss, hDk, hDk_le_c, ↓reduceIte, mul_one]; linarith
  · simp [auctionLoss, hDk, show ¬ D k ≤ c from fun hle ↦ hDk (hle.trans hcx)]
end FirstPriceAuction
/-! ### 2. Quadratic and Linear Newsvendor Verification -/
section NewsvendorVerification

/-- Quadratic newsvendor loss `F(x, d) = a * (x - d) ^ 2`. -/
def quadLoss (a x d : ℝ) : ℝ := a * (x - d) ^ 2
lemma quadLoss_def (a x d : ℝ) : quadLoss a x d = a * (x - d) ^ 2 := rfl

/-- Samplewise x-derivative `2 * a * (x - d)` of `quadLoss a x d`. -/
def quadGrad (a x d : ℝ) : ℝ := 2 * a * (x - d)
lemma quadGrad_def (a x d : ℝ) : quadGrad a x d = 2 * a * (x - d) := rfl

/-- Pointwise bound `0 ≤ quadLoss a x d ≤ a * xBar ^ 2` on `[0, xBar]`. -/
theorem quadLoss_le_mul_sq {a xBar x d : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc 0 xBar) (hd : d ∈ Icc 0 xBar) :
    0 ≤ quadLoss a x d ∧ quadLoss a x d ≤ a * xBar ^ 2 := by
  refine ⟨by rw [quadLoss]; positivity, ?_⟩; rw [quadLoss, ← sq_abs (x - d)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hx.1, hd.2], by linarith [hx.2, hd.1]⟩) 2) ha

/-- Kolmogorov CDF sensitivity of the expected quadratic loss (`L_F = 2 * a * xBar ^ 2`). -/
theorem abs_integral_quadLoss_sub_le {a xBar x ε : ℝ} (ha : 0 < a) (hxBar : 0 < xBar)
    (hx : x ∈ Icc 0 xBar) {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Icc 0 xBar)ᶜ = 0) (hμ₂ : μ₂ (Icc 0 xBar)ᶜ = 0)
    (hcdf : ∀ y, |cdf μ₁ y - cdf μ₂ y| ≤ ε) :
    |∫ d, quadLoss a x d ∂μ₁ - ∫ d, quadLoss a x d ∂μ₂| ≤ 2 * a * xBar ^ 2 * ε := by
  let L_q : ℝ≥0 := ⟨2 * a * xBar, by positivity⟩
  have hlip : LipschitzOnWith L_q (quadLoss a x) (Icc 0 xBar) :=
    LipschitzOnWith.of_dist_le_mul fun d₁ hd₁ d₂ hd₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, quadLoss, quadLoss,
        show a * (x - d₁) ^ 2 - a * (x - d₂) ^ 2 = a * ((x - d₁) + (x - d₂)) * (d₂ - d₁) by ring,
        abs_mul, abs_mul, abs_of_pos ha, abs_sub_comm d₂ d₁]
      have hsum : |(x - d₁) + (x - d₂)| ≤ 2 * xBar :=
        abs_le.mpr ⟨by linarith [hx.1, hd₁.2, hd₂.2], by linarith [hx.2, hd₁.1, hd₂.1]⟩
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum ha.le)
        (abs_nonneg _)).trans_eq (by change _ = (2 * a * xBar) * |d₁ - d₂|; ring)
  exact (abs_integral_sub_le_of_lipschitz_of_cdf_sub_le hxBar.le hlip hμ₁ hμ₂ hcdf).trans_eq
    (by change (xBar - 0) * (2 * a * xBar) * ε = _; ring)

private lemma ae_mem_and_integrable_of_supp {xBar : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc 0 xBar)ᶜ = 0) :
    (∀ᵐ d ∂μ, d ∈ Icc 0 xBar) ∧ Integrable (fun d : ℝ ↦ d) μ ∧
      Integrable (fun d : ℝ ↦ d ^ 2) μ := by
  have hae : ∀ᵐ d ∂μ, d ∈ Icc 0 xBar := by rw [ae_iff]; exact hμ
  exact ⟨hae,
    (integrable_const xBar).mono' measurable_id.aestronglyMeasurable (hae.mono fun d hd ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hd.1]; exact hd.2),
    (integrable_const (xBar ^ 2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable
      (hae.mono fun d hd ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg d)]; exact pow_le_pow_left₀ hd.1 hd.2 2)⟩

private lemma quadCost_eq_decomp {a xBar : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc 0 xBar)ᶜ = 0) (x : ℝ) :
    ∫ d, quadLoss a x d ∂μ = a * x ^ 2 - 2 * a * (∫ d, d ∂μ) * x + a * ∫ d, d ^ 2 ∂μ := by
  obtain ⟨_, hint_d, hint_d2⟩ := ae_mem_and_integrable_of_supp hμ
  have hexp : (fun d ↦ quadLoss a x d) =
      fun d ↦ (a * x ^ 2 - (2 * a * x) * d) + a * d ^ 2 := by ext d; rw [quadLoss]; ring
  have hint_sub : Integrable (fun d : ℝ ↦ a * x ^ 2 - (2 * a * x) * d) μ :=
    (integrable_const (a * x ^ 2)).sub (hint_d.const_mul (2 * a * x))
  rw [hexp, integral_add hint_sub (hint_d2.const_mul a),
    integral_sub (integrable_const (a * x ^ 2)) (hint_d.const_mul (2 * a * x)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]; ring

private lemma hasDerivAt_quadCost {a xBar : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc 0 xBar)ᶜ = 0) (x : ℝ) :
    HasDerivAt (fun z ↦ ∫ d, quadLoss a z d ∂μ) (∫ d, quadGrad a x d ∂μ) x := by
  obtain ⟨_, hint_d, _⟩ := ae_mem_and_integrable_of_supp hμ
  have hgrad_eq : ∫ d, quadGrad a x d ∂μ = 2 * a * x - 2 * a * ∫ d, d ∂μ := by
    rw [show (fun d ↦ quadGrad a x d) = fun d ↦ 2 * a * x - (2 * a) * d by
      ext d; rw [quadGrad]; ring, integral_sub (integrable_const _) (hint_d.const_mul (2 * a)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [funext (quadCost_eq_decomp hμ), hgrad_eq]
  have hd1 : HasDerivAt (fun z : ℝ ↦ a * z ^ 2) (2 * a * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul a using 1; ring
  have hd2 : HasDerivAt (fun z : ℝ ↦ 2 * a * (∫ d, d ∂μ) * z) (2 * a * ∫ d, d ∂μ) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * a * ∫ d, d ∂μ)
  convert (hd1.sub hd2).add (hasDerivAt_const x (a * ∫ d, d ^ 2 ∂μ)) using 1; ring

/-- The expected quadratic newsvendor cost is `2 * a`-strongly convex on `[0, xBar]`. -/
theorem strongConvexOn_quadCost {a xBar : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc 0 xBar)ᶜ = 0) :
    StrongConvexOn (Icc 0 xBar) (2 * a) (fun x ↦ ∫ d, quadLoss a x d ∂μ) := by
  rw [strongConvexOn_iff_convex]
  let G : ℝ → ℝ := fun x ↦ -2 * a * (∫ d, d ∂μ) * x + a * ∫ d, d ^ 2 ∂μ
  have hcongr : EqOn (fun x ↦ (∫ d, quadLoss a x d ∂μ) - (2 * a) / 2 * ‖x‖ ^ 2) G (Icc 0 xBar) :=
    fun x _ ↦ by dsimp only [G]; rw [quadCost_eq_decomp hμ x, Real.norm_eq_abs, sq_abs]; ring
  refine ConvexOn.congr (f := G) ⟨convex_Icc 0 xBar, fun x _ y _ u v _ _ huv ↦ ?_⟩ hcongr.symm
  dsimp only [G, smul_eq_mul]
  exact (by linear_combination -(a * ∫ d, d ^ 2 ∂μ) * huv :
    -2 * a * (∫ d, d ∂μ) * (u * x + v * y) + a * (∫ d, d ^ 2 ∂μ) = _).le

/-- Polyak-Łojasiewicz inequality (`μ = a⁻¹`) for quadratic newsvendor cost on `[0, xBar]`. -/
theorem quadCost_pl_inequality {a xBar : ℝ} (ha : 0 < a) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc 0 xBar)ᶜ = 0) {x : ℝ} (hx : x ∈ Icc 0 xBar) :
    ∫ d, d ∂μ ∈ Icc 0 xBar ∧
      0 ≤ (∫ d, quadLoss a x d ∂μ) - ∫ d, quadLoss a (∫ d, d ∂μ) d ∂μ ∧
      (∫ d, quadLoss a x d ∂μ) - ∫ d, quadLoss a (∫ d, d ∂μ) d ∂μ ≤
        a⁻¹ * (∫ d, quadGrad a x d ∂μ) ^ 2 := by
  obtain ⟨hae, hint_d, _⟩ := ae_mem_and_integrable_of_supp hμ
  have hxStar_mem : ∫ d, d ∂μ ∈ Icc 0 xBar := ⟨integral_nonneg_of_ae (hae.mono fun _ hd ↦ hd.1), by
    have hle := integral_mono_ae hint_d (integrable_const xBar) (hae.mono fun _ hd ↦ hd.2)
    rwa [integral_const, probReal_univ, one_smul] at hle⟩
  have hstat : ∫ d, quadGrad a (∫ d, d ∂μ) d ∂μ = 0 := by
    rw [show (fun y ↦ quadGrad a (∫ d, d ∂μ) y) = fun y ↦ 2 * a * (∫ d, d ∂μ) - (2 * a) * y by
      ext y; rw [quadGrad]; ring, integral_sub (integrable_const _) (hint_d.const_mul (2 * a)),
      integral_const, probReal_univ, one_smul, integral_const_mul, sub_self]
  have hpl := strongConvexOn_Icc_pl_inequality (strongConvexOn_quadCost hμ) (by positivity)
    (fun z _ ↦ hasDerivAt_quadCost hμ z) hxStar_mem (Or.inl hstat) hx
  exact ⟨hxStar_mem, hpl.1, hpl.2.trans (mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (by positivity) ha).mpr (by linarith)) (sq_nonneg _))⟩

/-- Kolmogorov CDF sensitivity of the expected quadratic gradient (`L_g = 2 * a * xBar`). -/
theorem abs_integral_quadGrad_sub_le {a xBar x ε : ℝ} (ha : 0 < a) (hxBar : 0 < xBar)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Icc 0 xBar)ᶜ = 0) (hμ₂ : μ₂ (Icc 0 xBar)ᶜ = 0)
    (hcdf : ∀ y, |cdf μ₁ y - cdf μ₂ y| ≤ ε) :
    |∫ d, quadGrad a x d ∂μ₁ - ∫ d, quadGrad a x d ∂μ₂| ≤ 2 * a * xBar * ε := by
  let L_g : ℝ≥0 := ⟨2 * a, by positivity⟩
  have hlip : LipschitzOnWith L_g (quadGrad a x) (Icc 0 xBar) :=
    LipschitzOnWith.of_dist_le_mul fun d₁ _ d₂ _ ↦ by
      rw [Real.dist_eq, Real.dist_eq, quadGrad, quadGrad,
        show 2 * a * (x - d₁) - 2 * a * (x - d₂) = (2 * a) * (d₂ - d₁) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * a), abs_sub_comm d₂ d₁]; rfl
  exact (abs_integral_sub_le_of_lipschitz_of_cdf_sub_le hxBar.le hlip hμ₁ hμ₂ hcdf).trans_eq
    (by change (xBar - 0) * (2 * a) * ε = _; ring)

/-- Concrete counterexample showing `2 * a * xBar ^ 2` fails at `a = 1`, `xBar = 1 / 2`. -/
theorem not_quadGrad_cdfLip_xBar_sq :
    ¬ (∀ (a xBar x ε : ℝ) (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      0 < a → 0 < xBar → x ∈ Icc 0 xBar → μ₁ (Icc 0 xBar)ᶜ = 0 → μ₂ (Icc 0 xBar)ᶜ = 0 →
      (∀ y, |cdf μ₁ y - cdf μ₂ y| ≤ ε) →
      |∫ d, quadGrad a x d ∂μ₁ - ∫ d, quadGrad a x d ∂μ₂| ≤ 2 * a * xBar ^ 2 * ε) := by
  intro hall
  let μ₁ : Measure ℝ := Measure.dirac 0; let μ₂ : Measure ℝ := Measure.dirac (1 / 2 : ℝ)
  have hinst := hall 1 (1 / 2) 0 1 μ₁ μ₂ (by norm_num) (by norm_num) (by norm_num)
    (by rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; norm_num)
    (by rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; norm_num)
    (fun y ↦ abs_le.mpr ⟨by linarith [cdf_nonneg μ₁ y, cdf_le_one μ₂ y],
      by linarith [cdf_le_one μ₁ y, cdf_nonneg μ₂ y]⟩)
  rw [integral_dirac, integral_dirac] at hinst; norm_num [quadGrad] at hinst

/-- Linear newsvendor loss `F(x, d) = h * max (x - d) 0 + b * max (d - x) 0`. -/
def linLoss (h b x d : ℝ) : ℝ := h * max (x - d) 0 + b * max (d - x) 0
lemma linLoss_def (h b x d : ℝ) : linLoss h b x d = h * max (x - d) 0 + b * max (d - x) 0 := rfl

/-- Population gradient `h * cdf μ x - b * (1 - cdf μ x)` of the expected linear newsvendor cost. -/
noncomputable def linGrad (h b : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  h * cdf μ x - b * (1 - cdf μ x)
lemma linGrad_def (h b : ℝ) (μ : Measure ℝ) (x : ℝ) :
    linGrad h b μ x = h * cdf μ x - b * (1 - cdf μ x) := rfl

/-- Empirical linear newsvendor subgradient at `x` over `[s, t]`. -/
noncomputable def empLinGrad (h b : ℝ) (D : ℕ → ℝ) (s t : ℕ) (x : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, if D k ≤ x then h else -b
lemma empLinGrad_def (h b : ℝ) (D : ℕ → ℝ) (s t : ℕ) (x : ℝ) :
    empLinGrad h b D s t x =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, if D k ≤ x then h else -b := rfl

/-- Kolmogorov CDF sensitivity of the expected linear newsvendor loss (`L_F = (h + b) * xBar`). -/
theorem abs_integral_linLoss_sub_le {h b xBar x ε : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hxBar : 0 < xBar) {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Icc 0 xBar)ᶜ = 0) (hμ₂ : μ₂ (Icc 0 xBar)ᶜ = 0)
    (hcdf : ∀ y, |cdf μ₁ y - cdf μ₂ y| ≤ ε) :
    |∫ d, linLoss h b x d ∂μ₁ - ∫ d, linLoss h b x d ∂μ₂| ≤ (h + b) * xBar * ε := by
  let L_l : ℝ≥0 := ⟨h + b, by positivity⟩
  have hlip : LipschitzOnWith L_l (linLoss h b x) (Icc 0 xBar) := by
    refine LipschitzOnWith.of_dist_le_mul fun d₁ _ d₂ _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, linLoss, linLoss,
      show (h * max (x - d₁) 0 + b * max (d₁ - x) 0) - (h * max (x - d₂) 0 + b * max (d₂ - x) 0) =
        h * (max (x - d₁) 0 - max (x - d₂) 0) + b * (max (d₁ - x) 0 - max (d₂ - x) 0) by ring]
    have hm1 : |max (x - d₁) 0 - max (x - d₂) 0| ≤ |d₁ - d₂| := by
      simpa [Real.dist_eq] using (((LipschitzWith.const x).sub LipschitzWith.id).max_const 0
        |>.dist_le_mul d₁ d₂)
    have hm2 : |max (d₁ - x) 0 - max (d₂ - x) 0| ≤ |d₁ - d₂| := by
      simpa [Real.dist_eq] using ((LipschitzWith.id.sub (LipschitzWith.const x)).max_const 0
        |>.dist_le_mul d₁ d₂)
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left hm1 hh)
        (mul_le_mul_of_nonneg_left hm2 hb)).trans_eq (by change _ = (h + b) * |d₁ - d₂|; ring))
  exact (abs_integral_sub_le_of_lipschitz_of_cdf_sub_le hxBar.le hlip hμ₁ hμ₂ hcdf).trans_eq
    (by change (xBar - 0) * (h + b) * ε = _; ring)

/-- Kolmogorov CDF sensitivity of the linear newsvendor gradient `linGrad` (`L_g = h + b`). -/
theorem abs_linGrad_sub_le {h b x ε : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    {μ₁ μ₂ : Measure ℝ} (hcdf : ∀ y, |cdf μ₁ y - cdf μ₂ y| ≤ ε) :
    |linGrad h b μ₁ x - linGrad h b μ₂ x| ≤ (h + b) * ε := by
  rw [show linGrad h b μ₁ x - linGrad h b μ₂ x = (h + b) * (cdf μ₁ x - cdf μ₂ x) by
    simp only [linGrad]; ring, abs_mul, abs_of_nonneg (add_nonneg hh hb)]
  exact mul_le_mul_of_nonneg_left (hcdf x) (add_nonneg hh hb)

/-- For distinct sample demands `D k ∈ (0, xBar)` over `k ∈ [s, t]` (`s ≤ t`), there exists an
order quantity `x ∈ [0, xBar]` with `|empLinGrad h b D s t x| ≤ (h + b) / (t - s + 1)`. -/
theorem exists_emp_linGrad_abs_le {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 < xBar)
    {D : ℕ → ℝ} {s t : ℕ} (hst : s ≤ t) (hD_mem : ∀ k ∈ Finset.Icc s t, D k ∈ Ioo 0 xBar)
    (hD_inj : Set.InjOn D (Set.Icc s t)) :
    ∃ x ∈ Icc 0 xBar, |empLinGrad h b D s t x| ≤ (h + b) / (t - s + 1 : ℕ) := by
  let I := Finset.Icc s t; let S : Finset ℝ := I.image D; set n := t - s + 1
  have hn_pos : 0 < n := Nat.succ_pos _; have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hD_inj_fin : Set.InjOn D (I : Set ℕ) := fun i hi j hj hij ↦
    hD_inj (by simpa [I] using hi) (by simpa [I] using hj) hij
  have hS_card : S.card = n := by rw [Finset.card_image_of_injOn hD_inj_fin, Nat.card_Icc]; omega
  have hemp_eq : ∀ x, empLinGrad h b D s t x =
      (n : ℝ)⁻¹ * (-b * (n : ℝ) + ((S.filter (· ≤ x)).card : ℝ) * (h + b)) := fun x ↦ by
    rw [empLinGrad]; let φ : ℝ → ℝ := fun y ↦ if y ≤ x then h else -b
    have hsum_img : ∑ k ∈ I, φ (D k) = ∑ y ∈ S, φ y := (Finset.sum_image hD_inj_fin).symm
    change (n : ℝ)⁻¹ * ∑ k ∈ I, φ (D k) = _; rw [hsum_img]
    simp_rw [show ∀ y : ℝ, φ y = -b + if y ≤ x then h + b else 0 from
      fun y ↦ by dsimp only [φ]; split_ifs <;> ring]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, hS_card]; ring
  let emb := S.orderEmbOfFin hS_card
  have hemb_mem : ∀ i : Fin n, emb i ∈ Ioo 0 xBar := fun i ↦ by
    obtain ⟨k, hk, hDk⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hS_card i)
    exact hDk ▸ hD_mem k hk
  let pts : ℕ → ℝ := fun j ↦
    if hj : j < n then if j = 0 then emb ⟨0, hn_pos⟩ / 2 else emb ⟨j - 1, by omega⟩ else xBar
  have hpts_mem : ∀ j ≤ n, pts j ∈ Icc 0 xBar := fun j _ ↦ by
    dsimp only [pts]; split_ifs with hlt hj0
    · exact ⟨by linarith [(hemb_mem ⟨0, hn_pos⟩).1], by linarith [(hemb_mem ⟨0, hn_pos⟩).2]⟩
    · exact ⟨(hemb_mem ⟨j - 1, by omega⟩).1.le, (hemb_mem ⟨j - 1, by omega⟩).2.le⟩
    · exact ⟨hxBar.le, le_rfl⟩
  have hpts_card : ∀ j ≤ n, (S.filter (· ≤ pts j)).card = j := fun j hj ↦ by
    dsimp only [pts]; split_ifs with hlt hj0
    · subst hj0
      suffices hEmpty : S.filter (· ≤ emb ⟨0, hn_pos⟩ / 2) = ∅ by rw [hEmpty]; rfl
      refine Finset.filter_eq_empty_iff.mpr fun y hy ↦ ?_
      obtain ⟨i, rfl⟩ : y ∈ Set.range emb := by rw [S.range_orderEmbOfFin hS_card]; exact hy
      linarith [emb.monotone (show (⟨0, hn_pos⟩ : Fin n) ≤ i from Fin.le_def.mpr (Nat.zero_le i.1)),
        (hemb_mem ⟨0, hn_pos⟩).1]
    · have hfilter_eq : S.filter (· ≤ emb ⟨j - 1, by omega⟩) =
          (Finset.univ.filter (fun i : Fin n ↦ i.1 < j)).map emb.toEmbedding := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          RelEmbedding.coe_toEmbedding]
        refine ⟨fun ⟨hyS, hyle⟩ ↦ ?_, fun ⟨i, hi, hy⟩ ↦ ?_⟩
        · obtain ⟨i, rfl⟩ : y ∈ Set.range emb := by rw [S.range_orderEmbOfFin hS_card]; exact hyS
          have hle_idx : i.1 ≤ j - 1 := Fin.le_def.mp (emb.map_rel_iff.mp hyle)
          exact ⟨i, by omega, rfl⟩
        · exact hy ▸ ⟨S.orderEmbOfFin_mem hS_card i,
            emb.monotone (Fin.le_def.mpr (by dsimp only; omega))⟩
      rw [hfilter_eq, Finset.card_map]
      let f : Fin j → Fin n := fun k ↦ ⟨k.1, Nat.lt_trans k.2 hlt⟩
      have himg : Finset.univ.image f = Finset.univ.filter (fun i : Fin n ↦ i.1 < j) := by
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ hk ↦ Fin.ext (by simpa [f] using hk)),
        Finset.card_fin]
    · obtain rfl : j = n := by omega
      rw [Finset.filter_eq_self.mpr fun y hy ↦ by
        obtain ⟨k, hk, hDk⟩ := Finset.mem_image.mp hy; exact hDk ▸ (hD_mem k hk).2.le, hS_card]
  by_cases hhb : h + b = 0
  · exact ⟨pts 0, hpts_mem 0 (Nat.zero_le _), by rw [hemp_eq, hhb, show b = 0 by linarith]; simp⟩
  · have hhb_pos : 0 < h + b := lt_of_le_of_ne (add_nonneg hh hb) (Ne.symm hhb)
    set q := b * (n : ℝ) / (h + b)
    have hq_nonneg : 0 ≤ q := div_nonneg (mul_nonneg hb hnR_pos.le) hhb_pos.le
    let j : ℕ := ⌊q⌋₊
    have hj_le_n : j ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hhb_pos).mpr (by nlinarith))
    refine ⟨pts j, hpts_mem j hj_le_n, ?_⟩
    rw [hemp_eq, hpts_card j hj_le_n, abs_mul, abs_of_pos (inv_pos.mpr hnR_pos),
      div_eq_mul_inv, mul_comm (h + b) _]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (inv_nonneg.mpr hnR_pos.le)
    have hq_def : b * (n : ℝ) = q * (h + b) := by dsimp only [q]; field_simp [hhb_pos.ne']
    exact ⟨by linarith [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) hhb_pos, hq_def],
      by linarith [mul_le_mul_of_nonneg_right (Nat.floor_le hq_nonneg) hhb_pos.le, hq_def]⟩
end NewsvendorVerification

/-! ### 3. Instantiation of General Framework Assumptions Across Applications -/
section ApplicationInstantiations

/-- `linLoss` is definitionally `newsvendorLoss`. -/
lemma linLoss_eq_newsvendorLoss : linLoss = newsvendorLoss := rfl

/-- `linGrad` equals `newsvendorGrad`. -/
lemma linGrad_eq_newsvendorGrad : linGrad = newsvendorGrad := by
  ext h b μ x; simp [linGrad_def, newsvendorGrad_def]; ring

/-- `empLinGrad` agrees with `empGradInterval (newsvendorSubgrad h b)`. -/
lemma empLinGrad_eq_empGradInterval (h b : ℝ) (D : ℕ → ℝ) (s t : ℕ) (x : ℝ) :
    empLinGrad h b D s t x = empGradInterval (newsvendorSubgrad h b) D s t x := by
  simp only [empLinGrad_def, empGradInterval_def, newsvendorSubgrad_def, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Linear newsvendor satisfies `IsBoundedProblem` on `[0, xBar]` with `Cf = (h + b) * xBar`. -/
theorem isBoundedProblem_linLoss {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} {T : ℕ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hGsupp : ∀ t < T, G t (Icc 0 xBar)ᶜ = 0) :
    IsBoundedProblem (Icc 0 xBar) (linLoss h b) G T xBar ((h + b) * xBar) := by
  refine ⟨⟨0, ⟨le_rfl, hxBar⟩⟩, convex_Icc 0 xBar, isCompact_Icc, hxBar, ?_,
    mul_nonneg (add_nonneg hh hb) hxBar, fun t ht ↦ ⟨hG t ht, fun x hx ↦ ?_⟩⟩
  · intro x hx y hy; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hx.1, hy.2],
      by linarith [hx.2, hy.1]⟩
  · have _ : IsProbabilityMeasure (G t) := hG t ht
    have hae : ∀ᵐ d ∂(G t), d ∈ Icc 0 xBar := by rw [ae_iff]; exact hGsupp t ht
    have hint := integrable_newsvendorLoss (h := h) (b := b) (hGsupp t ht) x
    refine ⟨hint, abs_le.mpr ⟨?_, ?_⟩⟩
    · exact le_trans (by linarith [mul_nonneg (add_nonneg hh hb) hxBar])
        (integral_nonneg fun d ↦ newsvendorLoss_nonneg hh hb x d)
    · have hmono := integral_mono_ae hint (integrable_const ((h + b) * xBar))
        (hae.mono fun d hd ↦ newsvendorLoss_le_of_mem_Icc hh hb hx hd)
      rwa [integral_const, probReal_univ, one_smul] at hmono

/-- Exact candidate empirical minimizer of the piecewise-linear newsvendor objective over
`{0, xBar} ∪ {D k | k ∈ [s, t]}`. -/
noncomputable def linEmpMinimizer (h b xBar : ℝ) (D : ℕ → ℝ) (s t : ℕ) : ℝ :=
  let cand : Finset ℝ := insert 0 (insert xBar ((Finset.Icc s t).image D))
  (cand.exists_min_image (empObjInterval (linLoss h b) D s t)
    (Finset.insert_nonempty 0 _)).choose

private lemma newsvendorLoss_affine_on_gap {h b a c x d : ℝ} (hax : a ≤ x) (hxc : x ≤ c)
    (hac : a < c) (hd : d ≤ a ∨ c ≤ d) :
    linLoss h b x d =
      ((c - x) / (c - a)) * linLoss h b a d + ((x - a) / (c - a)) * linLoss h b c d := by
  have hca : c - a ≠ 0 := (sub_pos.mpr hac).ne'
  rcases hd with hda | hcd
  · have hxa : 0 ≤ x - a := sub_nonneg.mpr hax
    have hcda : 0 ≤ c - d := sub_nonneg.mpr (hda.trans (hax.trans hxc))
    have hda' : 0 ≤ a - d := sub_nonneg.mpr hda
    have hdx' : 0 ≤ x - d := sub_nonneg.mpr (hda.trans hax)
    simp only [linLoss, max_eq_left hdx', max_eq_right (sub_nonpos.mpr (hda.trans hax)),
      max_eq_left hda', max_eq_right (sub_nonpos.mpr hda), max_eq_left hcda,
      max_eq_right (sub_nonpos.mpr (hda.trans (hax.trans hxc))), mul_zero, add_zero]
    field_simp; ring
  · have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
    have hda : 0 ≤ d - a := sub_nonneg.mpr (hax.trans (hxc.trans hcd))
    have hdx : 0 ≤ d - x := sub_nonneg.mpr (hxc.trans hcd)
    simp only [linLoss, max_eq_right (sub_nonpos.mpr (hxc.trans hcd)), max_eq_left hdx,
      max_eq_right (sub_nonpos.mpr (hax.trans (hxc.trans hcd))), max_eq_left hda,
      max_eq_right (sub_nonpos.mpr hcd), max_eq_left hdc, mul_zero, zero_add]
    field_simp; ring

/-- `linEmpMinimizer` belongs to `[0, xBar]` and minimizes `empObjInterval (linLoss h b) D s t`
over `[0, xBar]`, verifying `IsOptOracle` for linear newsvendor (`\label{lem:verify1}` (2)). -/
theorem isOptOracle_linLoss (h b xBar : ℝ) (hxBar : 0 ≤ xBar) :
    IsOptOracle (Icc 0 xBar) (Icc 0 xBar) (linLoss h b)
      (fun D s t _ ↦ linEmpMinimizer h b xBar D s t) := by
  intro D s t ε _hst hD _hε
  let cand : Finset ℝ := insert 0 (insert xBar ((Finset.Icc s t).image D))
  have hspec := (cand.exists_min_image (empObjInterval (linLoss h b) D s t)
    (Finset.insert_nonempty 0 _)).choose_spec
  change linEmpMinimizer h b xBar D s t ∈ cand ∧
    ∀ x' ∈ cand, empObjInterval (linLoss h b) D s t (linEmpMinimizer h b xBar D s t) ≤
      empObjInterval (linLoss h b) D s t x' at hspec
  have hmem : linEmpMinimizer h b xBar D s t ∈ Icc 0 xBar := by
    rcases Finset.mem_insert.mp hspec.1 with h0 | h1
    · rw [h0]; exact ⟨le_rfl, hxBar⟩
    · rcases Finset.mem_insert.mp h1 with hxb | himg
      · rw [hxb]; exact ⟨hxBar, le_rfl⟩
      · obtain ⟨k, hk, hDk⟩ := Finset.mem_image.mp himg; exact hDk ▸ hD k hk
  refine ⟨hmem, fun x hx ↦ le_trans (sub_nonpos.mpr ?_) _hε.le⟩
  by_cases hxcand : x ∈ cand
  · exact hspec.2 x hxcand
  · let lo : Finset ℝ := cand.filter (· ≤ x)
    let hi : Finset ℝ := cand.filter (x ≤ ·)
    have hlo_ne : lo.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hx.1⟩⟩
    have hhi_ne : hi.Nonempty :=
      ⟨xBar, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self xBar _), hx.2⟩⟩
    set a := lo.max' hlo_ne
    set c := hi.min' hhi_ne
    obtain ⟨ha_cand, hax_le⟩ := Finset.mem_filter.mp (Finset.max'_mem lo hlo_ne)
    obtain ⟨hc_cand, hxc_le⟩ := Finset.mem_filter.mp (Finset.min'_mem hi hhi_ne)
    have hax : a < x := lt_of_le_of_ne hax_le fun heq ↦ hxcand (heq ▸ ha_cand)
    have hxc : x < c := lt_of_le_of_ne hxc_le fun heq ↦ hxcand (heq.symm ▸ hc_cand)
    have hac : a < c := hax.trans hxc
    have hgap : ∀ k ∈ Finset.Icc s t, D k ≤ a ∨ c ≤ D k := fun k hk ↦ by
      have hDk : D k ∈ cand :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D hk))
      rcases le_or_gt (D k) x with hle | hgt
      · exact Or.inl (Finset.le_max' lo (D k) (Finset.mem_filter.mpr ⟨hDk, hle⟩))
      · exact Or.inr (Finset.min'_le hi (D k) (Finset.mem_filter.mpr ⟨hDk, hgt.le⟩))
    have haff : empObjInterval (linLoss h b) D s t x =
        ((c - x) / (c - a)) * empObjInterval (linLoss h b) D s t a +
          ((x - a) / (c - a)) * empObjInterval (linLoss h b) D s t c := by
      simp only [empObjInterval_def]
      calc ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, linLoss h b x (D k)
          = ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t,
              (((c - x) / (c - a)) * linLoss h b a (D k) +
                ((x - a) / (c - a)) * linLoss h b c (D k)) := by
            congr 1; exact Finset.sum_congr rfl fun k hk ↦
              newsvendorLoss_affine_on_gap hax.le hxc.le hac (hgap k hk)
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hw1 : 0 ≤ (c - x) / (c - a) := div_nonneg (sub_nonneg.mpr hxc.le) (sub_pos.mpr hac).le
    have hw2 : 0 ≤ (x - a) / (c - a) := div_nonneg (sub_nonneg.mpr hax.le) (sub_pos.mpr hac).le
    have hwsum : (c - x) / (c - a) + (x - a) / (c - a) = 1 := by
      have hne : c - a ≠ 0 := (sub_pos.mpr hac).ne'; field_simp; ring
    rw [haff]
    set m := linEmpMinimizer h b xBar D s t
    calc empObjInterval (linLoss h b) D s t m
        = ((c - x) / (c - a) + (x - a) / (c - a)) * empObjInterval (linLoss h b) D s t m := by
          rw [hwsum, one_mul]
      _ = ((c - x) / (c - a)) * empObjInterval (linLoss h b) D s t m +
            ((x - a) / (c - a)) * empObjInterval (linLoss h b) D s t m := add_mul _ _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hspec.2 a ha_cand) hw1)
            (mul_le_mul_of_nonneg_left (hspec.2 c hc_cand) hw2)

/-- Linear newsvendor satisfies `HasCdfLipObj` with constant `(h + b) * xBar`. -/
theorem hasCdfLipObj_linLoss {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 < xBar) :
    HasCdfLipObj (Icc 0 xBar) (Icc 0 xBar) (linLoss h b) ((h + b) * xBar) := by
  refine ⟨mul_nonneg (add_nonneg hh hb) hxBar.le, fun μ ν hμ hν hμS hνS x _ ↦ ?_⟩
  refine ⟨integrable_newsvendorLoss hμS x, integrable_newsvendorLoss hνS x, ?_⟩
  exact abs_integral_linLoss_sub_le hh hb hxBar hμS hνS fun y ↦
    abs_cdf_sub_le_kolmogorovSmirnovDist μ ν y

/-- Under `IsGlobalMinSep α xBar (G t)` for all `t < T` with `0 < α` and `0 < h + b`, the linear
newsvendor problem satisfies `HasPLCondition` with `μPL = (2 * α * (h + b))⁻¹`
(`\label{lem:verify1}` (4)). -/
theorem hasPLCondition_newsvendorLoss {α xBar h b : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hhb : 0 < h + b) {G : ℕ → Measure ℝ} {T : ℕ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t)) :
    HasPLCondition (Icc 0 xBar) (newsvendorLoss h b) (newsvendorSubgrad h b) G T
      (2 * α * (h + b))⁻¹ := by
  refine ⟨inv_pos.mpr (by positivity), fun t ht x hx ↦ ?_⟩
  have _ : IsProbabilityMeasure (G t) := hG t ht
  refine ⟨integrable_newsvendorSubgrad h b x (G t), ?_, fun xStar hxStar ↦ ?_⟩
  · rw [integral_newsvendorSubgrad]
    exact ((hsep t ht).hasDerivAt_newsvendorCost x).hasGradientAt
  · rw [integral_newsvendorSubgrad, Real.norm_eq_abs, sq_abs]
    exact (hsep t ht).pl_inequality hh hb hx hxStar

/-- Linear newsvendor subgradients satisfy `HasCdfLipGrad` with `Lg = h + b`
(`\label{lem:verify1}` (6)). -/
theorem hasCdfLipGrad_newsvendorSubgrad {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) :
    HasCdfLipGrad (Icc 0 xBar) (Icc 0 xBar) (newsvendorSubgrad h b) (h + b) := by
  refine ⟨add_nonneg hh hb, fun μ ν hμ hν _ _ x _ ↦ ?_⟩
  refine ⟨integrable_newsvendorSubgrad h b x μ, integrable_newsvendorSubgrad h b x ν, ?_⟩
  rw [integral_newsvendorSubgrad, integral_newsvendorSubgrad, Real.norm_eq_abs,
    ← linGrad_eq_newsvendorGrad]
  exact abs_linGrad_sub_le hh hb fun y ↦ abs_cdf_sub_le_kolmogorovSmirnovDist μ ν y

/-- Exact empirical interval gradient bound for `newsvendorSubgrad` when samples are pairwise
distinct in `(0, xBar)` (`\label{lem:verify1}` (5)). -/
theorem exists_empGradInterval_newsvendorSubgrad_abs_le {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hxBar : 0 < xBar) {D : ℕ → ℝ} {s t : ℕ} (hst : s ≤ t)
    (hD_mem : ∀ k ∈ Finset.Icc s t, D k ∈ Ioo 0 xBar) (hD_inj : Set.InjOn D (Set.Icc s t)) :
    ∃ x ∈ Icc 0 xBar,
      ‖empGradInterval (newsvendorSubgrad h b) D s t x‖ ≤ (h + b) / (t - s + 1 : ℕ) := by
  obtain ⟨x, hx, hle⟩ := exists_emp_linGrad_abs_le hh hb hxBar hst hD_mem hD_inj
  refine ⟨x, hx, ?_⟩
  simpa [Real.norm_eq_abs, empLinGrad_eq_empGradInterval] using hle

private lemma norm_empGradInterval_newsvendorSubgrad_const_half (x : ℝ) :
    ‖empGradInterval (newsvendorSubgrad 1 1) (fun _ ↦ (1 / 2 : ℝ)) 0 2 x‖ = 1 := by
  have hsum : ∑ _k ∈ Finset.Icc 0 2, newsvendorSubgrad 1 1 x (1 / 2) =
      (3 : ℝ) * ((2 : ℝ) * (if (1 / 2 : ℝ) ≤ x then 1 else 0) - 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc 0 2).card = 3 by decide]
    simp only [newsvendorSubgrad_def]; norm_num
  rw [empGradInterval_def, smul_eq_mul, hsum, Real.norm_eq_abs]
  have h3 : (((2 - 0 + 1 : ℕ) : ℝ)⁻¹) = (3 : ℝ)⁻¹ := by norm_num
  rw [h3, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  split_ifs <;> norm_num

/-- Counterexample showing `\label{lem:verify1}` (5) fails without pairwise-distinct demands:
at `D ≡ 1 / 2`, `s = 0`, `t = 2`, `h = b = 1`, `xBar = 1`, every `x ∈ [0, 1]` has
`‖empGradInterval (newsvendorSubgrad 1 1) D 0 2 x‖ = 1 > 2 / 3`. -/
theorem not_exists_empGradInterval_newsvendorSubgrad_le :
    ¬ (∀ (h b xBar : ℝ) (D : ℕ → ℝ) (s t : ℕ), 0 ≤ h → 0 ≤ b → 0 < xBar → s ≤ t →
      (∀ k ∈ Finset.Icc s t, D k ∈ Icc 0 xBar) →
      ∃ x ∈ Icc 0 xBar,
        ‖empGradInterval (newsvendorSubgrad h b) D s t x‖ ≤ (h + b) / (t - s + 1 : ℕ)) := by
  intro hall
  obtain ⟨_, _, hle⟩ := hall 1 1 1 (fun _ ↦ 1 / 2) 0 2 zero_le_one zero_le_one zero_lt_one
    (by norm_num) (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
  rw [norm_empGradInterval_newsvendorSubgrad_const_half] at hle
  norm_num at hle

/-- No oracle satisfies `IsGradOptOracle` for `newsvendorSubgrad 1 1` on `[0, 1]` (already failing
at `ε = (1 + 1) / (2 - 0 + 1)` for `D ≡ 1 / 2`). -/
theorem not_exists_gradOptOracle_newsvendorSubgrad :
    ¬ ∃ oracle : (ℕ → ℝ) → ℕ → ℕ → ℝ → ℝ,
      IsGradOptOracle (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) (newsvendorSubgrad 1 1) oracle := by
  rintro ⟨oracle, hor⟩
  have hε : (0 : ℝ) < (1 + 1) / ((2 - 0 + 1 : ℕ) : ℝ) := by norm_num
  obtain ⟨_, hle⟩ := hor (fun _ ↦ 1 / 2) 0 2 ((1 + 1) / ((2 - 0 + 1 : ℕ) : ℝ))
    (by norm_num) (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) hε
  rw [norm_empGradInterval_newsvendorSubgrad_const_half] at hle
  norm_num at hle

/-- Explicit empirical gradient-norm minimization oracle for the piecewise-linear newsvendor
subgradient, selecting an empirical cost minimizer in `{0, xBar} ∪ {D k | k ∈ [s, t]}`. -/
noncomputable def linGradEmpOracle (h b xBar : ℝ) (D : ℕ → ℝ) (s t : ℕ) : ℝ :=
  linEmpMinimizer h b xBar D s t

lemma linGradEmpOracle_def (h b xBar : ℝ) (D : ℕ → ℝ) (s t : ℕ) :
    linGradEmpOracle h b xBar D s t = linEmpMinimizer h b xBar D s t := rfl

/-- When sample demands lie in `[0, xBar]` (`0 ≤ xBar`), `linGradEmpOracle` belongs to `[0, xBar]`.
-/
theorem linGradEmpOracle_mem_Icc (h b : ℝ) {xBar : ℝ} (hxBar : 0 ≤ xBar) {D : ℕ → ℝ} {s t : ℕ}
    (hD : ∀ k ∈ Finset.Icc s t, D k ∈ Icc 0 xBar) :
    linGradEmpOracle h b xBar D s t ∈ Icc 0 xBar := by
  let cand : Finset ℝ := insert 0 (insert xBar ((Finset.Icc s t).image D))
  have hmem : linGradEmpOracle h b xBar D s t ∈ cand :=
    (cand.exists_min_image (empObjInterval (linLoss h b) D s t)
      (Finset.insert_nonempty 0 _)).choose_spec.1
  rcases Finset.mem_insert.mp hmem with h0 | h1
  · rw [h0]; exact ⟨le_rfl, hxBar⟩
  · rcases Finset.mem_insert.mp h1 with hxb | himg
    · rw [hxb]; exact ⟨hxBar, le_rfl⟩
    · obtain ⟨k, hk, hDk⟩ := Finset.mem_image.mp himg; exact hDk ▸ hD k hk

/-- For pairwise-distinct demands `D k ∈ (0, xBar)` over `[s, t]`, `linGradEmpOracle` achieves
empirical subgradient norm at most `(h + b) / (t - s + 1)` (`\label{lem:verify1}` (5)). -/
theorem linGradEmpOracle_norm_le {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 < xBar)
    {D : ℕ → ℝ} {s t : ℕ} (hD_mem : ∀ k ∈ Finset.Icc s t, D k ∈ Ioo 0 xBar)
    (hD_inj : Set.InjOn D (Set.Icc s t)) :
    ‖empGradInterval (newsvendorSubgrad h b) D s t (linGradEmpOracle h b xBar D s t)‖ ≤
      (h + b) / (t - s + 1 : ℕ) := by
  let cand : Finset ℝ := insert 0 (insert xBar ((Finset.Icc s t).image D))
  set m := linGradEmpOracle h b xBar D s t
  have hspec := (cand.exists_min_image (empObjInterval (linLoss h b) D s t)
    (Finset.insert_nonempty 0 _)).choose_spec
  change m ∈ cand ∧ ∀ y ∈ cand,
    empObjInterval (linLoss h b) D s t m ≤ empObjInterval (linLoss h b) D s t y at hspec
  have hm_mem : m ∈ Icc 0 xBar :=
    linGradEmpOracle_mem_Icc h b hxBar.le fun k hk ↦ Ioo_subset_Icc_self (hD_mem k hk)
  have hn_pos : (0 : ℝ) < ((t - s + 1 : ℕ) : ℝ) := by positivity
  have hnonneg : 0 ≤ empGradInterval (newsvendorSubgrad h b) D s t m := by
    rcases hm_mem.2.eq_or_lt with hm_eq | hlt
    · rw [empGradInterval_def, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k hk ↦ ?_)
      simp only [newsvendorSubgrad_def, hm_eq ▸ (hD_mem k hk).2.le, ↓reduceIte, mul_one]; linarith
    · let hi := cand.filter (m < ·)
      have hhi_ne : hi.Nonempty :=
        ⟨xBar, Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self xBar _), hlt⟩⟩
      set c := hi.min' hhi_ne
      obtain ⟨hc_cand, hmc⟩ := Finset.mem_filter.mp (Finset.min'_mem hi hhi_ne)
      have hdiff : empObjInterval (linLoss h b) D s t c - empObjInterval (linLoss h b) D s t m =
          (c - m) * empGradInterval (newsvendorSubgrad h b) D s t m := by
        simp only [empObjInterval_def, empGradInterval_def, smul_eq_mul]
        have hpt : ∀ k ∈ Finset.Icc s t,
            linLoss h b c (D k) - linLoss h b m (D k) =
              (c - m) * newsvendorSubgrad h b m (D k) := fun k hk ↦ by
          by_cases hkm : D k ≤ m
          · have hkc : D k ≤ c := hkm.trans hmc.le
            simp only [linLoss_def, newsvendorSubgrad_def, hkm, ↓reduceIte,
              max_eq_left (sub_nonneg.mpr hkm), max_eq_right (sub_nonpos.mpr hkm),
              max_eq_left (sub_nonneg.mpr hkc), max_eq_right (sub_nonpos.mpr hkc)]
            ring
          · have hDk_cand : D k ∈ cand := Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D hk))
            have hck : c ≤ D k := Finset.min'_le hi (D k)
              (Finset.mem_filter.mpr ⟨hDk_cand, not_le.mp hkm⟩)
            have hmk : m ≤ D k := (not_le.mp hkm).le
            simp only [linLoss_def, newsvendorSubgrad_def, hkm, ↓reduceIte,
              max_eq_right (sub_nonpos.mpr hmk), max_eq_left (sub_nonneg.mpr hmk),
              max_eq_right (sub_nonpos.mpr hck), max_eq_left (sub_nonneg.mpr hck)]
            ring
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hpt, ← Finset.mul_sum]
        ring
      have hobj_nonneg : 0 ≤ (c - m) * empGradInterval (newsvendorSubgrad h b) D s t m := by
        linarith [hspec.2 c hc_cand, hdiff]
      exact nonneg_of_mul_nonneg_right hobj_nonneg (sub_pos.mpr hmc)
  have hupper : empGradInterval (newsvendorSubgrad h b) D s t m ≤ (h + b) / (t - s + 1 : ℕ) := by
    rcases hm_mem.1.eq_or_lt with h0 | hpos
    · rw [← h0, empGradInterval_def, smul_eq_mul]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonpos fun k hk ↦ ?_)) (div_nonneg (add_nonneg hh hb) hn_pos.le)
      simp only [newsvendorSubgrad_def, not_le.mpr (hD_mem k hk).1, ↓reduceIte]; linarith
    · let lo := cand.filter (· < m)
      have hlo_ne : lo.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hpos⟩⟩
      set a := lo.max' hlo_ne
      obtain ⟨ha_cand, ham⟩ := Finset.mem_filter.mp (Finset.max'_mem lo hlo_ne)
      let gL : ℝ → ℝ := fun d ↦ (h + b) * (if d < m then 1 else 0) - b
      have hdiff : empObjInterval (linLoss h b) D s t a - empObjInterval (linLoss h b) D s t m =
          (m - a) * (- (((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, gL (D k))) := by
        simp only [empObjInterval_def]
        have hpt : ∀ k ∈ Finset.Icc s t,
            linLoss h b a (D k) - linLoss h b m (D k) = (m - a) * (-gL (D k)) := fun k hk ↦ by
          by_cases hkm : D k < m
          · have hDk_cand : D k ∈ cand := Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D hk))
            have hka : D k ≤ a := Finset.le_max' lo (D k)
              (Finset.mem_filter.mpr ⟨hDk_cand, hkm⟩)
            simp only [linLoss_def, gL, hkm, ↓reduceIte,
              max_eq_left (sub_nonneg.mpr hkm.le), max_eq_right (sub_nonpos.mpr hkm.le),
              max_eq_left (sub_nonneg.mpr hka), max_eq_right (sub_nonpos.mpr hka)]
            ring
          · have hmk : m ≤ D k := not_lt.mp hkm
            have hak : a ≤ D k := (ham.trans_le hmk).le
            simp only [linLoss_def, gL, hkm, ↓reduceIte,
              max_eq_right (sub_nonpos.mpr hmk), max_eq_left (sub_nonneg.mpr hmk),
              max_eq_right (sub_nonpos.mpr hak), max_eq_left (sub_nonneg.mpr hak)]
            ring
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hpt, ← Finset.mul_sum,
          Finset.sum_neg_distrib]
        ring
      have hgL_nonpos : ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, gL (D k) ≤ 0 := by
        have hneg : 0 ≤ (m - a) *
            (- (((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, gL (D k))) := by
          linarith [hspec.2 a ha_cand, hdiff]
        linarith [nonneg_of_mul_nonneg_right hneg (sub_pos.mpr ham)]
      have hsplit : ∑ k ∈ Finset.Icc s t, newsvendorSubgrad h b m (D k) =
          (∑ k ∈ Finset.Icc s t, gL (D k)) +
            ∑ k ∈ Finset.Icc s t, if D k = m then h + b else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases lt_trichotomy (D k) m with hlt | heq | hgt
        · simp [newsvendorSubgrad_def, gL, hlt, hlt.le, hlt.ne]
        · simp [newsvendorSubgrad_def, gL, heq]
        · simp [newsvendorSubgrad_def, gL, not_lt.mpr hgt.le, not_le.mpr hgt, hgt.ne']
      let E := (Finset.Icc s t).filter (D · = m)
      have hE_card : E.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦
        hD_inj (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1)
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1)
          ((Finset.mem_filter.mp hk₁).2.trans (Finset.mem_filter.mp hk₂).2.symm)
      have hE_sum : ∑ k ∈ Finset.Icc s t, (if D k = m then h + b else 0) ≤ h + b := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hE_card)
          (add_nonneg hh hb)).trans_eq (one_mul _)
      rw [empGradInterval_def, smul_eq_mul, hsplit, mul_add]
      have hbound2 : ((t - s + 1 : ℕ) : ℝ)⁻¹ *
            ∑ k ∈ Finset.Icc s t, (if D k = m then h + b else 0) ≤
          (h + b) / (t - s + 1 : ℕ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hE_sum (inv_nonneg.mpr hn_pos.le)
      linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hupper

/-- Empirical mean minimizer for quadratic newsvendor loss on `[s, t]`. -/
noncomputable def quadEmpMinimizer (D : ℕ → ℝ) (s t : ℕ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, D k

/-- When sample demands lie in `[0, xBar]`, `quadEmpMinimizer` belongs to `[0, xBar]`. -/
theorem quadEmpMinimizer_mem_Icc {xBar : ℝ} {D : ℕ → ℝ} {s t : ℕ} (hst : s ≤ t)
    (hD : ∀ k ∈ Finset.Icc s t, D k ∈ Icc 0 xBar) : quadEmpMinimizer D s t ∈ Icc 0 xBar := by
  have hn_pos : (0 : ℝ) < ((t - s + 1 : ℕ) : ℝ) := by positivity
  have hcard : ((Finset.Icc s t).card : ℝ) = ((t - s + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]; congr 1; omega
  refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun k hk ↦ (hD k hk).1), ?_⟩
  have hsum : ∑ k ∈ Finset.Icc s t, D k ≤ ((t - s + 1 : ℕ) : ℝ) * xBar :=
    (Finset.sum_le_sum fun k hk ↦ (hD k hk).2).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, hcard])
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])

/-- Quadratic newsvendor satisfies `IsBoundedProblem` on `[0, xBar]` with `Cf = a * xBar ^ 2`
(`\label{lem:verify1}` (1)). -/
theorem isBoundedProblem_quadLoss {a xBar : ℝ} (ha : 0 ≤ a) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} {T : ℕ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hGsupp : ∀ t < T, G t (Icc 0 xBar)ᶜ = 0) :
    IsBoundedProblem (Icc 0 xBar) (quadLoss a) G T xBar (a * xBar ^ 2) := by
  refine ⟨⟨0, ⟨le_rfl, hxBar⟩⟩, convex_Icc 0 xBar, isCompact_Icc, hxBar, ?_,
    mul_nonneg ha (sq_nonneg xBar), fun t ht ↦ ⟨hG t ht, fun x hx ↦ ?_⟩⟩
  · intro x hx y hy; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hx.1, hy.2],
      by linarith [hx.2, hy.1]⟩
  · have _ : IsProbabilityMeasure (G t) := hG t ht
    obtain ⟨hae, _, hint_d2⟩ := ae_mem_and_integrable_of_supp (hGsupp t ht)
    have hint_q : Integrable (quadLoss a x) (G t) := by
      have hcont : Continuous (quadLoss a x) := by unfold quadLoss; fun_prop
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      exact Integrable.of_bound hcont.aestronglyMeasurable M (hae.mono fun d hd ↦ hM d hd)
    refine ⟨hint_q, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hnn : 0 ≤ ∫ d, quadLoss a x d ∂(G t) :=
        integral_nonneg fun d ↦ by rw [quadLoss]; positivity
      linarith [mul_nonneg ha (sq_nonneg xBar)]
    · have hmono := integral_mono_ae hint_q (integrable_const (a * xBar ^ 2))
        (hae.mono fun d hd ↦ (quadLoss_le_mul_sq ha hx hd).2)
      rwa [integral_const, probReal_univ, one_smul] at hmono

/-- Quadratic newsvendor satisfies `IsOptOracle` via `quadEmpMinimizer` (`\label{lem:verify1}`
(2)). -/
theorem isOptOracle_quadLoss {a xBar : ℝ} (ha : 0 ≤ a) :
    IsOptOracle (Icc 0 xBar) (Icc 0 xBar) (quadLoss a)
      (fun D s t _ ↦ quadEmpMinimizer D s t) := by
  intro D s t ε hst hD hε
  refine ⟨quadEmpMinimizer_mem_Icc hst hD, fun x _ ↦ ?_⟩
  set xM := quadEmpMinimizer D s t
  have hn_pos : (0 : ℝ) < ((t - s + 1 : ℕ) : ℝ) := by positivity
  have hcard : ((Finset.Icc s t).card : ℝ) = ((t - s + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]; congr 1; omega
  have hsum_zero : ∑ k ∈ Finset.Icc s t, (xM - D k) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have hmul : ((t - s + 1 : ℕ) : ℝ) * xM = ∑ k ∈ Finset.Icc s t, D k := by
      dsimp only [xM, quadEmpMinimizer]
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    linarith
  have hdiff_sum : ∑ k ∈ Finset.Icc s t, quadLoss a x (D k) -
      ∑ k ∈ Finset.Icc s t, quadLoss a xM (D k) =
      ((t - s + 1 : ℕ) : ℝ) * (a * (x - xM) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ k : ℕ, quadLoss a x (D k) - quadLoss a xM (D k) =
        a * (x - xM) ^ 2 + 2 * a * (x - xM) * (xM - D k) := fun k ↦ by
      simp only [quadLoss]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      ← Finset.mul_sum, hsum_zero, mul_zero, add_zero]
  have hobj : empObjInterval (quadLoss a) D s t xM ≤ empObjInterval (quadLoss a) D s t x := by
    rw [empObjInterval_def, empObjInterval_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
    have hnn : 0 ≤ ((t - s + 1 : ℕ) : ℝ) * (a * (x - xM) ^ 2) := by positivity
    linarith [hdiff_sum, hnn]
  linarith

/-- Quadratic newsvendor satisfies `HasCdfLipObj` with `LF = 2 * a * xBar ^ 2`
(`\label{lem:verify1}` (3)). -/
theorem hasCdfLipObj_quadLoss {a xBar : ℝ} (ha : 0 < a) (hxBar : 0 < xBar) :
    HasCdfLipObj (Icc 0 xBar) (Icc 0 xBar) (quadLoss a) (2 * a * xBar ^ 2) := by
  refine ⟨by positivity, fun μ ν hμ hν hμS hνS x hx ↦ ?_⟩
  obtain ⟨hae₁, _, _⟩ := ae_mem_and_integrable_of_supp hμS
  obtain ⟨hae₂, _, _⟩ := ae_mem_and_integrable_of_supp hνS
  have hcont : Continuous (quadLoss a x) := by unfold quadLoss; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Integrable.of_bound hcont.aestronglyMeasurable M (hae₁.mono fun d hd ↦ hM d hd),
    Integrable.of_bound hcont.aestronglyMeasurable M (hae₂.mono fun d hd ↦ hM d hd), ?_⟩
  exact abs_integral_quadLoss_sub_le ha hxBar hx hμS hνS fun y ↦
    abs_cdf_sub_le_kolmogorovSmirnovDist μ ν y

/-- Quadratic newsvendor satisfies `HasPLCondition` with `μPL = a⁻¹` (`\label{lem:verify1}` (4)). -/
theorem hasPLCondition_quadLoss {a xBar : ℝ} (ha : 0 < a) {G : ℕ → Measure ℝ} {T : ℕ}
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) (hGsupp : ∀ t < T, G t (Icc 0 xBar)ᶜ = 0) :
    HasPLCondition (Icc 0 xBar) (quadLoss a) (quadGrad a) G T a⁻¹ := by
  refine ⟨inv_pos.mpr ha, fun t ht x hx ↦ ?_⟩
  have _ : IsProbabilityMeasure (G t) := hG t ht
  obtain ⟨hae, hint_d, _⟩ := ae_mem_and_integrable_of_supp (hGsupp t ht)
  have hint_g : Integrable (quadGrad a x) (G t) := by
    have hcont : Continuous (quadGrad a x) := by unfold quadGrad; fun_prop
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable M (hae.mono fun d hd ↦ hM d hd)
  refine ⟨hint_g, (hasDerivAt_quadCost (hGsupp t ht) x).hasGradientAt, fun xStar hxStar ↦ ?_⟩
  obtain ⟨hxM_mem, _, hpl⟩ := quadCost_pl_inequality (xBar := xBar) ha (hGsupp t ht) hx
  have hmin : ∫ d, quadLoss a (∫ y, y ∂(G t)) d ∂(G t) ≤ ∫ d, quadLoss a xStar d ∂(G t) := by
    have hderiv := fun z (_ : z ∈ Icc 0 xBar) ↦ @hasDerivAt_quadCost a xBar (G t) _ (hGsupp t ht) z
    have hstat : ∫ d, quadGrad a (∫ y, y ∂(G t)) d ∂(G t) = 0 := by
      rw [show (fun y ↦ quadGrad a (∫ z, z ∂(G t)) y) =
          fun y ↦ 2 * a * (∫ z, z ∂(G t)) - (2 * a) * y by ext y; rw [quadGrad]; ring,
        integral_sub (integrable_const _) (hint_d.const_mul (2 * a)),
        integral_const, probReal_univ, one_smul, integral_const_mul, sub_self]
    have hlow := (strongConvexOn_Icc_pl_inequality (strongConvexOn_quadCost (hGsupp t ht))
      (by positivity) hderiv hxM_mem (Or.inl hstat) hxStar).1
    linarith
  rw [Real.norm_eq_abs, sq_abs]
  linarith

/-- Quadratic newsvendor satisfies `IsGradOptOracle` for every `ε > 0` via `quadEmpMinimizer`
(`\label{lem:verify1}` (5)). -/
theorem isGradOptOracle_quadGrad (a xBar : ℝ) :
    IsGradOptOracle (Icc 0 xBar) (Icc 0 xBar) (quadGrad a)
      (fun D s t _ ↦ quadEmpMinimizer D s t) := by
  intro D s t ε hst hD hε
  refine ⟨quadEmpMinimizer_mem_Icc hst hD, ?_⟩
  have hn_pos : (0 : ℝ) < ((t - s + 1 : ℕ) : ℝ) := by positivity
  have hcard : ((Finset.Icc s t).card : ℝ) = ((t - s + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]; congr 1; omega
  have hzero : empGradInterval (quadGrad a) D s t (quadEmpMinimizer D s t) = 0 := by
    simp only [empGradInterval_def, smul_eq_mul, quadGrad]
    have hsum_eq : ∑ k ∈ Finset.Icc s t, D k =
        ((t - s + 1 : ℕ) : ℝ) * quadEmpMinimizer D s t := by
      dsimp only [quadEmpMinimizer]; rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    have hsum_zero : ∑ k ∈ Finset.Icc s t, 2 * a * (quadEmpMinimizer D s t - D k) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        ← Finset.mul_sum, hsum_eq]
      ring
    rw [hsum_zero, mul_zero]
  rw [hzero, norm_zero]; exact hε.le

/-- Quadratic newsvendor gradient satisfies `HasCdfLipGrad` with repaired constant
`Lg = 2 * a * xBar` (`\label{lem:verify1}` (6)). -/
theorem hasCdfLipGrad_quadGrad {a xBar : ℝ} (ha : 0 < a) (hxBar : 0 < xBar) :
    HasCdfLipGrad (Icc 0 xBar) (Icc 0 xBar) (quadGrad a) (2 * a * xBar) := by
  refine ⟨by positivity, fun μ ν hμ hν hμS hνS x _ ↦ ?_⟩
  obtain ⟨hae₁, _, _⟩ := ae_mem_and_integrable_of_supp hμS
  obtain ⟨hae₂, _, _⟩ := ae_mem_and_integrable_of_supp hνS
  have hcont : Continuous (quadGrad a x) := by unfold quadGrad; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Integrable.of_bound hcont.aestronglyMeasurable M (hae₁.mono fun d hd ↦ hM d hd),
    Integrable.of_bound hcont.aestronglyMeasurable M (hae₂.mono fun d hd ↦ hM d hd), ?_⟩
  rw [Real.norm_eq_abs]
  exact abs_integral_quadGrad_sub_le ha hxBar hμS hνS fun y ↦
    abs_cdf_sub_le_kolmogorovSmirnovDist μ ν y

/-- First-price auction satisfies `IsBoundedProblem` on `[0, 1]` with `diamX = 1`, `Cf = 1`
(`\label{lem:verify3}`). -/
theorem isBoundedProblem_auctionLoss {v : ℝ} (hv : v ∈ Icc 0 1) {G : ℕ → Measure ℝ} {T : ℕ}
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) :
    IsBoundedProblem (Icc 0 1) (auctionLoss v) G T 1 1 := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, convex_Icc 0 1, isCompact_Icc, zero_le_one, ?_,
    zero_le_one, fun t ht ↦ ⟨hG t ht, fun x hx ↦ ?_⟩⟩
  · intro x hx y hy; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hx.1, hy.2],
      by linarith [hx.2, hy.1]⟩
  · have _ : IsProbabilityMeasure (G t) := hG t ht
    have hmeas : Measurable (auctionLoss v x) := by
      rw [show auctionLoss v x = fun d ↦ (x - v) * (Iic x).indicator (fun _ ↦ (1 : ℝ)) d by
        ext d; simp [auctionLoss, Set.indicator_apply]]
      exact measurable_const.mul (measurable_const.indicator measurableSet_Iic)
    refine ⟨Integrable.of_bound hmeas.aestronglyMeasurable |x - v| (ae_of_all _ fun d ↦ ?_),
      abs_integral_auctionLoss_le_one hv hx (G t)⟩
    rw [Real.norm_eq_abs, auctionLoss, abs_mul]; split_ifs <;> simp

/-- First-price auction satisfies `IsOptOracle` via `auctionEmpMinimizer`
(`\label{lem:verify3}`). -/
theorem isOptOracle_auctionLoss (v : ℝ) :
    IsOptOracle (Icc 0 1) (Icc 0 1) (auctionLoss v)
      (fun D s t _ ↦ auctionEmpMinimizer v D s t) := by
  intro D s t ε _hst hD hε
  refine ⟨auctionEmpMinimizer_mem_Icc v hD, fun x hx ↦ ?_⟩
  change empAuctionObj v D s t (auctionEmpMinimizer v D s t) - empAuctionObj v D s t x ≤ ε
  linarith [empAuctionObj_auctionEmpMinimizer_le v D s t hx]

/-- First-price auction satisfies `HasCdfLipObj` on `[0, 1]` with `LF = 1`
(`\label{lem:verify3}`). -/
theorem hasCdfLipObj_auctionLoss {v : ℝ} (hv : v ∈ Icc 0 1) :
    HasCdfLipObj (Icc 0 1) (Icc 0 1) (auctionLoss v) 1 := by
  refine ⟨zero_le_one, fun μ ν hμ hν _ _ x hx ↦ ?_⟩
  have hint : ∀ (ρ : Measure ℝ), IsProbabilityMeasure ρ → Integrable (auctionLoss v x) ρ :=
    fun ρ _ ↦ by
      have hmeas : Measurable (auctionLoss v x) := by
        rw [show auctionLoss v x = fun d ↦ (x - v) * (Iic x).indicator (fun _ ↦ (1 : ℝ)) d by
          ext d; simp [auctionLoss, Set.indicator_apply]]
        exact measurable_const.mul (measurable_const.indicator measurableSet_Iic)
      exact Integrable.of_bound hmeas.aestronglyMeasurable |x - v| (ae_of_all _ fun d ↦ by
        rw [Real.norm_eq_abs, auctionLoss, abs_mul]; split_ifs <;> simp)
  exact ⟨hint μ hμ, hint ν hν, by
    simpa only [one_mul] using abs_integral_auctionLoss_sub_le hv hx fun y ↦
      abs_cdf_sub_le_kolmogorovSmirnovDist μ ν y⟩


end ApplicationInstantiations

/-! ### 4. Supply-Uncertainty Verifications -/
section SupplyUncertaintyVerification

/-- Random-capacity quadratic procurement loss `F(x, d, z) = a * (min x z - d) ^ 2`
(`\label{subsec:app2}`, `\label{appendix:app2}`). -/
def capLoss (a x d z : ℝ) : ℝ := a * (min x z - d) ^ 2

lemma capLoss_def (a x d z : ℝ) : capLoss a x d z = a * (min x z - d) ^ 2 := rfl

/-- Pointwise bound `0 ≤ capLoss a x d z ≤ a * xBar ^ 2` when `x, d ∈ [0, xBar]` and `0 ≤ z`. -/
lemma capLoss_le_mul_sq {a xBar x d z : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc 0 xBar) (hd : d ∈ Icc 0 xBar) (hz : 0 ≤ z) :
    0 ≤ capLoss a x d z ∧ capLoss a x d z ≤ a * xBar ^ 2 := by
  refine ⟨by rw [capLoss_def]; positivity, ?_⟩
  rw [capLoss_def, ← sq_abs (min x z - d)]
  have hm : min x z ∈ Icc 0 xBar := ⟨le_min hx.1 hz, (min_le_left x z).trans hx.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hm.1, hd.2], by linarith [hm.2, hd.1]⟩) 2) ha

/-- Pointwise bound `0 ≤ yieldLoss a x d z ≤ a * xBar ^ 2` when `x, d ∈ [0, xBar]` and
`z ∈ [0, 1]`. -/
lemma yieldLoss_le_mul_sq {a xBar x d z : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc 0 xBar) (hd : d ∈ Icc 0 xBar) (hz : z ∈ Icc 0 1) :
    0 ≤ yieldLoss a x d z ∧ yieldLoss a x d z ≤ a * xBar ^ 2 := by
  refine ⟨by rw [yieldLoss_def]; positivity, ?_⟩
  rw [yieldLoss_def, ← sq_abs (z * x - d)]
  have hzx : z * x ∈ Icc 0 xBar :=
    ⟨mul_nonneg hz.1 hx.1, by nlinarith [hz.1, hz.2, hx.1, hx.2]⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hzx.1, hd.2], by linarith [hzx.2, hd.1]⟩) 2) ha

/-- Boundedness of the expected random-capacity procurement objective on `[0, xBar]`:
`0 ≤ ∫ ω, capLoss a x (D ω) (Z ω) ∂μ ≤ a * xBar ^ 2` when `0 ≤ a`, `0 ≤ Z` a.e., and
`D ∈ [0, xBar]` a.e. (`\label{subsec:app2}`). -/
theorem capObj_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a xBar x : ℝ} (ha : 0 ≤ a) {Z D : Ω → ℝ} (hZ_meas : Measurable Z) (hD_meas : Measurable D)
    (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hD_mem : ∀ᵐ ω ∂μ, D ω ∈ Icc 0 xBar)
    (hx : x ∈ Icc 0 xBar) :
    0 ≤ ∫ ω, capLoss a x (D ω) (Z ω) ∂μ ∧
      ∫ ω, capLoss a x (D ω) (Z ω) ∂μ ≤ a * xBar ^ 2 := by
  have hae : ∀ᵐ ω ∂μ, 0 ≤ capLoss a x (D ω) (Z ω) ∧ capLoss a x (D ω) (Z ω) ≤ a * xBar ^ 2 :=
    hZ_nonneg.mp (hD_mem.mono fun ω hD hZ ↦ capLoss_le_mul_sq ha hx hD hZ)
  have hmeas : Measurable (fun ω ↦ capLoss a x (D ω) (Z ω)) :=
    measurable_const.mul (((measurable_const.min hZ_meas).sub hD_meas).pow_const 2)
  have hint : Integrable (fun ω ↦ capLoss a x (D ω) (Z ω)) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable (a * xBar ^ 2)
      (hae.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  refine ⟨integral_nonneg fun ω ↦ by rw [capLoss_def]; positivity, ?_⟩
  have hmono := integral_mono_ae hint (integrable_const (a * xBar ^ 2)) (hae.mono fun _ hω ↦ hω.2)
  rwa [integral_const, probReal_univ, one_smul] at hmono

/-- Boundedness of the expected random-yield procurement objective on `[0, xBar]`:
`0 ≤ ∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ ≤ a * xBar ^ 2` when `0 ≤ a`, `Z ∈ [0, 1]` a.e., and
`D ∈ [0, xBar]` a.e. (`\label{subsec:app2}`). -/
theorem yieldObj_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a xBar x : ℝ} (ha : 0 ≤ a) {Z D : Ω → ℝ} (hZ_meas : Measurable Z) (hD_meas : Measurable D)
    (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ Icc 0 1) (hD_mem : ∀ᵐ ω ∂μ, D ω ∈ Icc 0 xBar)
    (hx : x ∈ Icc 0 xBar) :
    0 ≤ ∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ ∧
      ∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ ≤ a * xBar ^ 2 := by
  have hae : ∀ᵐ ω ∂μ,
      0 ≤ yieldLoss a x (D ω) (Z ω) ∧ yieldLoss a x (D ω) (Z ω) ≤ a * xBar ^ 2 :=
    hZ_mem.mp (hD_mem.mono fun ω hD hZ ↦ yieldLoss_le_mul_sq ha hx hD hZ)
  have hmeas : Measurable (fun ω ↦ yieldLoss a x (D ω) (Z ω)) :=
    measurable_const.mul (((hZ_meas.mul measurable_const).sub hD_meas).pow_const 2)
  have hint : Integrable (fun ω ↦ yieldLoss a x (D ω) (Z ω)) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable (a * xBar ^ 2)
      (hae.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  refine ⟨integral_nonneg fun ω ↦ by rw [yieldLoss_def]; positivity, ?_⟩
  have hmono := integral_mono_ae hint (integrable_const (a * xBar ^ 2)) (hae.mono fun _ hω ↦ hω.2)
  rwa [integral_const, probReal_univ, one_smul] at hmono

private lemma integrable_min_const_verify {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_int : Integrable Z μ) (x : ℝ) :
    Integrable (fun ω ↦ min x (Z ω)) μ := by
  rw [show (fun ω ↦ min x (Z ω)) = fun ω ↦ 2⁻¹ * (x + Z ω - |x - Z ω|) by
    ext ω; rcases le_total x (Z ω) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring]
  exact (((integrable_const x).add hZ_int).sub ((integrable_const x).sub hZ_int).abs).const_mul _

private lemma integrable_min_const_sq_verify {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ) (x : ℝ) :
    Integrable (fun ω ↦ min x (Z ω) ^ 2) μ :=
  ((integrable_const (x ^ 2)).add hZ_sq).mono'
    ((measurable_const.min hZ_meas).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases min_cases x (Z ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact le_add_of_nonneg_right (sq_nonneg (Z ω))
      · exact le_add_of_nonneg_left (sq_nonneg x))

private lemma min_sq_sub_min_sq_bounds_verify {x₁ x₂ z : ℝ} (h12 : x₁ ≤ x₂) :
    2 * x₁ * (min x₂ z - min x₁ z) ≤ min x₂ z ^ 2 - min x₁ z ^ 2 ∧
      min x₂ z ^ 2 - min x₁ z ^ 2 ≤ 2 * x₂ * (min x₂ z - min x₁ z) := by
  have hdiff : 0 ≤ min x₂ z - min x₁ z := sub_nonneg.mpr (min_le_min_right z h12)
  rw [show min x₂ z ^ 2 - min x₁ z ^ 2 = (min x₂ z + min x₁ z) * (min x₂ z - min x₁ z) by ring]
  refine ⟨?_, mul_le_mul_of_nonneg_right
    (by linarith [min_le_left x₂ z, (min_le_left x₁ z).trans h12]) hdiff⟩
  by_cases hEq : min x₂ z - min x₁ z = 0
  · simp [hEq]
  · have hz : x₁ ≤ z := by
      by_contra hlt; push Not at hlt
      exact hEq (by rw [min_eq_right hlt.le, min_eq_right (hlt.le.trans h12), sub_self])
    exact mul_le_mul_of_nonneg_right (by linarith [min_eq_left hz, le_min h12 hz]) hdiff

private lemma hasDerivAt_integral_min_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ) (hZ_cont : Continuous (cdf (μ.map Z))) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ ω, min y (Z ω) ^ 2 ∂μ) (2 * x * (1 - cdf (μ.map Z) x)) x := by
  let h₂ : ℝ → ℝ := fun y ↦ ∫ ω, min y (Z ω) ^ 2 ∂μ
  let φ : ℝ → ℝ := capTransform μ Z
  have hs_diff : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ →
      2 * x₁ * (φ x₂ - φ x₁) ≤ h₂ x₂ - h₂ x₁ ∧ h₂ x₂ - h₂ x₁ ≤ 2 * x₂ * (φ x₂ - φ x₁) := by
    intro x₁ x₂ h12
    have hm1 := integrable_min_const_verify hZ_int x₁
    have hm2 := integrable_min_const_verify hZ_int x₂
    have hs1 := integrable_min_const_sq_verify hZ_meas hZ_sq x₁
    have hs2 := integrable_min_const_sq_verify hZ_meas hZ_sq x₂
    have hlo := integral_mono ((hm2.sub hm1).const_mul (2 * x₁)) (hs2.sub hs1)
      fun ω ↦ (min_sq_sub_min_sq_bounds_verify h12).1
    have hhi := integral_mono (hs2.sub hs1) ((hm2.sub hm1).const_mul (2 * x₂))
      fun ω ↦ (min_sq_sub_min_sq_bounds_verify h12).2
    dsimp only [Pi.sub_apply] at hlo hhi
    rw [integral_const_mul, integral_sub hm2 hm1] at hlo hhi
    rw [integral_sub hs2 hs1] at hlo hhi
    exact ⟨hlo, hhi⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let s : ℝ → ℝ := fun t ↦ t⁻¹ * (φ (x + t) - φ x)
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      min (2 * x * s t) (2 * (x + t) * s t) ≤ t⁻¹ * (h₂ (x + t) - h₂ x) ∧
        t⁻¹ * (h₂ (x + t) - h₂ x) ≤ max (2 * x * s t) (2 * (x + t) * s t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · obtain ⟨hlo, hhi⟩ := hs_diff (by linarith : x + t ≤ x)
      have hnp : 0 ≤ (-t)⁻¹ := inv_nonneg.mpr (neg_nonneg.mpr ht_neg.le)
      have hquot : t⁻¹ * (h₂ (x + t) - h₂ x) = (-t)⁻¹ * (h₂ x - h₂ (x + t)) := by
        field_simp [ht_ne]; ring
      have hsqu : s t = (-t)⁻¹ * (φ x - φ (x + t)) := by
        dsimp only [s]; field_simp [ht_ne]; ring
      refine ⟨le_trans (min_le_right _ _) ?_, le_trans ?_ (le_max_left _ _)⟩
      · rw [hquot, hsqu]
        exact (by ring : 2 * (x + t) * ((-t)⁻¹ * (φ x - φ (x + t))) =
          (-t)⁻¹ * (2 * (x + t) * (φ x - φ (x + t)))).trans_le
          (mul_le_mul_of_nonneg_left hlo hnp)
      · rw [hquot, hsqu]
        exact (mul_le_mul_of_nonneg_left hhi hnp).trans_eq (by ring)
    · obtain ⟨hlo, hhi⟩ := hs_diff (by linarith : x ≤ x + t)
      have htp : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
      refine ⟨le_trans (min_le_left _ _) ?_, le_trans ?_ (le_max_right _ _)⟩
      · exact (by dsimp only [s]; ring : 2 * x * s t = t⁻¹ * (2 * x * (φ (x + t) - φ x))).trans_le
          (mul_le_mul_of_nonneg_left hlo htp)
      · exact (mul_le_mul_of_nonneg_left hhi htp).trans_eq (by dsimp only [s]; ring)
  have hs_tend : Tendsto s (𝓝[≠] 0) (𝓝 (1 - cdf (μ.map Z) x)) := by
    simpa [s, smul_eq_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_capTransform hZ_meas hZ_int hZ_cont x)
  have hx_tend : Tendsto (fun t : ℝ ↦ 2 * (x + t)) (𝓝[≠] 0) (𝓝 (2 * x)) := by
    have hc : Continuous (fun t : ℝ ↦ 2 * (x + t)) := by fun_prop
    simpa [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ ↦ 2 * x * s t) (𝓝[≠] 0) (𝓝 (2 * x * (1 - cdf (μ.map Z) x))) :=
    tendsto_const_nhds.mul hs_tend
  have h2 : Tendsto (fun t : ℝ ↦ 2 * (x + t) * s t) (𝓝[≠] 0)
      (𝓝 (2 * x * (1 - cdf (μ.map Z) x))) := hx_tend.mul hs_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h1.min h2) (by simpa using h1.max h2)
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Exact gradient of the expected random-capacity procurement objective
`y ↦ ∫ ω, capLoss a y (D ω) (Z ω) ∂μ` at every `x : ℝ` when `D` and `Z` are independent and
`Z` has continuous CDF (`\label{appendix:app2}`). -/
theorem hasGradientAt_capObj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (a : ℝ) {Z D : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_int : Integrable Z μ) (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hZ_cont : Continuous (cdf (μ.map Z))) (hDZ : IndepFun D Z μ)
    (hD_int : Integrable D μ) (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ) (x : ℝ) :
    HasGradientAt (fun y ↦ ∫ ω, capLoss a y (D ω) (Z ω) ∂μ)
      (2 * a * (x - ∫ ω, D ω ∂μ) * (1 - cdf (μ.map Z) x)) x := by
  have hdecomp : ∀ y : ℝ, ∫ ω, capLoss a y (D ω) (Z ω) ∂μ =
      a * (∫ ω, min y (Z ω) ^ 2 ∂μ) - 2 * a * (∫ ω, D ω ∂μ) * capTransform μ Z y +
        a * ∫ ω, D ω ^ 2 ∂μ := fun y ↦ by
    have hint_s2 := integrable_min_const_sq_verify hZ_meas hZ_sq y
    have hint_s := integrable_min_const_verify hZ_int y
    have hint_prod : Integrable (fun ω ↦ D ω * min y (Z ω)) μ := by
      refine (hD_sq.add hint_s2).mono' (hD_int.aestronglyMeasurable.mul hint_s.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hsq : 0 ≤ (|D ω| - |min y (Z ω)|) ^ 2 := sq_nonneg _
          have hd_sq : |D ω| ^ 2 = D ω ^ 2 := sq_abs _
          have hm_sq : |min y (Z ω)| ^ 2 = min y (Z ω) ^ 2 := sq_abs _
          change |D ω| * |min y (Z ω)| ≤ D ω ^ 2 + min y (Z ω) ^ 2; nlinarith)
    have hmul_eq : ∫ ω, D ω * min y (Z ω) ∂μ = (∫ ω, D ω ∂μ) * capTransform μ Z y :=
      (hDZ.comp measurable_id (measurable_const.min measurable_id)).integral_fun_mul_eq_mul_integral
        hD_int.aestronglyMeasurable hint_s.aestronglyMeasurable
    have hexp : (fun ω ↦ capLoss a y (D ω) (Z ω)) =
        fun ω ↦ (a * min y (Z ω) ^ 2 - 2 * a * (D ω * min y (Z ω))) + a * D ω ^ 2 := by
      ext ω; rw [capLoss_def]; ring
    have hint_sub : Integrable (fun ω ↦ a * min y (Z ω) ^ 2 - 2 * a * (D ω * min y (Z ω))) μ :=
      (hint_s2.const_mul a).sub (hint_prod.const_mul (2 * a))
    rw [hexp, integral_add hint_sub (hD_sq.const_mul a),
      integral_sub (hint_s2.const_mul a) (hint_prod.const_mul (2 * a)),
      integral_const_mul, integral_const_mul, integral_const_mul, hmul_eq]; ring
  rw [funext hdecomp]
  have hd1 := (hasDerivAt_integral_min_sq hZ_meas hZ_int hZ_sq hZ_cont x).const_mul a
  have hd2 := (hasDerivAt_capTransform hZ_meas hZ_int hZ_cont x).const_mul (2 * a * ∫ ω, D ω ∂μ)
  have hd3 := hasDerivAt_const x (a * ∫ ω, D ω ^ 2 ∂μ)
  exact ((hd1.sub hd2).add hd3).congr_deriv (by ring) |>.hasGradientAt'

/-- Explicit PL inequality for the random-capacity procurement problem combining
`capObj_pl_inequality` and `hasGradientAt_capObj` (`\label{appendix:app2}`). -/
theorem capObj_pl_inequality_explicit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a xBar : ℝ} (ha : 0 < a) (hxBar : 0 < xBar)
    {Z D : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hZ_int : Integrable Z μ) (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hZ_cont : Continuous (cdf (μ.map Z))) (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω})
    (hDZ : IndepFun D Z μ) (hD_int : Integrable D μ) (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ)
    {x xStar : ℝ} (hx : x ∈ Icc 0 xBar) (hxStar : xStar ∈ Icc 0 xBar) :
    (∫ ω, capLoss a x (D ω) (Z ω) ∂μ) - (∫ ω, capLoss a xStar (D ω) (Z ω) ∂μ) ≤
      ((μ.real {ω | xBar ≤ Z ω})⁻¹ ^ 2 / (4 * a)) *
        (2 * a * (x - ∫ ω, D ω ∂μ) * (1 - cdf (μ.map Z) x)) ^ 2 :=
  capObj_pl_inequality ha hxBar hZ_meas hZ_nonneg hZ_int hZ_sq hZ_cont hZ_tail hDZ hD_int hD_sq
    hx hxStar (hasGradientAt_capObj a hZ_meas hZ_int hZ_sq hZ_cont hDZ hD_int hD_sq x)

/-- Empirical random-yield procurement objective over `[s, t]`. -/
noncomputable def empYieldObj (a : ℝ) (D Z : ℕ → ℝ) (s t : ℕ) (x : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, yieldLoss a x (D k) (Z k)

lemma empYieldObj_def (a : ℝ) (D Z : ℕ → ℝ) (s t : ℕ) (x : ℝ) :
    empYieldObj a D Z s t x =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, yieldLoss a x (D k) (Z k) := rfl

/-- Clamped empirical least-squares minimizer for the random-yield procurement objective on
`[0, xBar]` (`\label{subsec:app2}`). -/
noncomputable def yieldEmpMinimizer (D Z : ℕ → ℝ) (xBar : ℝ) (s t : ℕ) : ℝ :=
  min xBar (max 0 ((∑ k ∈ Finset.Icc s t, Z k * D k) / (∑ k ∈ Finset.Icc s t, Z k ^ 2)))

lemma yieldEmpMinimizer_def (D Z : ℕ → ℝ) (xBar : ℝ) (s t : ℕ) :
    yieldEmpMinimizer D Z xBar s t =
      min xBar (max 0 ((∑ k ∈ Finset.Icc s t, Z k * D k) /
        (∑ k ∈ Finset.Icc s t, Z k ^ 2))) := rfl

/-- When `0 ≤ xBar`, `yieldEmpMinimizer` belongs to `[0, xBar]`. -/
theorem yieldEmpMinimizer_mem_Icc (D Z : ℕ → ℝ) {xBar : ℝ} (hxBar : 0 ≤ xBar) (s t : ℕ) :
    yieldEmpMinimizer D Z xBar s t ∈ Icc 0 xBar :=
  ⟨le_min hxBar (le_max_left 0 _), min_le_left xBar _⟩

/-- `yieldEmpMinimizer` minimizes `empYieldObj a D Z s t` over all `x ∈ [0, xBar]` when `0 ≤ a`
and `0 ≤ xBar` (`\label{subsec:app2}`). -/
theorem yieldEmpMinimizer_le {a xBar x : ℝ} (ha : 0 ≤ a) (hxBar : 0 ≤ xBar)
    (hx : x ∈ Icc 0 xBar) (D Z : ℕ → ℝ) (s t : ℕ) :
    empYieldObj a D Z s t (yieldEmpMinimizer D Z xBar s t) ≤ empYieldObj a D Z s t x := by
  set xM := yieldEmpMinimizer D Z xBar s t
  set S₂ := ∑ k ∈ Finset.Icc s t, Z k ^ 2
  set S₁ := ∑ k ∈ Finset.Icc s t, Z k * D k
  by_cases hS₂ : S₂ = 0
  · have hZ0 : ∀ k ∈ Finset.Icc s t, Z k = 0 := fun k hk ↦ by
      have hsq : Z k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hS₂ k hk
      exact sq_eq_zero_iff.mp hsq
    refine le_of_eq (congrArg (((t - s + 1 : ℕ) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k hk ↦ ?_))
    simp [yieldLoss_def, hZ0 k hk]
  · have hS₂_pos : 0 < S₂ :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS₂)
    set u := S₁ / S₂
    have hS₁_eq : S₁ = S₂ * u := (mul_div_cancel₀ S₁ hS₂).symm
    have hdiff_sum : ∑ k ∈ Finset.Icc s t, yieldLoss a x (D k) (Z k) -
        ∑ k ∈ Finset.Icc s t, yieldLoss a xM (D k) (Z k) =
        a * S₂ * (x - xM) * (x + xM - 2 * u) := by
      rw [← Finset.sum_sub_distrib]
      have hexp : ∀ k : ℕ, yieldLoss a x (D k) (Z k) - yieldLoss a xM (D k) (Z k) =
          a * (x ^ 2 - xM ^ 2) * Z k ^ 2 - 2 * a * (x - xM) * (Z k * D k) := fun k ↦ by
        simp only [yieldLoss_def]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change a * (x ^ 2 - xM ^ 2) * S₂ - 2 * a * (x - xM) * S₁ = _
      rw [hS₁_eq]; ring
    have hsign : 0 ≤ (x - xM) * (x + xM - 2 * u) := by
      rcases le_or_gt u 0 with hu0 | hu0
      · have hxM : xM = 0 := by
          dsimp only [xM, yieldEmpMinimizer]; rw [max_eq_left hu0, min_eq_right hxBar]
        rw [hxM]; nlinarith [hx.1]
      · rcases le_or_gt u xBar with hux | hux
        · have hxM : xM = u := by
            dsimp only [xM, yieldEmpMinimizer]; rw [max_eq_right hu0.le, min_eq_right hux]
          rw [hxM, show x + u - 2 * u = x - u by ring]; exact mul_self_nonneg _
        · have hxM : xM = xBar := by
            dsimp only [xM, yieldEmpMinimizer]; rw [max_eq_right hu0.le, min_eq_left hux.le]
          rw [hxM]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2) (by linarith [hx.2, hux])
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc s t, yieldLoss a x (D k) (Z k) -
        ∑ k ∈ Finset.Icc s t, yieldLoss a xM (D k) (Z k) := by
      rw [hdiff_sum, mul_assoc (a * S₂)]
      exact mul_nonneg (mul_nonneg ha hS₂_pos.le) hsign
    rw [empYieldObj_def, empYieldObj_def]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hsum_nonneg) (by positivity)

/-- Atomic counterexample showing `Continuous (cdf (μ.map Z))` is required for differentiability
of the random-capacity objective (`hasGradientAt_capObj`): on `Unit` with `μ = Measure.dirac ()`,
`Z ≡ 1 / 2`, `D ≡ 0`, `a = 1`, `xBar = 1`, `y ↦ ∫ ω, capLoss 1 y (D ω) (Z ω) ∂μ` equals
`min y (1 / 2) ^ 2` and admits no gradient at `x = 1 / 2 ∈ [0, 1]` (`\label{appendix:app2}`). -/
theorem not_hasGradientAt_capObj_atomic (g : ℝ) :
    ¬ HasGradientAt
      (fun y ↦ ∫ ω, capLoss 1 y ((fun _ : Unit ↦ (0 : ℝ)) ω) ((fun _ : Unit ↦ (1 / 2 : ℝ)) ω)
        ∂(Measure.dirac ())) g (1 / 2) := by
  intro hg
  let f : ℝ → ℝ := fun y ↦
    ∫ ω, capLoss 1 y ((fun _ : Unit ↦ (0 : ℝ)) ω) ((fun _ : Unit ↦ (1 / 2 : ℝ)) ω)
      ∂(Measure.dirac ())
  have hf_eq : ∀ y : ℝ, f y = min y (1 / 2) ^ 2 := fun y ↦ by
    dsimp only [f]
    rw [show (fun _ : Unit ↦ capLoss 1 y 0 (1 / 2)) = fun _ : Unit ↦ min y (1 / 2) ^ 2 by
      ext; simp [capLoss_def], integral_const, probReal_univ, one_smul]
  have hd : HasDerivAt f g (1 / 2) := hg.hasDerivAt'
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) 1 (1 / 2) := by
    convert hasDerivAt_pow 2 (1 / 2 : ℝ) using 1; norm_num
  have hleft : HasDerivWithinAt f 1 (Iic (1 / 2)) (1 / 2) :=
    hpow.hasDerivWithinAt.congr
      (fun y hy ↦ by rw [hf_eq, min_eq_left hy]) (by rw [hf_eq, min_eq_left le_rfl])
  have hright : HasDerivWithinAt f 0 (Ici (1 / 2)) (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2)).hasDerivWithinAt.congr
      (fun y hy ↦ by rw [hf_eq, min_eq_right hy]) (by rw [hf_eq, min_eq_right le_rfl])
  have hg1 : g = 1 := (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hleft
  have hg0 : g = 0 := (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hright
  linarith

end SupplyUncertaintyVerification

end Papers.arxiv_2509_18709
