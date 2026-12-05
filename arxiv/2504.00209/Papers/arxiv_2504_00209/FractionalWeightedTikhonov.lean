module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Pang, Jun Wang, "A new iterated
   Tikhonov regularization method for Fredholm integral equation of first kind",
   arXiv:2504.00209, https://arxiv.org/abs/2504.00209. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00209.OptimalOrder

/-!
# Fractional Weighted Tikhonov Regularization (`R_{\alpha, l}^r`) and Optimal Order

Formalizes Definition 3.1 (`\label{def:Rlr}`, `\label{eq:newfilter}`, `\label{eq:new Ra}`) and
Theorem 3.2 (optimal order on $X_{\sigma, E}$ for $0 < \sigma \le 2$ and $\mathcal{O}(\alpha)$
converse into $X_2$) from Section 3 of Pang & Wang (`arXiv:2504.00209`).

## Main declarations

- Filter and operator (`\label{def:Rlr}`, `\label{eq:newfilter}`, `\label{eq:new Ra}`):
  `fracWeightedFilter`, `fracWeightedFilter_eq_rpow_one`, `isFilterFunction_fracWeightedFilter`,
  `fracWeightedOp`, `fracWeightedOp_zero_one_eq_tikhonovOp`.
- Optimal order & converse (Section 3, Theorem 3.2):
  `fracWeightedFilter_B1`, `fracWeightedFilter_zero_B1`, `fracWeightedFilter_B2`,
  `isOptimalOrder_fracWeightedOp`, `isOptimalOrder_fracWeightedOp_zero`,
  `mem_unionSourceSet_two_of_bias_isBigO`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2504_00209

/-! ### Fractional Weighted Tikhonov Filter and Operator (`\label{def:Rlr}`) -/

section FilterAndOperator

/-- Fractional weighted Tikhonov filter function (`\label{eq:newfilter}`):
`q_l^r(α, μ) = μ ^ (2 * r) / (α * (1 - (μ / μ₁) ^ 2) ^ l + μ ^ 2) ^ r`.
Specializes to Weighted-II Tikhonov at `r = 1`, fractional Tikhonov at `l = 0`, and classical
Tikhonov at `l = 0, r = 1`. -/
noncomputable def fracWeightedFilter (μ₁ : ℝ) (l : ℕ) (r α μ : ℝ) : ℝ :=
  μ ^ (2 * r) / (α * (1 - (μ / μ₁) ^ 2) ^ l + μ ^ 2) ^ r

theorem fracWeightedFilter_def (μ₁ : ℝ) (l : ℕ) (r α μ : ℝ) :
    fracWeightedFilter μ₁ l r α μ =
      μ ^ (2 * r) / (α * (1 - (μ / μ₁) ^ 2) ^ l + μ ^ 2) ^ r := rfl

/-- At `l = 0` and `r = 1`, `fracWeightedFilter` reduces to `tikhonovFilter`
(`\label{eq:Tik filter}`). -/
theorem fracWeightedFilter_zero_one (μ₁ α μ : ℝ) :
    fracWeightedFilter μ₁ 0 1 α μ = tikhonovFilter α μ := by
  simp [fracWeightedFilter, tikhonovFilter_def]

/-- Weight factor `w_l(μ₁, μ) = (1 - (μ / μ₁) ^ 2) ^ l` satisfies `0 ≤ w_l ≤ 1` for `0 ≤ μ ≤ μ₁`. -/
theorem weight_factor_nonneg {μ₁ μ : ℝ} (l : ℕ) (hμ0 : 0 ≤ μ) (hμμ₁ : μ ≤ μ₁) :
    0 ≤ (1 - (μ / μ₁) ^ 2) ^ l := by
  rcases eq_or_lt_of_le (hμ0.trans hμμ₁) with rfl | hμ₁
  · have : μ = 0 := le_antisymm hμμ₁ hμ0
    subst this; simp
  · have hdiv : μ / μ₁ ≤ 1 := (div_le_one hμ₁).mpr hμμ₁
    have hsq : (μ / μ₁) ^ 2 ≤ 1 := by nlinarith [div_nonneg hμ0 hμ₁.le]
    exact pow_nonneg (sub_nonneg.mpr hsq) l

theorem weight_factor_le_one {μ₁ μ : ℝ} (l : ℕ) (hμ0 : 0 ≤ μ) (hμμ₁ : μ ≤ μ₁) :
    (1 - (μ / μ₁) ^ 2) ^ l ≤ 1 := by
  rcases eq_or_lt_of_le (hμ0.trans hμμ₁) with rfl | hμ₁
  · have : μ = 0 := le_antisymm hμμ₁ hμ0
    subst this; simp
  · have hsub0 : 0 ≤ 1 - (μ / μ₁) ^ 2 :=
      sub_nonneg.mpr (by nlinarith [div_nonneg hμ0 hμ₁.le, (div_le_one hμ₁).mpr hμμ₁])
    have hsub1 : 1 - (μ / μ₁) ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
    exact pow_le_one₀ hsub0 hsub1

/-- Strictly positive weight factor when `l = 0` or `0 ≤ μ < μ₁`. -/
theorem weight_factor_pos {μ₁ μ : ℝ} (l : ℕ) (hμ0 : 0 ≤ μ)
    (hcase : l = 0 ∨ μ < μ₁) :
    0 < (1 - (μ / μ₁) ^ 2) ^ l := by
  rcases hcase with rfl | hlt
  · simp
  · have hμ₁ : 0 < μ₁ := hμ0.trans_lt hlt
    have hdiv : μ / μ₁ < 1 := (div_lt_one hμ₁).mpr hlt
    have hsq : (μ / μ₁) ^ 2 < 1 := by nlinarith [div_nonneg hμ0 hμ₁.le]
    exact pow_pos (sub_pos.mpr hsq) l

/-- Positivity of the denominator `α * (1 - (μ / μ₁) ^ 2) ^ l + μ ^ 2`. -/
theorem fracWeightedDenom_pos {μ₁ α μ : ℝ} (l : ℕ) (hα : 0 < α) (hμ : 0 < μ) (hμμ₁ : μ ≤ μ₁) :
    0 < α * (1 - (μ / μ₁) ^ 2) ^ l + μ ^ 2 := by
  have hw := weight_factor_nonneg l hμ.le hμμ₁
  have hμsq : 0 < μ ^ 2 := sq_pos_of_pos hμ
  linarith [mul_nonneg hα.le hw]

/-- `q_l^r(α, μ) = (q_l^1(α, μ)) ^ r` for `0 < μ ≤ μ₁`, `0 < α`. -/
theorem fracWeightedFilter_eq_rpow_one {μ₁ α μ r : ℝ} (l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) :
    fracWeightedFilter μ₁ l r α μ = (fracWeightedFilter μ₁ l 1 α μ) ^ r := by
  have hden := fracWeightedDenom_pos l hα hμ hμμ₁
  simp only [fracWeightedFilter, Real.rpow_one, mul_one, Real.rpow_two]
  symm
  rw [Real.div_rpow (sq_nonneg μ) hden.le]
  congr 1
  rw [← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le]
  congr 1

theorem fracWeightedFilter_nonneg {μ₁ α μ r : ℝ} (l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) :
    0 ≤ fracWeightedFilter μ₁ l r α μ := by
  have hden := fracWeightedDenom_pos l hα hμ hμμ₁
  exact div_nonneg (Real.rpow_nonneg hμ.le _) (Real.rpow_nonneg hden.le _)

theorem fracWeightedFilter_le_one {μ₁ α μ r : ℝ} (l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) (hr : 0 < r) :
    fracWeightedFilter μ₁ l r α μ ≤ 1 := by
  rw [fracWeightedFilter_eq_rpow_one l hα hμ hμμ₁]
  have hden := fracWeightedDenom_pos l hα hμ hμμ₁
  have hw := weight_factor_nonneg l hμ.le hμμ₁
  have h1 : fracWeightedFilter μ₁ l 1 α μ ≤ 1 := by
    simp only [fracWeightedFilter, Real.rpow_one, mul_one, Real.rpow_two]
    rw [div_le_one hden]
    linarith [mul_nonneg hα.le hw]
  exact Real.rpow_le_one (fracWeightedFilter_nonneg l hα hμ hμμ₁) h1 hr.le

/-- `1 - q_l^1(α, μ) = a / (a + μ ^ 2)` where `a = α * (1 - (μ / μ₁) ^ 2) ^ l`. -/
theorem one_sub_fracWeightedFilter_one {μ₁ α μ : ℝ} (l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) :
    1 - fracWeightedFilter μ₁ l 1 α μ =
      (α * (1 - (μ / μ₁) ^ 2) ^ l) / (α * (1 - (μ / μ₁) ^ 2) ^ l + μ ^ 2) := by
  have hden := fracWeightedDenom_pos l hα hμ hμμ₁
  simp only [fracWeightedFilter, Real.rpow_one, mul_one, Real.rpow_two]
  rw [one_sub_div hden.ne']
  congr 1; ring

/-- Unified singular-value quotient bound for `fracWeightedFilter` (`r ≥ 1/2`):
`q_l^r(α, μ) / μ ≤ max (√2 / μ₁) (2 ^ (l / 2) * α ^ (-1/2))`. -/
theorem fracWeightedFilter_div_sv_le {μ₁ α μ r : ℝ} (l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) (hr : 1 / 2 ≤ r) :
    fracWeightedFilter μ₁ l r α μ / μ ≤
      max (Real.sqrt 2 / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2) * α ^ (-(1 / 2 : ℝ))) := by
  have hr_pos : 0 < r := by linarith
  have hμ₁ : 0 < μ₁ := hμ.trans_le hμμ₁
  by_cases hhalf : μ₁ / Real.sqrt 2 ≤ μ
  · refine le_trans ?_ (le_max_left _ _)
    have hq1 := fracWeightedFilter_le_one l hα hμ hμμ₁ hr_pos
    calc fracWeightedFilter μ₁ l r α μ / μ
        ≤ 1 / μ := div_le_div_of_nonneg_right hq1 hμ.le
      _ ≤ 1 / (μ₁ / Real.sqrt 2) := one_div_le_one_div_of_le (by positivity) hhalf
      _ = Real.sqrt 2 / μ₁ := one_div_div _ _
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hhalf
    have hdiv_lt : μ / μ₁ < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ hμ₁ (Real.sqrt_pos.mpr (by norm_num))]
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at hhalf
      linarith
    have hsq_le : (μ / μ₁) ^ 2 ≤ 1 / 2 := by
      have hsq_lt : (μ / μ₁) ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_nonneg (div_nonneg hμ.le hμ₁.le), abs_of_nonneg (by positivity)]
          exact hdiv_lt)
      have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hw_ge : (1 / 2 : ℝ) ^ l ≤ (1 - (μ / μ₁) ^ 2) ^ l :=
      pow_le_pow_left₀ (by norm_num) (by linarith) l
    set denom : ℝ := α * (1 - (μ / μ₁) ^ 2) ^ l + μ ^ 2
    have hden_pos : 0 < denom := fracWeightedDenom_pos l hα hμ hμμ₁
    have hden_ge : α * (1 / 2 : ℝ) ^ l ≤ denom := by
      dsimp only [denom]
      linarith [mul_le_mul_of_nonneg_left hw_ge hα.le, sq_nonneg μ]
    have hμ_le_den : μ ^ 2 ≤ denom := by
      dsimp only [denom]
      linarith [mul_nonneg hα.le (weight_factor_nonneg l hμ.le hμμ₁)]
    have hnum_le : μ ^ (2 * r - 1) ≤ denom ^ (r - 1 / 2) := by
      have h1 : μ ^ (2 * r - 1) = (μ ^ 2) ^ (r - 1 / 2) := by
        rw [← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le]
        congr 1; norm_cast; ring
      rw [h1]
      exact Real.rpow_le_rpow (sq_nonneg μ) hμ_le_den (sub_nonneg.mpr hr)
    have hquot : fracWeightedFilter μ₁ l r α μ / μ ≤ denom ^ (-(1 / 2 : ℝ)) := by
      simp only [fracWeightedFilter]
      rw [div_div, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hden_pos _) hμ)]
      calc μ ^ (2 * r)
          = μ ^ (2 * r - 1) * μ := by
            conv_rhs => rhs; rw [← Real.rpow_one μ]
            rw [← Real.rpow_add hμ]; congr 1; ring
        _ ≤ denom ^ (r - 1 / 2) * μ := mul_le_mul_of_nonneg_right hnum_le hμ.le
        _ = denom ^ (-(1 / 2 : ℝ)) * (denom ^ r * μ) := by
            rw [← mul_assoc, ← Real.rpow_add hden_pos]; congr 2; ring
    have hden_rpow : denom ^ (-(1 / 2 : ℝ)) ≤ (α * (1 / 2 : ℝ) ^ l) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hden_ge (by norm_num)
    refine hquot.trans (hden_rpow.trans_eq ?_)
    rw [Real.mul_rpow hα.le (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) l,
      ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), mul_comm (α ^ _)]
    congr 2; ring

/-- **Filter condition (`\label{eq:A1}`–`\label{eq:A3}`)**:
for every `l ∈ ℕ` and `r ≥ 1 / 2`, `fracWeightedFilter (S.sv 0) l r` is a regularizing filter
function on `S.sv`. -/
theorem isFilterFunction_fracWeightedFilter {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (l : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r) :
    IsFilterFunction (fracWeightedFilter (S.sv 0) l r) S.sv where
  ratio_bddAbove {α} hα := by
    refine ⟨max (Real.sqrt 2 / S.sv 0) ((2 : ℝ) ^ ((l : ℝ) / 2) * α ^ (-(1 / 2 : ℝ))), ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hμ := S.sv_pos j
    have hμμ₁ := S.sv_le_zero j
    have hq0 := fracWeightedFilter_nonneg (r := r) l hα hμ hμμ₁
    rw [abs_of_nonneg (div_nonneg hq0 hμ.le)]
    exact fracWeightedFilter_div_sv_le l hα hμ hμμ₁ hr
  uniform_bdd := ⟨1, zero_le_one, fun {α} hα j ↦ by
    have hr_pos : 0 < r := by linarith
    have hμ := S.sv_pos j
    have hμμ₁ := S.sv_le_zero j
    rw [abs_of_nonneg (fracWeightedFilter_nonneg l hα hμ hμμ₁)]
    exact fracWeightedFilter_le_one l hα hμ hμμ₁ hr_pos⟩
  tendsto_one j := by
    have hμ := S.sv_pos j
    have hden0 : 0 < S.sv j ^ 2 := sq_pos_of_pos hμ
    have hcont_den :
        ContinuousAt (fun α : ℝ ↦ α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) 0 :=
      (continuousAt_id.mul continuousAt_const).add continuousAt_const
    have hcont_rpow : ContinuousAt
        (fun α : ℝ ↦ (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r) 0 :=
      hcont_den.rpow_const (Or.inl (by simpa using hden0.ne'))
    have hval0 : ((0 : ℝ) * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r =
        S.sv j ^ (2 * r) := by
      simp only [zero_mul, zero_add]
      rw [← Real.rpow_natCast (S.sv j) 2, ← Real.rpow_mul hμ.le]
      simp only [Nat.cast_ofNat]
    have hcont : ContinuousAt (fun α : ℝ ↦ fracWeightedFilter (S.sv 0) l r α (S.sv j)) 0 :=
      continuousAt_const.div hcont_rpow (by rw [hval0]; exact (Real.rpow_pos_of_pos hμ _).ne')
    have hlim0 : Tendsto (fun α : ℝ ↦ fracWeightedFilter (S.sv 0) l r α (S.sv j)) (𝓝 0) (𝓝 1) := by
      convert hcont.tendsto using 2
      simp only [fracWeightedFilter, hval0, div_self (Real.rpow_pos_of_pos hμ _).ne']
    exact hlim0.mono_left nhdsWithin_le_nhds

/-- Fractional weighted Tikhonov regularization operator `R_{\alpha, l}^r : Y →L[ℝ] X`
(`\label{eq:new Ra}`). -/
noncomputable def fracWeightedOp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (l : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r)
    {α : ℝ} (hα : 0 < α) : Y →L[ℝ] X :=
  filterOp S (fracWeightedFilter (S.sv 0) l r) (isFilterFunction_fracWeightedFilter S l hr) hα

theorem fracWeightedOp_def {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (l : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r)
    {α : ℝ} (hα : 0 < α) :
    fracWeightedOp S l hr hα =
      filterOp S (fracWeightedFilter (S.sv 0) l r)
        (isFilterFunction_fracWeightedFilter S l hr) hα := rfl

@[simp]
theorem fracWeightedOp_apply {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (l : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r)
    {α : ℝ} (hα : 0 < α) (y : Y) :
    fracWeightedOp S l hr hα y =
      filterOp S (fracWeightedFilter (S.sv 0) l r)
        (isFilterFunction_fracWeightedFilter S l hr) hα y := rfl

/-- At `l = 0` and `r = 1`, `fracWeightedOp` coincides with classical Tikhonov regularization
`K.tikhonovOp hα` (Section 3, Definition 3.1). -/
theorem fracWeightedOp_zero_one_eq_tikhonovOp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) {α : ℝ} (hα : 0 < α) :
    fracWeightedOp S 0 (r := 1) (by norm_num) hα = K.tikhonovOp hα := by
  ext y
  rw [K.eq_tikhonovOp_iff_normal_eq hα]
  have hq := isFilterFunction_fracWeightedFilter S 0 (r := 1) (by norm_num)
  have hsumm : Summable fun j ↦
      (fracWeightedFilter (S.sv 0) 0 1 α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) ^ 2 := by
    obtain ⟨B, hB⟩ := hq.ratio_bddAbove hα
    have hb : ∀ j, |fracWeightedFilter (S.sv 0) 0 1 α (S.sv j) / S.sv j| ≤ max B 0 := fun j ↦
      (hB (Set.mem_range_self j)).trans (le_max_left _ _)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      ((orthonormal_summable_inner_sq S.orthonormal_left y).mul_left ((max B 0) ^ 2))
    rw [mul_pow, ← sq_abs (fracWeightedFilter (S.sv 0) 0 1 α (S.sv j) / S.sv j)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hb j) 2) (sq_nonneg _)
  have hhas : HasSum
      (fun j ↦ (fracWeightedFilter (S.sv 0) 0 1 α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) •
        S.rightVec j)
      (fracWeightedOp S 0 (r := 1) (by norm_num) hα y) := by
    rw [fracWeightedOp, filterOp_apply]
    exact orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right hsumm
  have hnorm_has : HasSum
      (fun j ↦ K.tikhonovNormalOp α
        ((fracWeightedFilter (S.sv 0) 0 1 α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) •
          S.rightVec j))
      (K.tikhonovNormalOp α (fracWeightedOp S 0 (r := 1) (by norm_num) hα y)) :=
    hhas.map (K.tikhonovNormalOp α) (K.tikhonovNormalOp α).continuous
  have hadj_orth : K.adjoint y ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hKw : K w = 0 := hw
    calc ⟪w, K.adjoint y⟫_ℝ
        = ⟪K w, y⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = 0 := by rw [hKw, inner_zero_left]
  have hadj_has : HasSum (fun j ↦ (S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j) (K.adjoint y) := by
    have hp := S.hasSum_proj_ker_orthogonal (K.adjoint y)
    rw [Submodule.starProjection_eq_self_iff.mpr hadj_orth] at hp
    refine hp.congr_fun fun j ↦ ?_
    rw [S.inner_rightVec_adjoint_apply]
  have hterm_eq : (fun j ↦ K.tikhonovNormalOp α
      ((fracWeightedFilter (S.sv 0) 0 1 α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) •
        S.rightVec j)) =
      fun j ↦ (S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j := by
    funext j
    have hμ := S.sv_pos j
    have hden : 0 < α + S.sv j ^ 2 := by positivity
    rw [map_smul, ContinuousLinearMap.tikhonovNormalOp_apply,
      S.apply_right j, map_smul, S.adjoint_apply_left j, smul_smul, ← sq, ← add_smul, smul_smul]
    congr 1
    simp only [fracWeightedFilter_zero_one, tikhonovFilter_def]
    field_simp [hμ.ne', hden.ne']
    simp
    ring
  rw [hterm_eq] at hnorm_has
  exact hnorm_has.unique hadj_has

end FilterAndOperator

/-! ### Optimal Order and Converse (Section 3, Theorem 3.2) -/

section OptimalOrderAndConverse

/-- Condition (`\label{eq:B1}`) for `fracWeightedFilter` with `γ = 1 / 2` on `(0, α_max]`. -/
theorem fracWeightedFilter_B1 {μ₁ α_max α μ r : ℝ} (l : ℕ) (hα_max : 0 < α_max)
    (hα : 0 < α) (hα_le : α ≤ α_max) (hμ : 0 < μ) (hμμ₁ : μ ≤ μ₁) (hr : 1 / 2 ≤ r) :
    |fracWeightedFilter μ₁ l r α μ / μ| ≤
      max (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2)) *
        α ^ (-(1 / 2 : ℝ)) := by
  have hμ₁ : 0 < μ₁ := hμ.trans_le hμμ₁
  have hq0 := fracWeightedFilter_nonneg (r := r) l hα hμ hμμ₁
  rw [abs_of_nonneg (div_nonneg hq0 hμ.le)]
  have hα_pow_ge : α_max ^ (-(1 / 2 : ℝ)) ≤ α ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hα hα_le (by norm_num)
  have h1 : Real.sqrt 2 / μ₁ ≤
      max (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2)) *
        α ^ (-(1 / 2 : ℝ)) := by
    have heq : Real.sqrt 2 / μ₁ =
        (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / μ₁) * α_max ^ (-(1 / 2 : ℝ)) := by
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add hα_max]
      norm_num
    rw [heq]
    exact mul_le_mul (le_max_left _ _) hα_pow_ge (by positivity) (by positivity)
  have h2 : (2 : ℝ) ^ ((l : ℝ) / 2) * α ^ (-(1 / 2 : ℝ)) ≤
      max (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2)) *
        α ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact (fracWeightedFilter_div_sv_le l hα hμ hμμ₁ hr).trans (max_le h1 h2)

/-- At `l = 0` (fractional Tikhonov), condition (`\label{eq:B1}`) holds globally for all `α > 0`
with constant `1` and exponent `γ = 1 / 2`. -/
theorem fracWeightedFilter_zero_B1 {μ₁ α μ r : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hr : 1 / 2 ≤ r) :
    |fracWeightedFilter μ₁ 0 r α μ / μ| ≤ 1 * α ^ (-(1 / 2 : ℝ)) := by
  have hq0 : 0 ≤ fracWeightedFilter μ₁ 0 r α μ := by
    simp only [fracWeightedFilter, pow_zero, mul_one]
    exact div_nonneg (Real.rpow_nonneg hμ.le _) (Real.rpow_nonneg (by positivity) _)
  rw [abs_of_nonneg (div_nonneg hq0 hμ.le), one_mul]
  simp only [fracWeightedFilter, pow_zero, mul_one]
  have hden : 0 < α + μ ^ 2 := by positivity
  have hnum : μ ^ (2 * r - 1) ≤ (α + μ ^ 2) ^ (r - 1 / 2) := by
    have h1 : μ ^ (2 * r - 1) = (μ ^ 2) ^ (r - 1 / 2) := by
      rw [← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le]
      congr 1; norm_cast; ring
    rw [h1]
    exact Real.rpow_le_rpow (sq_nonneg μ) (by linarith) (sub_nonneg.mpr hr)
  have hquot : (μ ^ (2 * r) / (α + μ ^ 2) ^ r) / μ ≤ (α + μ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [div_div, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hden _) hμ)]
    calc μ ^ (2 * r)
        = μ ^ (2 * r - 1) * μ := by
          conv_rhs => rhs; rw [← Real.rpow_one μ]
          rw [← Real.rpow_add hμ]; congr 1; ring
      _ ≤ (α + μ ^ 2) ^ (r - 1 / 2) * μ := mul_le_mul_of_nonneg_right hnum hμ.le
      _ = (α + μ ^ 2) ^ (-(1 / 2 : ℝ)) * ((α + μ ^ 2) ^ r * μ) := by
          rw [← mul_assoc, ← Real.rpow_add hden]; congr 2; ring
  exact hquot.trans (Real.rpow_le_rpow_of_nonpos hα (by linarith [sq_nonneg μ]) (by norm_num))

/-- Condition (`\label{eq:B2}`) for `fracWeightedFilter` with `γ = 1 / 2` and `0 < σ ≤ 2`. -/
theorem fracWeightedFilter_B2 {μ₁ α μ r σ : ℝ} (l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) (hr : 0 < r) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    |(1 - fracWeightedFilter μ₁ l r α μ) * μ ^ σ| ≤
      max 1 r * α ^ ((1 / 2 : ℝ) * σ) := by
  have hq0 := fracWeightedFilter_nonneg (r := r) l hα hμ hμμ₁
  have hq1 := fracWeightedFilter_le_one l hα hμ hμμ₁ hr
  have hq1_0 := fracWeightedFilter_nonneg (r := 1) l hα hμ hμμ₁
  have hq1_1 := fracWeightedFilter_le_one l hα hμ hμμ₁ zero_lt_one
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (Real.rpow_nonneg hμ.le _))]
  have hrpow : 1 - fracWeightedFilter μ₁ l r α μ ≤
      max 1 r * (1 - fracWeightedFilter μ₁ l 1 α μ) := by
    rw [fracWeightedFilter_eq_rpow_one l hα hμ hμμ₁]
    exact one_sub_rpow_le_max_mul hq1_0 hq1_1 hr
  have hp0 : 0 < σ / 2 := by linarith
  have hp1 : σ / 2 ≤ 1 := by linarith
  set a : ℝ := α * (1 - (μ / μ₁) ^ 2) ^ l
  have ha0 : 0 ≤ a := mul_nonneg hα.le (weight_factor_nonneg l hμ.le hμμ₁)
  have ha_le : a ≤ α := mul_le_of_le_one_right hα.le (weight_factor_le_one l hμ.le hμμ₁)
  have hden : 0 < a + μ ^ 2 := fracWeightedDenom_pos l hα hμ hμμ₁
  have h1q : 1 - fracWeightedFilter μ₁ l 1 α μ = a / (a + μ ^ 2) :=
    one_sub_fracWeightedFilter_one l hα hμ hμμ₁
  have hquot0 : 0 ≤ a / (a + μ ^ 2) := div_nonneg ha0 hden.le
  have hquot1 : a / (a + μ ^ 2) ≤ 1 := (div_le_one hden).mpr (by linarith [sq_nonneg μ])
  have hquot_rpow : a / (a + μ ^ 2) ≤ (a / (a + μ ^ 2)) ^ (σ / 2) := by
    rcases eq_or_lt_of_le hquot0 with h0 | hpos
    · rw [← h0, Real.zero_rpow hp0.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hquot1 hp1
  have hprod : (a / (a + μ ^ 2)) * μ ^ σ ≤ α ^ ((1 / 2 : ℝ) * σ) := by
    have hμσ : μ ^ σ = (μ ^ 2) ^ (σ / 2) := by
      rw [← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le]
      congr 1; norm_cast; ring
    have hμquot_le : μ ^ 2 / (a + μ ^ 2) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    calc (a / (a + μ ^ 2)) * μ ^ σ
        ≤ (a / (a + μ ^ 2)) ^ (σ / 2) * (μ ^ 2) ^ (σ / 2) := by
          rw [hμσ]; exact mul_le_mul_of_nonneg_right hquot_rpow (Real.rpow_nonneg (sq_nonneg μ) _)
      _ = ((a / (a + μ ^ 2)) * μ ^ 2) ^ (σ / 2) :=
          (Real.mul_rpow hquot0 (sq_nonneg μ)).symm
      _ = (a * (μ ^ 2 / (a + μ ^ 2))) ^ (σ / 2) := by
          congr 1; ring
      _ ≤ α ^ (σ / 2) :=
          Real.rpow_le_rpow (by positivity)
            ((mul_le_of_le_one_right ha0 hμquot_le).trans ha_le) hp0.le
      _ = α ^ ((1 / 2 : ℝ) * σ) := by congr 1; ring
  calc (1 - fracWeightedFilter μ₁ l r α μ) * μ ^ σ
      ≤ (max 1 r * (1 - fracWeightedFilter μ₁ l 1 α μ)) * μ ^ σ :=
        mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hμ.le _)
    _ = max 1 r * ((1 - fracWeightedFilter μ₁ l 1 α μ) * μ ^ σ) := by ring
    _ ≤ max 1 r * α ^ ((1 / 2 : ℝ) * σ) := by
        rw [h1q]; exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **Theorem 3.2 (Optimal order of `R_{\alpha, l}^r`)**:
for every `l ∈ ℕ`, `r ≥ 1 / 2`, `0 < σ ≤ 2`, `E > 0`, and `c_hat > 0`, the fractional weighted
Tikhonov method with `α(δ) = c_hat * (δ / E) ^ (2 / (σ + 1))` achieves optimal order
`O(δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)))` on `X_{σ, E}` for `0 < δ ≤ E * S.sv 0 ^ (σ + 1)`
(and in particular `O(δ ^ (2 / 3))` at `σ = 2, c_hat = 1`). -/
theorem isOptimalOrder_fracWeightedOp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (l : ℕ) {r σ E c_hat : ℝ}
    (hr : 1 / 2 ≤ r) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) (hE : 0 < E) (hchat : 0 < c_hat) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ E * S.sv 0 ^ (σ + 1) →
      ∀ {x : X} {yδ : Y}, InSourceSet K σ E x → ‖K x - yδ‖ ≤ δ →
        have hα : 0 < c_hat * (δ / E) ^ (2 / (σ + 1)) :=
          mul_pos hchat (Real.rpow_pos_of_pos (div_pos hδ hE) _)
        ‖x - fracWeightedOp S l hr hα yδ‖ ≤
          C * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
  have hr_pos : 0 < r := by linarith
  let α_max : ℝ := c_hat * S.sv 0 ^ 2
  have hα_max : 0 < α_max := mul_pos hchat (sq_pos_of_pos (S.sv_pos 0))
  let c : ℝ := max (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / S.sv 0) ((2 : ℝ) ^ ((l : ℝ) / 2))
  let c_σ : ℝ := max 1 r
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hcσ_pos : 0 < c_σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c * c_hat ^ (-(1 / 2 : ℝ)) + c_σ * c_hat ^ ((1 / 2 : ℝ) * σ),
    add_nonneg (mul_nonneg hc_pos.le (by positivity)) (mul_nonneg hcσ_pos.le (by positivity)), ?_⟩
  intro δ hδ hδ_le x yδ hx hnoise hα
  have hα_le : c_hat * (δ / E) ^ (2 / (σ + 1)) ≤ α_max := by
    have hdiv : δ / E ≤ S.sv 0 ^ (σ + 1) := by
      rw [div_le_iff₀ hE]; linarith [hδ_le, mul_comm E (S.sv 0 ^ (σ + 1))]
    have hrpow : (δ / E) ^ (2 / (σ + 1)) ≤ S.sv 0 ^ 2 := by
      calc (δ / E) ^ (2 / (σ + 1))
          ≤ (S.sv 0 ^ (σ + 1)) ^ (2 / (σ + 1)) :=
            Real.rpow_le_rpow (div_nonneg hδ.le hE.le) hdiv (by positivity)
        _ = S.sv 0 ^ ((σ + 1) * (2 / (σ + 1))) :=
            (Real.rpow_mul (S.sv_pos 0).le _ _).symm
        _ = S.sv 0 ^ (2 : ℝ) := by congr 1; field_simp
        _ = S.sv 0 ^ 2 := Real.rpow_natCast _ 2
    exact mul_le_mul_of_nonneg_left hrpow hchat.le
  have herr := filterOp_error_le_of_bounds S (isFilterFunction_fracWeightedFilter S l hr)
    hα hσ0 hE hc_pos.le hcσ_pos.le
    (fun j ↦ fracWeightedFilter_B1 l hα_max hα hα_le (S.sv_pos j) (S.sv_le_zero j) hr)
    (fun j ↦ fracWeightedFilter_B2 l hα (S.sv_pos j) (S.sv_le_zero j) hr_pos hσ0 hσ2)
    hx hnoise
  let α : ℝ := c_hat * (δ / E) ^ (2 / (σ + 1))
  have hα_eq : α = c_hat * (δ / E) ^ (1 / ((1 / 2 : ℝ) * (σ + 1))) := by
    dsimp only [α]; congr 2; field_simp
  have hterm1 : α ^ (-(1 / 2 : ℝ)) * δ =
      c_hat ^ (-(1 / 2 : ℝ)) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
    rw [hα_eq, Real.mul_rpow hchat.le (Real.rpow_nonneg (div_nonneg hδ.le hE.le) _),
      ← Real.rpow_mul (div_nonneg hδ.le hE.le),
      show (1 / ((1 / 2 : ℝ) * (σ + 1))) * (-(1 / 2 : ℝ)) = -(1 / (σ + 1)) by field_simp,
      Real.div_rpow hδ.le hE.le, div_eq_mul_inv (δ ^ _), ← Real.rpow_neg hE.le, neg_neg]
    have hδ1 : δ ^ (-(1 / (σ + 1))) * δ = δ ^ (σ / (σ + 1)) := by
      conv_lhs => rhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ]; congr 1; field_simp; ring
    calc c_hat ^ (-(1 / 2 : ℝ)) * (δ ^ (-(1 / (σ + 1))) * E ^ (1 / (σ + 1))) * δ
        = c_hat ^ (-(1 / 2 : ℝ)) * (δ ^ (-(1 / (σ + 1))) * δ) * E ^ (1 / (σ + 1)) := by ring
      _ = c_hat ^ (-(1 / 2 : ℝ)) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by rw [hδ1]
  have hterm2 : α ^ ((1 / 2 : ℝ) * σ) * E =
      c_hat ^ ((1 / 2 : ℝ) * σ) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
    rw [hα_eq, Real.mul_rpow hchat.le (Real.rpow_nonneg (div_nonneg hδ.le hE.le) _),
      ← Real.rpow_mul (div_nonneg hδ.le hE.le),
      show (1 / ((1 / 2 : ℝ) * (σ + 1))) * ((1 / 2 : ℝ) * σ) = σ / (σ + 1) by field_simp,
      Real.div_rpow hδ.le hE.le, div_eq_mul_inv (δ ^ _), ← Real.rpow_neg hE.le]
    have hE1 : E ^ (-(σ / (σ + 1))) * E = E ^ (1 / (σ + 1)) := by
      conv_lhs => rhs; rw [← Real.rpow_one E]
      rw [← Real.rpow_add hE]; congr 1; field_simp; ring
    calc c_hat ^ ((1 / 2 : ℝ) * σ) * (δ ^ (σ / (σ + 1)) * E ^ (-(σ / (σ + 1)))) * E
        = c_hat ^ ((1 / 2 : ℝ) * σ) * δ ^ (σ / (σ + 1)) * (E ^ (-(σ / (σ + 1))) * E) := by ring
      _ = c_hat ^ ((1 / 2 : ℝ) * σ) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by rw [hE1]
  change ‖x - fracWeightedOp S l hr hα yδ‖ ≤ c * α ^ (-(1 / 2 : ℝ)) * δ +
    c_σ * α ^ ((1 / 2 : ℝ) * σ) * E at herr
  calc ‖x - fracWeightedOp S l hr hα yδ‖
      ≤ c * (α ^ (-(1 / 2 : ℝ)) * δ) + c_σ * (α ^ ((1 / 2 : ℝ) * σ) * E) := by linarith
    _ = (c * c_hat ^ (-(1 / 2 : ℝ)) + c_σ * c_hat ^ ((1 / 2 : ℝ) * σ)) *
          δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
        rw [hterm1, hterm2]; ring

/-- Global `IsOptimalOrder` for fractional Tikhonov (`l = 0`) for all `δ > 0`. -/
theorem isOptimalOrder_fracWeightedOp_zero {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) {r σ E c_hat : ℝ}
    (hr : 1 / 2 ≤ r) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) (hE : 0 < E) (hchat : 0 < c_hat) :
    IsOptimalOrder K σ E
      (fun α ↦ if hα : 0 < α then fracWeightedOp S 0 hr hα else 0)
      (fun δ ↦ c_hat * (δ / E) ^ (2 / (σ + 1))) := by
  have hr_pos : 0 < r := by linarith
  have hopt := isOptimalOrder_of_filter_bounds S (isFilterFunction_fracWeightedFilter S 0 hr)
    hσ0 hE zero_le_one (by positivity : 0 ≤ max 1 r) (by norm_num : (0 : ℝ) < 1 / 2) hchat
    (fun {α} hα j ↦ fracWeightedFilter_zero_B1 hα (S.sv_pos j) hr)
    (fun {α} hα j ↦ fracWeightedFilter_B2 0 hα (S.sv_pos j) (S.sv_le_zero j) hr_pos hσ0 hσ2)
  have halpha_eq : (fun δ : ℝ ↦ c_hat * (δ / E) ^ (1 / ((1 / 2 : ℝ) * (σ + 1)))) =
      (fun δ : ℝ ↦ c_hat * (δ / E) ^ (2 / (σ + 1))) := by
    funext δ; congr 2; field_simp
  rwa [halpha_eq] at hopt

/-- **Theorem 3.2 Converse**: if `x ∈ (ker K)ᗮ` and the noise-free regularization bias satisfies
`‖x - R_{\alpha, l}^r (K x)‖ = O(α)` as `α → 0⁺`, then `x ∈ X_2` (`InUnionSourceSet K 2 x`). -/
theorem mem_unionSourceSet_two_of_bias_isBigO {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (l : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r)
    {x : X} (hx_orth : x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ)
    (hbias : ∃ C ≥ (0 : ℝ), ∃ α₀ > (0 : ℝ), ∀ {α : ℝ} (hα : 0 < α), α ≤ α₀ →
      ‖x - fracWeightedOp S l hr hα (K x)‖ ≤ C * α) :
    InUnionSourceSet K 2 x := by
  have hr_pos : 0 < r := by linarith
  obtain ⟨C, hC, α₀, hα₀, hbound⟩ := hbias
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp S.sv_tendsto_zero
    (S.sv 0 / Real.sqrt 2) (div_pos (S.sv_pos 0) (Real.sqrt_pos.mpr (by norm_num)))
  have hw_tail : ∀ {j : ℕ}, N₀ ≤ j → (1 / 2 : ℝ) ^ l ≤ (1 - (S.sv j / S.sv 0) ^ 2) ^ l := by
    intro j hj
    have hlt := hN₀ j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (S.sv_pos j)] at hlt
    have hdiv : S.sv j / S.sv 0 < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (S.sv_pos 0) (Real.sqrt_pos.mpr (by norm_num))]
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at hlt
      linarith
    have hsq : (S.sv j / S.sv 0) ^ 2 ≤ 1 / 2 := by
      have hsq_lt : (S.sv j / S.sv 0) ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_nonneg (div_nonneg (S.sv_pos j).le (S.sv_pos 0).le),
            abs_of_nonneg (by positivity)]
          exact hdiv)
      have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact pow_le_pow_left₀ (by norm_num) (by linarith) l
  have hmin1r_pos : 0 < min 1 r := lt_min zero_lt_one hr_pos
  let cr : ℝ := min 1 r * (1 / 2 : ℝ) ^ l
  have hcr : 0 < cr := mul_pos hmin1r_pos (by positivity)
  have hpart : ∀ F : Finset ℕ, (∀ j ∈ F, N₀ ≤ j) →
      ∑ j ∈ F, (cr * (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2)) ^ 2 ≤ C ^ 2 := by
    intro F hF
    let w : ℕ → ℝ := fun j ↦ (1 - (S.sv j / S.sv 0) ^ 2) ^ l
    have hα_sum : ∀ {α : ℝ}, 0 < α → α ≤ α₀ →
        ∑ j ∈ F, (min 1 r * (w j / (α * w j + S.sv j ^ 2)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 ≤ C ^ 2 := by
      intro α hα hα_le
      have hsq_tot : ∑' j, ((1 - fracWeightedFilter (S.sv 0) l r α (S.sv j)) *
          ⟪S.rightVec j, x⟫_ℝ) ^ 2 ≤ (C * α) ^ 2 := by
        rw [← norm_sq_sub_filterOp_apply S _
          (isFilterFunction_fracWeightedFilter S l hr) hα hx_orth]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound hα hα_le) 2
      have hsumm : Summable fun j ↦
          ((1 - fracWeightedFilter (S.sv 0) l r α (S.sv j)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 := by
        have hcomp : (fun j ↦ ((1 - fracWeightedFilter (S.sv 0) l r α (S.sv j)) *
            ⟪S.rightVec j, x⟫_ℝ) ^ 2) ≤ fun j ↦ (1 : ℝ) ^ 2 * ⟪S.rightVec j, x⟫_ℝ ^ 2 := by
          intro j
          dsimp only
          rw [mul_pow]
          have hq0 := fracWeightedFilter_nonneg (r := r) l hα (S.sv_pos j) (S.sv_le_zero j)
          have hq1 := fracWeightedFilter_le_one l hα (S.sv_pos j) (S.sv_le_zero j) hr_pos
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (sub_nonneg.mpr hq1) (by linarith) 2) (sq_nonneg _)
        exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcomp
          ((orthonormal_summable_inner_sq S.orthonormal_right x).mul_left _)
      have hterm_le : ∀ j ∈ F,
          (min 1 r * (w j / (α * w j + S.sv j ^ 2)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 * α ^ 2 ≤
            ((1 - fracWeightedFilter (S.sv 0) l r α (S.sv j)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 := by
        intro j hj
        have hμ := S.sv_pos j
        have hμμ₁ := S.sv_le_zero j
        have h1q : min 1 r * (1 - fracWeightedFilter (S.sv 0) l 1 α (S.sv j)) ≤
            1 - fracWeightedFilter (S.sv 0) l r α (S.sv j) := by
          have hrw := fracWeightedFilter_eq_rpow_one (r := r) l hα hμ hμμ₁
          calc min 1 r * (1 - fracWeightedFilter (S.sv 0) l 1 α (S.sv j))
              ≤ 1 - fracWeightedFilter (S.sv 0) l 1 α (S.sv j) ^ r :=
                min_mul_le_one_sub_rpow
                  (fracWeightedFilter_nonneg l hα hμ hμμ₁)
                  (fracWeightedFilter_le_one l hα hμ hμμ₁ zero_lt_one) hr_pos
            _ = 1 - fracWeightedFilter (S.sv 0) l r α (S.sv j) := by rw [← hrw]
        rw [one_sub_fracWeightedFilter_one l hα hμ hμμ₁] at h1q
        have heq_lhs :
            (min 1 r * (w j / (α * w j + S.sv j ^ 2)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 * α ^ 2 =
            ((min 1 r * ((α * w j) / (α * w j + S.sv j ^ 2))) * |⟪S.rightVec j, x⟫_ℝ|) ^ 2 := by
          rw [← mul_pow, mul_pow _ (|⟪S.rightVec j, x⟫_ℝ|), sq_abs, ← mul_pow]
          congr 1; dsimp only [w]; ring
        have hnonneg_lhs : 0 ≤ min 1 r * ((α * w j) / (α * w j + S.sv j ^ 2)) *
            |⟪S.rightVec j, x⟫_ℝ| :=
          mul_nonneg (mul_nonneg hmin1r_pos.le
            (div_nonneg (mul_nonneg hα.le (weight_factor_nonneg l hμ.le hμμ₁))
              (fracWeightedDenom_pos l hα hμ hμμ₁).le)) (abs_nonneg _)
        rw [heq_lhs, ← sq_abs ((1 - fracWeightedFilter (S.sv 0) l r α (S.sv j)) * _), abs_mul,
          abs_of_nonneg (sub_nonneg.mpr
            (fracWeightedFilter_le_one l hα hμ hμμ₁ hr_pos))]
        exact pow_le_pow_left₀ hnonneg_lhs
          (mul_le_mul_of_nonneg_right h1q (abs_nonneg _)) 2
      have hsum_mul : (∑ j ∈ F, (min 1 r * (w j / (α * w j + S.sv j ^ 2)) *
          ⟪S.rightVec j, x⟫_ℝ) ^ 2) * α ^ 2 ≤ C ^ 2 * α ^ 2 := by
        rw [Finset.sum_mul, ← mul_pow]
        exact (Finset.sum_le_sum hterm_le).trans
          ((hsumm.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)).trans hsq_tot)
      exact le_of_mul_le_mul_right hsum_mul (sq_pos_of_pos hα)
    let g : ℝ → ℝ := fun α ↦
      ∑ j ∈ F, (min 1 r * (w j / (α * w j + S.sv j ^ 2)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2
    have hg_cont : ContinuousAt g 0 := by
      dsimp only [g]
      clear hF hα_sum
      induction F using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hden0 : 0 < S.sv a ^ 2 := sq_pos_of_pos (S.sv_pos a)
        have hden_cont : ContinuousAt (fun α : ℝ ↦ α * w a + S.sv a ^ 2) 0 :=
          (continuousAt_id.mul continuousAt_const).add continuousAt_const
        have hterm : ContinuousAt
            (fun α : ℝ ↦ (min 1 r * (w a / (α * w a + S.sv a ^ 2)) * ⟪S.rightVec a, x⟫_ℝ) ^ 2) 0 :=
          (((continuousAt_const.mul (continuousAt_const.div hden_cont
            (by simpa using hden0.ne'))).mul continuousAt_const).pow 2)
        exact hterm.add ih
    have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hg0_le : g 0 ≤ C ^ 2 := by
      refine le_of_tendsto hg_lim ?_
      filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα_mem
      exact hα_sum hα_mem.1 hα_mem.2.le
    refine le_trans ?_ hg0_le
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hw_j : (1 / 2 : ℝ) ^ l ≤ w j := hw_tail (hF j hj)
    have hμsq : 0 < S.sv j ^ 2 := sq_pos_of_pos (S.sv_pos j)
    have heq_rhs : (min 1 r * (w j / ((0 : ℝ) * w j + S.sv j ^ 2)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 =
        (min 1 r * w j * (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2)) ^ 2 := by
      simp only [zero_mul, zero_add]; congr 1; ring
    have hwj0 : 0 ≤ w j := weight_factor_nonneg l (S.sv_pos j).le (S.sv_le_zero j)
    rw [heq_rhs, ← sq_abs (cr * _), ← sq_abs (min 1 r * w j * _), abs_mul cr,
      abs_mul (min 1 r * w j), abs_of_pos hcr, abs_of_nonneg (mul_nonneg hmin1r_pos.le hwj0)]
    exact pow_le_pow_left₀ (mul_nonneg hcr.le (abs_nonneg _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw_j hmin1r_pos.le) (abs_nonneg _)) 2
  let B : ℝ := (C / cr) ^ 2 + ∑ j ∈ Finset.range N₀, (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2) ^ 2
  have hsumm_coeff : Summable fun j : ℕ ↦ (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2) ^ 2 := by
    refine summable_of_sum_le (c := B) (fun _ ↦ sq_nonneg _) fun F ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not F (fun j ↦ N₀ ≤ j)]
    have h1 : ∑ j ∈ F.filter (fun j ↦ N₀ ≤ j), (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2) ^ 2 ≤
        (C / cr) ^ 2 := by
      have hp := hpart (F.filter (fun j ↦ N₀ ≤ j)) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      have hmul : cr ^ 2 * ∑ j ∈ F.filter (fun j ↦ N₀ ≤ j),
          (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2) ^ 2 ≤ C ^ 2 := by
        rw [Finset.mul_sum]
        refine le_trans ?_ hp
        exact Finset.sum_le_sum fun j _ ↦ by dsimp only [cr]; ring_nf; exact le_rfl
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hcr)]
      linarith
    have h2 : ∑ j ∈ F.filter (fun j ↦ ¬N₀ ≤ j), (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2) ^ 2 ≤
        ∑ j ∈ Finset.range N₀, (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
      intro j hj
      exact Finset.mem_range.mpr (not_le.mp (Finset.mem_filter.mp hj).2)
    dsimp only [B]; linarith
  have hz := orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right hsumm_coeff
  set z : X := ∑' j, (⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2) • S.rightVec j
  have hKz : K.gramOp z = x := by
    have h1 : HasSum (fun j ↦ K.gramOp ((⟪S.rightVec j, x⟫_ℝ / S.sv j ^ 2) • S.rightVec j))
        (K.gramOp z) := hz.map K.gramOp K.gramOp.continuous
    have h2 : HasSum (fun j ↦ ⟪S.rightVec j, x⟫_ℝ • S.rightVec j) (K.gramOp z) := by
      refine h1.congr_fun fun j ↦ ?_
      rw [map_smul, S.gramOp_apply_rightVec j, smul_smul,
        div_mul_cancel₀ _ (sq_pos_of_pos (S.sv_pos j)).ne']
    have h3 : HasSum (fun j ↦ ⟪S.rightVec j, x⟫_ℝ • S.rightVec j) x := by
      have hp := S.hasSum_proj_ker_orthogonal x
      rwa [Submodule.starProjection_eq_self_iff.mpr hx_orth] at hp
    exact h2.unique h3
  have hgram_one : K.gramOp ^ (2 / 2 : ℝ) = K.gramOp := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, CFC.rpow_eq_cfc_real K.nonneg_gramOp]
    have hid : (fun t : ℝ ↦ t ^ (1 : ℝ)) = id := funext fun t ↦ Real.rpow_one t
    rw [hid, cfc_id ℝ K.gramOp K.isSelfAdjoint_gramOp]
  exact ⟨‖z‖ + 1, by positivity, z, by linarith, by rw [hgram_one, hKz]⟩

end OptimalOrderAndConverse

end Papers.arxiv_2504_00209
